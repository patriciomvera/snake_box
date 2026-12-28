import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x10960b264))) (.fork (.fork (leaf 0x820e41b829) (leaf 0xda1ac32863)) (.fork (leaf 0x1de2bc5582f) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x2023c4778d1)) (.fork (leaf 0x1b62744d88b) (leaf 0x141852))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xd65a5348)) (leaf 0x1ca354648c5)))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1ca38c62865)) (.fork (leaf 0x15e2444788b) (leaf 0x12263d272))) (.fork (.fork (leaf 0x102145) (leaf 0x11b806)) (leaf 0x17e2f45d89b))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x2023c460881)) (.fork (leaf 0x14e29451883) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xe21a433829) (leaf 0xee5d5254)) (leaf 0x1e2344678cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1ba3546689d)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x11462126a))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1ea3cc5a8b3)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x13e26c4b88f) (leaf 0x148689288))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xe25bd24e)) (leaf 0x1b633c658c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1aa2744c895) (leaf 0x13e84c))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0xc758730c)) (leaf 0x1fa2f45d8ad))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1762bc568ab) (leaf 0x14d8ea))) (.fork (.fork (leaf 0x1da1b435865) (leaf 0xfcdf225c)) (leaf 0x1e636c69893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(prev h 10 7 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(pinD h 2 0 (by decide))⟩,(up h 93 [94, 95, 77] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(inc h 17 6 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 14 3 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(prev h 6 5 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 118] (by decide)),(inc h 21 7 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1f637c6d89b)) (.fork (leaf 0xee1cc33837) (leaf 0x10e615428))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1ea3545a895)) (.fork (leaf 0x1822c4578ad) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x13a26c4a88d) (leaf 0x14267d284))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xdcdb2362)) (leaf 0x19231c62889)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ee39c71867)) (.fork (leaf 0x1a228448889) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xd216424809) (leaf 0xc05792f0)) (leaf 0x1f62ec5583b))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x7506a)) (.fork (leaf 0x15e2a4538a3) (leaf 0x14b866))) (.fork (.fork (leaf 0xf61b43584b) (leaf 0xf5de4258)) (leaf 0x1ae35469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x2023846c8a1)) (.fork (leaf 0x13623c45883) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1d239c728e3)) (leaf 0x1ea2f45a8a5))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1fa3ec798db)) (.fork (leaf 0x14227c4e821) (leaf 0x1468dc))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0xe75c7250)) (leaf 0x3b06e0cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1722644b889) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0xcf597242)) (leaf 0x2023045f8a1))) (.fork (.fork (.fork (leaf 0x720dc19817) (leaf 0xee19c1b827)) (.fork (leaf 0x1622bc558a7) (leaf 0x150870))) (.fork (.fork (leaf 0x1e61ec3a873) (leaf 0x102dfe260)) (leaf 0x1b235c69897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 109 [111, 125, 77] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(prev h 12 6 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(prev h 4 5 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 53 [54, 61, 37] (by decide)),(inc h 19 7 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 90 [94, 82, 122] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(inc h 15 6 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(inc h 8 7 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 11] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 57 [58, 61, 121] (by decide)),(inc h 23 5 (by decide))⟩,(up h 107 [108, 105, 75] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1b235c64859)) (.fork (leaf 0xea1cc32855) (leaf 0x1338b6))) (.fork (.fork (leaf 0x2702e03c0400720d014018) (leaf 0x2023fc4087f)) (.fork (leaf 0x1de2bc4782f) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x12581a)) (leaf 0x1ce33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x19e2bc4780f) (leaf 0x125e44274))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xbc5712e0)) (leaf 0x17e2ec4d83b))) (.fork (.fork (.fork (leaf 0xda0f41680d) (leaf 0x5602c)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x1d21c434865) (leaf 0xf1ddc256)) (leaf 0x1a233c48851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1be36c6b85f)) (.fork (leaf 0x13224444809) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1a233c668cb)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x14585a))) (.fork (.fork (leaf 0xda19422825) (leaf 0xe45c1380)) (leaf 0x1a23346288d)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1e23a472869)) (.fork (leaf 0x1ae2644b893) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xc214427849) (leaf 0xcb58f240)) (leaf 0x17a2b44e83d))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1762bc5582b) (leaf 0x16bed029c))) (.fork (.fork (leaf 0x1de1bc35867) (leaf 0xffdf825e)) (leaf 0x3d06e0d81aa3104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(low h 28 [26, 32, 20, 12, 60, 92] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(prev h 3 4 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 22 [30, 6, 54] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(inc h 18 6 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 111 [109, 107, 47] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 18] (by decide)),(prev h 14 7 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(inc h 7 6 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 119] (by decide)),(inc h 22 6 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xfe1ec3983b) (leaf 0x11161b268))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1622bc48831) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x145683286))) (.fork (.fork (leaf 0xe619431823) (leaf 0xdfdb824c)) (leaf 0x1d234464889)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1a625c49883) (leaf 0x12de54278))) (.fork (.fork (leaf 0x19e14427847) (leaf 0xc3d802fe)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x11620c05803)) (.fork (leaf 0x1622a452889) (leaf 0x14c868))) (.fork (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x12e82c)) (leaf 0x1b635c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1e639471863)) (.fork (leaf 0x19a2b44688b) (leaf 0x11e635270))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xb355f2bc)) (leaf 0x1822e45a8a9))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1f63cc5d87b)) (.fork (leaf 0x1822844e899) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xea5cd252)) (leaf 0x3b86f0d019e3184704e)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1e23bc678af)) (.fork (leaf 0x13e2744d893) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xea15422815) (leaf 0xd2d9e33a)) (leaf 0x1c634c61883))) (.fork (.fork (.fork (leaf 0xee0fc1b827) (leaf 0xf61cc1d833)) (.fork (leaf 0x1622bc4782f) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xf61cc29833) (leaf 0x105603262)) (leaf 0x3d86f0d71a43184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 13 5 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(prev h 5 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(prev h 0 7 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 125 [121, 93, 61] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 16 5 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(prev h 9 7 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 59] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 57 [61, 41, 25] (by decide)),(inc h 24 3 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0xf61cc35863)) (.fork (leaf 0x15e29c4782f) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1ea3cc71873)) (.fork (leaf 0x17627c4d893) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xd85a9248)) (leaf 0x19e324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1ea39452865)) (.fork (leaf 0x15e27c4788b) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xb956b236)) (leaf 0x17a2ec4d83b))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x7)) (.fork (leaf 0x15a2a4528a3) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x1d21e434867) (leaf 0x12b8a6)) (leaf 0x1c234467891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x18622c41803) (leaf 0x11562326a))) (.fork (.fork (leaf 0x2782f03e04007a0e81a02c) (leaf 0x1ea3946a8c5)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1ea3545a875)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x14968b288))) (.fork (.fork (leaf 0xda1a432825) (leaf 0xe35bf37c)) (leaf 0x19a32c6288d)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1f23a473869)) (.fork (leaf 0x1aa2d44a815) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x120890)) (leaf 0x1fa2f45a8ad))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x13a2540e815)) (.fork (leaf 0x1762b45588b) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0xfedf625e)) (leaf 0x1b235462855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 11 4 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 2 5 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(low h 30 [29, 32, 26, 22, 62, 94] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 18] (by decide)),(prev h 14 5 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(inc h 22 4 (by decide))⟩,(up h 106 [108, 98, 42] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x1021e42c839) (leaf 0x110619268))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x1822c4578a9) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1ba2844e895) (leaf 0x143856))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x12689c)) (leaf 0x1a232462889)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x13625449883) (leaf 0x12be50278))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0x11e88c)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x2402803004003004)) (.fork (leaf 0x1ce2bc53827) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xf61ac2582b) (leaf 0xf7de825a)) (leaf 0x1b635469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1ce394718a3)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xc611421803) (leaf 0xb155b2b4)) (leaf 0x3d05e0b816a2c84a034))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1822844f891) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x129822)) (leaf 0x3b06e0d019a3286204c)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1b22644a889) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xd159b244)) (leaf 0x19631c61883))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0x1622b41882d)) (.fork (leaf 0x1622bc5382f) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xee1cc31833) (leaf 0x103e00260)) (leaf 0x1ae34c63897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 53 [61, 37, 21] (by decide)),(inc h 20 4 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(prev h 0 3 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(pinD h 16 0 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(inc h 9 4 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 57 [59, 49, 25] (by decide)),(inc h 23 7 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1f637c6e8db)) (.fork (leaf 0x1ea1d432855) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1f63cc59873)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x14167b284))) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0xdbdb035e)) (leaf 0x1ce35c638c3)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x14224446889) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xa212422809) (leaf 0x11d80a)) (leaf 0x1762cc5583b))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x6604c)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x1d21a432849) (leaf 0xf3de0258)) (leaf 0x1a233448851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1be35c6785f)) (.fork (leaf 0x19226444809) (leaf 0x11862926c))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1ba36c6a8d3)) (leaf 0x16a2cc52895))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x14227c4e899) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0xe65c5250)) (leaf 0x1ba3346288d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1d239464869)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x13666527e))) (.fork (.fork (leaf 0xe615429813) (leaf 0xcd593242)) (leaf 0x1fe2fc5d8af))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1422741081d)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xfe1bc3384f) (leaf 0x1308b0)) (leaf 0x3706c0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 109 [110, 111, 125] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(prev h 12 4 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(inc h 19 3 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 15 4 (by decide))⟩,(up h 102 [98, 110, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 8 3 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 23 1 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1f61ec3983b) (leaf 0x1358ba))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1622bc568ab)) (.fork (leaf 0x1622b454831) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x146685286))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0xe0dba24c)) (leaf 0x1b633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1f23a4738e5)) (.fork (leaf 0x16a2744a893) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x11f88e)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x12222408809)) (.fork (leaf 0x1d22c454889) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xe21b435865) (leaf 0xfb5ef3dc)) (leaf 0x1e635c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1d2394718c5)) (.fork (leaf 0x19a2b44e88d) (leaf 0x139842))) (.fork (.fork (leaf 0xca15422843) (leaf 0xb5563234)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1c22844e891) (leaf 0x1488e0))) (.fork (.fork (leaf 0xd219c32849) (leaf 0x12a8a4)) (leaf 0x3b86f0d019e3286304e)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1de39c6786f)) (.fork (leaf 0x13e2744d81b) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xd4da2246)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xde1ac2784b)) (.fork (leaf 0x15e2ac5382f) (leaf 0x1528f4))) (.fork (.fork (leaf 0x1e61cc31833) (leaf 0x106e06262)) (leaf 0x3786c0d71a43184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 61 [57, 29, 125] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(inc h 13 7 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(prev h 21 4 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 1 4 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 17 1 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 10 4 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 57 [49, 25, 121] (by decide)),(inc h 24 6 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1b235c6a899)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1721041c837) (leaf 0xde1ac33863)) (.fork (leaf 0x1de2fc578a7) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1ee3d479873)) (.fork (leaf 0x1762744d81b) (leaf 0x13d673282))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x124898)) (leaf 0x1aa33462845)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x19e27c4888f) (leaf 0x12363f272))) (.fork (.fork (leaf 0xce12423843) (leaf 0xb8569236)) (leaf 0x17e2f45d83b))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x5)) (.fork (leaf 0x1c629c51883) (leaf 0x1498e2))) (.fork (.fork (leaf 0xf21a433849) (leaf 0xeedd63aa)) (leaf 0x1a233c66851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003405004) (leaf 0x1ba3344e85d)) (.fork (leaf 0x12622c41803) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1ba354668c5)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x13e25c4781f) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xd219431825) (leaf 0xe2dbe37a)) (leaf 0x1b633c6584b)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1aa2d44e895) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0xc8589310)) (leaf 0x1822f45a89d))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0xbe13c0f80f)) (.fork (leaf 0x15e2b45582b) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x12f82e)) (leaf 0x1ba3646a8c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 87 [83, 95, 119] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(inc h 2 3 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(prev h 17 7 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 22, 38, 70] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(prev h 14 4 (by decide))⟩,(up h 101 [103, 109, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(prev h 6 7 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 106 [108, 110, 98] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1f636c6589b)) (.fork (leaf 0xfe1dc33837) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x14227c4e89b)) (.fork (leaf 0x1e22c4578ad) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1ba2744d895) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xce19431843) (leaf 0xdd5b3364)) (leaf 0x1b232463889)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ce38c53867)) (.fork (leaf 0x340580a012223846010) (leaf 0x13c848))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xc157b2f4)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x2102202402803004)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x160eba296))) (.fork (.fork (leaf 0xf61bc3584b) (leaf 0x12d8aa)) (leaf 0x1b6354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1e639c728e3)) (.fork (leaf 0x19623c45883) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1ee3cc738e3)) (leaf 0x3d05e0b51642904a034))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1c22844f899) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0xe7dc8250)) (leaf 0x3b0680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1da3946686d)) (.fork (leaf 0x1422644a889) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x122894)) (leaf 0x18e31461883))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0xda1ac1682b)) (.fork (leaf 0x1de2c4578ab) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x1e61d439853) (leaf 0x1035ff260)) (leaf 0x1be3646b897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 109 [101, 125, 77] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(prev h 12 7 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(prev h 4 7 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 53 [55, 61, 37] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(inc h 15 7 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 87 [88, 85, 119] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 57 [58, 41, 121] (by decide)),(inc h 23 6 (by decide))⟩,(up h 107 [108, 111, 75] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1f23646b859)) (.fork (leaf 0xf21d432855) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x7a0ec1982b) (leaf 0x1ba3344e88d)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1f63cc71873)) (.fork (leaf 0x1b627c4d81b) (leaf 0x1428d4))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0xdb5af24a)) (leaf 0x1ae33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x14224447889) (leaf 0x126e46274))) (.fork (.fork (leaf 0xb212423809) (leaf 0xbd5732e4)) (leaf 0x1762cc5589b))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x5b036)) (.fork (leaf 0x16a2b4548a5) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xf21a432829) (leaf 0x12c828)) (leaf 0x1c234466891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1be36c6789f)) (.fork (leaf 0x19224444809) (leaf 0x11762744c))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1be36c678cb)) (leaf 0x1722d4598a5))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x1288a0)) (leaf 0x1ba3446688d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1ae27c4b893) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x121812)) (leaf 0x1822fc5789f))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0x1005f93f0)) (leaf 0x3d06c0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 21] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(inc h 12 3 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(prev h 3 6 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 90 [89, 92, 82] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(prev h 22 7 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1c23746d8cd)) (.fork (leaf 0xf61cc3583b) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1822c4568a9) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x145e84286))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xe05b924c)) (leaf 0x3a06c0d019231862048)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x13a2644a893) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0xc4d82302)) (leaf 0x1822f45d8ad))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x14620c11803)) (.fork (leaf 0x1d22a452889) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xfadee25c)) (leaf 0x1b635c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1e639c718a3)) (.fork (leaf 0x19a2744888d) (leaf 0x11f637270))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xb4561234)) (leaf 0x1822e45a839))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x10ea1b)) (.fork (leaf 0x1422744c821) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xe21a433865) (leaf 0xeb5cf252)) (leaf 0x3b8680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1fe3bc738af)) (.fork (leaf 0x17627c4e89b) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x123896)) (leaf 0x19a324628c3))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xea1942a845)) (.fork (leaf 0x17e2bc558a7) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x1e61ec39833) (leaf 0x105e04406)) (leaf 0x3d86c0d71a43184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 13 6 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(prev h 5 7 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 21 3 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 1 2 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(inc h 16 7 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 87 [85, 83, 95] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 57 [61, 25, 121] (by decide)),(prev h 24 4 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1c23646b859)) (.fork (leaf 0xf21d439855) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x2023e440879)) (.fork (leaf 0x17e2bc4782f) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1f63dc798e3)) (.fork (leaf 0x17627c4d88b) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xd95ab248)) (leaf 0x1ce324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x19e2bc4788b) (leaf 0x125643274))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0xba56d236)) (leaf 0x1f62fc5d8b3))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x4e01c)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x1d21a433829) (leaf 0xf0dda256)) (leaf 0x1e234467891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x18624c41803) (leaf 0x13683c))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1de39c678c7)) (leaf 0x1e62d459833))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1f23dc798d7)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xea1a432825) (leaf 0xe3dc037e)) (leaf 0x1ba344668c5)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1d239c54869)) (.fork (leaf 0x10e195) (leaf 0x133e604be))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0xca58d240)) (leaf 0x1fa2f45a89d))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x13e25c0f817)) (.fork (leaf 0x1762bc558a3) (leaf 0x14e86c))) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0xff5f725e)) (leaf 0x1ba3544a855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 11 6 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(inc h 2 7 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(inc h 18 4 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 89 [90, 121, 25] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(prev h 14 6 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(inc h 7 4 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(inc h 22 5 (by decide))⟩,(up h 106 [110, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xfa1ec3583b) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1be36c4f89b)) (.fork (leaf 0x1622bc54831) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1ba2744a81d) (leaf 0x144e82286))) (.fork (.fork (leaf 0xd619431823) (leaf 0xdf5b724c)) (leaf 0x1d232462889)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x13625c49883) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0xc357f23c)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1622a453889) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xf8dea25a)) (leaf 0x1e6354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1e6394718c3)) (.fork (leaf 0x15a2744688b) (leaf 0x1388c0))) (.fork (.fork (leaf 0xa611c21803) (leaf 0xb255d2b8)) (leaf 0x2f05c0b51642904a034))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x14227c48821) (leaf 0x1478de))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0xe95cb252)) (leaf 0x1be33c6384f)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1b22844c889) (leaf 0x1408d0))) (.fork (.fork (leaf 0xea1742a845) (leaf 0xd1d9c336)) (leaf 0x1a632c61883))) (.fork (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1de2fc588af) (leaf 0x1518f2))) (.fork (.fork (leaf 0xf61cc31833) (leaf 0x131832)) (leaf 0x1ee37c6b8c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 13 4 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(inc h 5 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 20 6 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(prev h 0 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 16 3 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 58] (by decide)),(prev h 9 5 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 11] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 57 [61, 49, 25] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 107 [111, 99, 123] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1f63746d8d3)) (.fork (leaf 0xf21dc33837) (leaf 0x10de14266))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x17a2d44e895)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1e638c59873)) (.fork (leaf 0x1422744d895) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x1021842c851) (leaf 0xdc5b1360)) (leaf 0x1ce35c678c7)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1a224446889) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xd212422809) (leaf 0xbf57723a)) (leaf 0x1f62ec5983b))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x72064)) (.fork (leaf 0x16a2b452825) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xf61bc3686b) (leaf 0xf4de2258)) (leaf 0x1ae354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1fe37c6789f)) (.fork (leaf 0x11e23445883) (leaf 0x13783e))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1ee3cc6b8d3)) (leaf 0x17a2e45a895))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x2023e4748d9)) (.fork (leaf 0x1822844f89d) (leaf 0x14d693524))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0xe6dc6250)) (leaf 0x1da3746688d)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1e23b4728cd)) (.fork (leaf 0x13225c4a889) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xb215429815) (leaf 0xce595242)) (leaf 0x1fe2fc5789f))) (.fork (.fork (.fork (leaf 0x7e0e41b833) (leaf 0xda19416825)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x1021c434831) (leaf 0x1025fd260)) (leaf 0x3d06e0d81aa34862094))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(prev h 12 5 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 4 3 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 61] (by decide)),(inc h 19 5 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 15 5 (by decide))⟩,(up h 102 [110, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(inc h 8 5 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 31] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 56 [52, 64, 24] (by decide)),(inc h 23 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1ba36c6689d)) (.fork (leaf 0x102a03) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x17e2ec578ab)) (leaf 0x1e22c456891))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1f23d4728d5)) (.fork (leaf 0x14227c4d897) (leaf 0x144858))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x12781e)) (leaf 0x1b6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1d239c728a9)) (.fork (leaf 0x1aa2d44a893) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0xc6d8623e)) (leaf 0x17a2ec5a83d))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x15222414809)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xfa1b435865) (leaf 0xfbdf03de)) (leaf 0x1e635c69853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x1da39471865)) (.fork (leaf 0x19a2744680d) (leaf 0x12163b272))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xb6565234)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x2023fc60881)) (.fork (leaf 0x1822844e821) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0xed5d3254)) (leaf 0x1a233c668c9)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1b62744d893) (leaf 0x13be70280))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xd5da4246)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xea1cc2a853)) (.fork (leaf 0x1de2bc5588f) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x132834)) (leaf 0x3d86f0d81ae34863096))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(inc h 6 4 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(prev h 21 5 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(inc h 1 6 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 17 4 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 10 6 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 87 [85, 71, 119] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 25 0 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1f23646b8d5)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x10960b414))) (.fork (.fork (leaf 0x820e41b819) (leaf 0xea1cc32863)) (.fork (leaf 0x17e2bc5388f) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x1418d2))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x124818)) (leaf 0x1ca354668c5)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1ea3a472865)) (.fork (leaf 0x15e27c4888f) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xb7d68236)) (leaf 0x1f62fc5e8bb))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x20238460881)) (.fork (leaf 0x1c629451883) (leaf 0x149862))) (.fork (.fork (leaf 0x1d21c434867) (leaf 0xee5d53a8)) (leaf 0x1a233c66891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1ba3546685d)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x114621440))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1f63cc5d8b3)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x13e26c4b81f) (leaf 0x148689510))) (.fork (.fork (leaf 0xda1a432863) (leaf 0xe2dbe24e)) (leaf 0x1b633c6588b)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1e23a473869)) (.fork (leaf 0x1aa2d44c895) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0xc7d8830e)) (leaf 0x1822f45a8ad))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x13a2340e80d)) (.fork (leaf 0x15e2b45588b) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0xfcdf23e2)) (leaf 0x1aa34c4a855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(inc h 2 2 (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(prev h 17 6 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 54] (by decide)),(inc h 14 4 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(prev h 6 6 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(prev h 21 7 (by decide))⟩,(up h 106 [105, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1f636c698cb)) (.fork (leaf 0x1ee1dc39837) (leaf 0x134838))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1be35c4f897)) (.fork (leaf 0x1622bc56891) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x17a2744d895) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xdd5b324a)) (leaf 0x1a232463889)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1ce38c63867)) (.fork (leaf 0x1a22c448889) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xc0d7a2f2)) (leaf 0x1f62ec4d83b))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x79072)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xf61b43582b) (leaf 0x12d82a)) (leaf 0x1ae35469853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x15623c45883) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1ea3cc728e3)) (leaf 0x1ea2d452895))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1822844f899) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x1ce1a433827) (leaf 0xe75c738c)) (leaf 0x3b06e0d019a3284604c)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1da394668ad)) (.fork (leaf 0x1b22644b889) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xea15429815) (leaf 0x122814)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0xee0e41b833) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1622bc5588f) (leaf 0x1508f0))) (.fork (.fork (leaf 0xea1cc31833) (leaf 0x102dfe3fa)) (leaf 0x1ee37c6c8d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 12 7 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(prev h 4 6 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 53 [54, 61, 21] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 19, 115] (by decide)),(prev h 15 6 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(pinD h 9 0 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 59] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 87 [88, 85, 71] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 57 [58, 49, 25] (by decide)),(prev h 23 5 (by decide))⟩,(up h 107 [108, 111, 123] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1f23646b899)) (.fork (leaf 0x1ea1d439865) (leaf 0x10c611266))) (.fork (.fork (leaf 0x104139) (leaf 0x17a2b44e88d)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1f63cc718b3)) (.fork (leaf 0x17627c4d81b) (leaf 0x142854))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x12589a)) (leaf 0x1ce35c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x12223c46889) (leaf 0x126645274))) (.fork (.fork (leaf 0xa212423809) (leaf 0xbcd722e2)) (leaf 0x1f62fc5d83b))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x5a034)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xf21a432849) (leaf 0xf25dd256)) (leaf 0x1a233464851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x15224444809) (leaf 0x11762726c))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1ba36c668cb)) (leaf 0x17a2e45a8b3))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x128820)) (leaf 0x1da374688cd)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1ae27c4c897) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xcbd9031e)) (leaf 0x1822fc5d8af))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x13a26c0e81b)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0xffdf83ee)) (leaf 0x3d06e0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(bitC h 27 0 1 (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(prev h 3 5 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(inc h 18 7 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 90 [89, 92, 94] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(prev h 7 7 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(prev h 22 6 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xfe1ec3583b) (leaf 0x11161b434))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1da394568a5)) (.fork (leaf 0x1e22c457831) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x145683504))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xdfdb836e)) (leaf 0x1d236464889)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13d84a))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0xc4581300)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x12620c09803)) (.fork (leaf 0x1722a452889) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x12e8ac)) (leaf 0x1e636c6b8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1e639c718c3)) (.fork (leaf 0x15a2744888d) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x11a804)) (leaf 0x1822e45a899))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1f636c5d87b)) (.fork (leaf 0x1c22844e899) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0xeadce252)) (leaf 0x3b86f0d019e3284704e)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x13e2744d88b) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x123816)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x20230440841)) (.fork (leaf 0x1de2c45782f) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x1e61ec39853) (leaf 0x105e04262)) (leaf 0x3d86f0d81ae3184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(prev h 13 5 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(prev h 5 6 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 16 6 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(pinD h 10 0 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 59] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 57 [61, 41, 121] (by decide)),(inc h 24 4 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1c23646b899)) (.fork (leaf 0xf21d439865) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x2023c440871)) (.fork (leaf 0x1de2bc5382f) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1b627c4d893) (leaf 0x13e675282))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xd8daa248)) (leaf 0x1ae324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x19e27c4788b) (leaf 0x124e42274))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0xb9d6c236)) (leaf 0x1f62f45d83b))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x87)) (.fork (leaf 0x16a2a4528a3) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x1d21a433849) (leaf 0xf05d9256)) (leaf 0x1c234467851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x14624c41803) (leaf 0x115623444))) (.fork (.fork (leaf 0x10313d) (leaf 0x1be35c678c7)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1f23dc798e7)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x14968b514))) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0xe3dc024e)) (leaf 0x1da3346588d)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1d239c64869)) (.fork (leaf 0x3283504e09812a24842014) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0xc9d8c240)) (leaf 0x17a2d45683d))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1762b45582b) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0xfedf63ea)) (leaf 0x1b23544a855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(inc h 11 5 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(inc h 2 6 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(inc h 18 3 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(bitC h 29 0 1 (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(inc h 14 6 (by decide))⟩,(up h 102 [101, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 106, 10] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(inc h 7 3 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(prev h 22 4 (by decide))⟩,(up h 106 [108, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xfa1ec3986b) (leaf 0x110619430))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1e22c4578a9) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1ba2844e88d) (leaf 0x144681286))) (.fork (.fork (leaf 0xd619431843) (leaf 0xdedb624c)) (leaf 0x1b232462889)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1a625449883) (leaf 0x12c651278))) (.fork (.fork (leaf 0xa213c25847) (leaf 0xc2d7e23c)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x640a813024043084)) (.fork (leaf 0x15229c52889) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xf85e925a)) (leaf 0x1b635469853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1ce39471863)) (.fork (leaf 0x19a2444688b) (leaf 0x138840))) (.fork (.fork (leaf 0x9611c21803) (leaf 0xb1d5c2b6)) (leaf 0x3d05e0b816a2c852034))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1c22844f891) (leaf 0x14785e))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x1298a2)) (leaf 0x1de344678c7)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1da3345686d)) (.fork (leaf 0x1722844c889) (leaf 0x140850))) (.fork (.fork (leaf 0xb215422815) (leaf 0xd1d9c244)) (leaf 0x1c631c61883))) (.fork (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1622bc1882f)) (.fork (leaf 0x17e2c45788f) (leaf 0x151872))) (.fork (.fork (leaf 0x1e61dc39853) (leaf 0x103e003fe)) (leaf 0x1ee35c69897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 13 3 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 35] (by decide)),(inc h 5 3 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 20 5 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(prev h 0 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 103 [104, 99, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(inc h 9 5 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 11, 59] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 57 [59, 41, 121] (by decide)),(prev h 23 7 (by decide))⟩,(up h 107 [105, 123, 75] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1be3746d89b)) (.fork (leaf 0xf21dc39837) (leaf 0x10d613424))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1de33c5788f)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1e638c69873)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x1021842f851) (leaf 0xdc5b124a)) (leaf 0x1ae31c61847)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x16224446889) (leaf 0x128649276))) (.fork (.fork (leaf 0xb212422809) (leaf 0x11d88a)) (leaf 0x1762cc4d83b))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x6a054)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x1d21a432829) (leaf 0xf45e1258)) (leaf 0x1b635c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1be35c4f85f)) (.fork (leaf 0x1922a444809) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1be36c6b8d3)) (leaf 0x1ea2d4598a5))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1ee39c6b877)) (.fork (leaf 0x14227c4e891) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0xe65c5388)) (leaf 0x1da3346288d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1d239454869)) (.fork (leaf 0x10d197) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xb215429845) (leaf 0xcdd94242)) (leaf 0x17e2ec5783f))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x14227c1081f)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x101dfc260)) (leaf 0x3d06e0d81aa34862054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 109 [110, 111, 77] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(inc h 12 5 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(inc h 19 4 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 90 [89, 82, 122] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 15 4 (by decide))⟩,(up h 102 [98, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(inc h 8 4 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(inc h 23 3 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1f61ec3583b) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x17a2ec568ab)) (leaf 0x1822c456891))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x146685508))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xe0dba372)) (leaf 0x19e3346588b)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1d239c728c9)) (.fork (leaf 0x1aa2744a893) (leaf 0x13065927a))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0xc658523e)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1322240c809)) (.fork (leaf 0x1d22e454889) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xe21b43582d) (leaf 0xfbdf025c)) (leaf 0x1e635c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1d239471865)) (.fork (leaf 0x15a2744680d) (leaf 0x1398c2))) (.fork (.fork (leaf 0xca15424845) (leaf 0xb5d64234)) (leaf 0x1f22e45a899))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x14227448821) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xd219c32829) (leaf 0xecdd2254)) (leaf 0x3b86f0d019e3286308e)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1de39c5786f)) (.fork (leaf 0x1762744d893) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xd55a3246)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1a233c2884f)) (.fork (leaf 0x17e2bc5588f) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x1e61cc29833) (leaf 0x107607262)) (leaf 0x3d86f0d81ae34863056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(prev h 13 7 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(inc h 6 3 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(inc h 21 5 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 1 5 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(inc h 17 3 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 10 5 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 57 [41, 25, 121] (by decide)),(inc h 24 7 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1b235c6a859)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0xee1cc33863)) (.fork (leaf 0x17e2bc5382f) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1f63d479873)) (.fork (leaf 0x1b62744d81b) (leaf 0x13de74282))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xd7da8248)) (leaf 0x1ca33462845)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1ea39462865)) (.fork (leaf 0x19e2bc4888f) (leaf 0x13a844))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xb8d6a236)) (leaf 0x17a2ec5589b))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x85)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x159eac292))) (.fork (.fork (leaf 0xf21a433829) (leaf 0x12b826)) (leaf 0x1a233c64851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10210d) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x14622c41803) (leaf 0x114e22442))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1da394668c5)) (leaf 0x1762d459833))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ea3945a875)) (.fork (leaf 0x1be27c4b81f) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xda1a432845) (leaf 0xe35bf24e)) (leaf 0x1ba334658c5)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1f23a4738a9)) (.fork (leaf 0x16a2744a815) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x120810)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0xba1540e815)) (.fork (leaf 0x1762b4558a3) (leaf 0x168eca592))) (.fork (.fork (leaf 0xe21bc35867) (leaf 0xfe5f525e)) (leaf 0x1ea3746c8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 11 3 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 2 4 (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 0 (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(inc h 14 5 (by decide))⟩,(up h 102 [101, 98, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 51] (by decide)),(inc h 22 3 (by decide))⟩,(up h 106 [108, 110, 122] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1ee1dc33837) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1622bc56831) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x17a2844e895) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xce19431823) (leaf 0x12681c)) (leaf 0x1d232463889)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1ee39c53867)) (.fork (leaf 0x12e25449883) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x11e80c)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x610a212422843084)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xf61bc3582b) (leaf 0xf75e725a)) (leaf 0x1e636c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1ce394718c3)) (.fork (leaf 0x15626c45883) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xa611421803) (leaf 0xb0d5a2b2)) (leaf 0x3d05c0b51642904a034))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1fe3ec798db)) (.fork (leaf 0x14227c4c821) (leaf 0x15069928c))) (.fork (.fork (leaf 0x1ce1bc33827) (leaf 0xe7dc838e)) (leaf 0x370680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1da3945686d)) (.fork (leaf 0x1722644a889) (leaf 0x13866927e))) (.fork (.fork (leaf 0xba1642a815) (leaf 0xd0d9a244)) (leaf 0x1a631461883))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0xf61ac1d82b)) (.fork (leaf 0x17e2c4578a7) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x1e61ec3b873) (leaf 0x1035ff3fc)) (leaf 0x1ee3646b897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 53 [55, 61, 21] (by decide)),(inc h 20 3 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(prev h 0 2 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 51 [55, 19, 115] (by decide)),(prev h 15 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(inc h 9 3 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 57 [59, 61, 121] (by decide)),(prev h 23 6 (by decide))⟩,(up h 107 [108, 123, 75] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1b235c4c859)) (.fork (leaf 0xfa1d432855) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1da3345688d)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1f63cc69873)) (.fork (leaf 0x1b62ec4d893) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xdbdb024a)) (leaf 0x1ce33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1a224447889) (leaf 0x13b846))) (.fork (.fork (leaf 0xd212423809) (leaf 0xbdd742e6)) (leaf 0x1f62ec598ab))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x5d03a)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x1d21e434865) (leaf 0x12c8a8)) (leaf 0x1e234466891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1be35c6789f)) (.fork (leaf 0x15226444809) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1b235c6a8d3)) (leaf 0x17a2d459895))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0xe5dc4250)) (leaf 0x1da374668c5)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1f23a472869)) (.fork (leaf 0x1ae27c4b817) (leaf 0x13f84e))) (.fork (.fork (leaf 0xe615429843) (leaf 0x121892)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x13e26c0f81b)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x14f86e))) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x130830)) (leaf 0x3d06e0d81aa3484a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 12 4 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(prev h 3 7 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 90 [89, 94, 74] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 15 3 (by decide))⟩,(up h 102 [98, 110, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 23 0 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1f61ec3986b) (leaf 0x13583a))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1de39c578a7)) (.fork (leaf 0x1e22c4568a9) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x145e84506))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xe05b9370)) (leaf 0x19e334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1e23a4738e5)) (.fork (leaf 0x16a2644a893) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0x11f80e)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x18620c21803)) (.fork (leaf 0x1722c454889) (leaf 0x164ec2582))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xfb5ef25c)) (leaf 0x1b635c69853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ce38c51863)) (.fork (leaf 0x19a2b44888d) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xb4d62234)) (leaf 0x1f22e45a8a9))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1822844e891) (leaf 0x148860))) (.fork (.fork (leaf 0xf21a433865) (leaf 0x12a824)) (leaf 0x378680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1de39c678af)) (.fork (leaf 0x1b627c4e89b) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xd45a1246)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xde19c27847)) (.fork (leaf 0x15e2ac5388f) (leaf 0x152874))) (.fork (.fork (leaf 0xe618c29833) (leaf 0x106605262)) (leaf 0x3d86f0d81ae3484b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 61 [57, 53, 125] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(prev h 13 6 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 21 4 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 113 [115, 81, 49] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(inc h 1 3 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 17 0 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 10 3 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 57 [49, 41, 25] (by decide)),(inc h 24 5 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1f23646b8c9)) (.fork (leaf 0xfa1d439855) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x2023f44087d)) (.fork (leaf 0x1de2fc5782f) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1f63dc79873)) (.fork (leaf 0x1b627c4d88b) (leaf 0x13f677282))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xd9dac248)) (leaf 0x1ae33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x125643484))) (.fork (.fork (leaf 0x101147) (leaf 0xbbd702de)) (leaf 0x17e2ec5983b))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x4f01e)) (.fork (leaf 0x16a2b4528a3) (leaf 0x14a864))) (.fork (.fork (leaf 0xe21a432849) (leaf 0xf15db256)) (leaf 0x1e234467851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1be36c6b89f)) (.fork (leaf 0x18628c41803) (leaf 0x1368bc))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1ee39c6b8c7)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1f23dc738d7)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xd219422825) (leaf 0xe45c124e)) (leaf 0x1da344668c5)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1e23a4728a9)) (.fork (leaf 0x13e2644b893) (leaf 0x13466127c))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xcad8e240)) (leaf 0x17a2d44e83d))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x4207c0e81b)) (.fork (leaf 0x1762bc5588b) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0xff5f73ec)) (leaf 0x1aa3144a855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 11 7 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(prev h 3 3 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 36] (by decide)),(inc h 18 5 (by decide))⟩,(up h 104 [103, 120, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(inc h 14 7 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 7 5 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(prev h 22 5 (by decide))⟩,(up h 106 [98, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0xfe1ec3986b) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1f636c5d89b)) (.fork (leaf 0x1822c457831) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1f23d4798b5)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x144e82502))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0xdf5b736c)) (leaf 0x1b234464889)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x16625c49883) (leaf 0x12d653278))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xc357f2fc)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1d22a453889) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xf95eb25a)) (leaf 0x1e635469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1e6394718a3)) (.fork (leaf 0x19a2744688b) (leaf 0x11de34270))) (.fork (.fork (leaf 0xa612c21803) (leaf 0xb2d5e2ba)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1f63cc6d87b)) (.fork (leaf 0x1822844f821) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xe9dcc252)) (leaf 0x3b86f0cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1e23bc738af)) (.fork (leaf 0x1b22e44c889) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xba15422815) (leaf 0xd259d338)) (leaf 0x1c632c61883))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0xee1cc1b833)) (.fork (leaf 0x17e2c45782f) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x1e61ec39863) (leaf 0x1318b2)) (leaf 0x1ee37c6b897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(prev h 13 4 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(prev h 5 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 20 7 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(prev h 0 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 125 [121, 109, 61] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 16 4 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(prev h 9 6 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 57 [61, 49, 121] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 107 [111, 123, 75] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1f637c6d8cb)) (.fork (leaf 0xfe1dc39837) (leaf 0x10de14426))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x1ba3544e895)) (.fork (leaf 0x1622bc568a9) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1422744d81d) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xdcdb224a)) (leaf 0x1ae33c63847)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1de39c71867)) (.fork (leaf 0x16228448889) (leaf 0x12964b276))) (.fork (.fork (leaf 0xd214424809) (leaf 0xbfd782ee)) (leaf 0x1762ac4d83b))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x73066)) (.fork (leaf 0x1ca2d452825) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xda1ac3184b) (leaf 0xf55e3258)) (leaf 0x1e635c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1be33c4f85f)) (.fork (leaf 0x13623445883) (leaf 0x1378be))) (.fork (.fork (leaf 0x17e0fc1b81f) (leaf 0x1f63cc6d8d3)) (leaf 0x1ea2e45a8a5))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1c22844f89d) (leaf 0x14685c))) (.fork (.fork (leaf 0xde1a433827) (leaf 0xe6dc638a)) (leaf 0x3b06e0d019a3104604c)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1422644b889) (leaf 0x13766727e))) (.fork (.fork (leaf 0xba15429845) (leaf 0xced96242)) (leaf 0x17e2bc4f83f))) (.fork (.fork (.fork (leaf 0x720dc19827) (leaf 0x15a29416825)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x1025fd3f8)) (leaf 0x1be3646b8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 109 [111, 101, 125] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 12 6 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(prev h 4 4 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 37] (by decide)),(inc h 19 6 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 95] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(prev h 15 5 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(inc h 8 6 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 19] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 23 4 (by decide))⟩,(up h 107 [108, 105, 111] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1ba36c6685d)) (.fork (leaf 0x104a07) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x17a2ec5a8b3)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1f23d4728b5)) (.fork (leaf 0x14227c4781f) (leaf 0x1448d8))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x12789e)) (leaf 0x1b63346588b)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1d239c72869)) (.fork (leaf 0x16a2744c895) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0xc758723e)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x19222424809)) (.fork (leaf 0x15e2b4558a3) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0xfc5f13e0)) (leaf 0x1e636c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1ea39471865)) (.fork (leaf 0x19a2b44680d) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0xb6d66234)) (leaf 0x1f22e45a839))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x2023e460881)) (.fork (leaf 0x1c22844e821) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xe21a433849) (leaf 0xeddd4254)) (leaf 0x1c2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1de33c5786f)) (.fork (leaf 0x1762744d88b) (leaf 0x13be704de))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xd5da4346)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x20238440861)) (.fork (leaf 0x15e2ac4782f) (leaf 0x153876))) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x108e0a264)) (leaf 0x1c23646b8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(inc h 6 5 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(prev h 21 6 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(inc h 1 7 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(inc h 17 5 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(prev h 10 6 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 25 3 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x38e2276c4ed190918162768c828bf713b464045f589da31fa2e2c4ed18f912b62568ba08b7712b45cf45b9895a2e722dbc4ad173516d62568b98896312c45c945b389622e422d8c4b1171d16be2588b8c8b5b12c45c544dd89ba2dd22d5c4dd16e516a626e8b708b1b13745b7458589ba2db22c1c00b16c916062788b0c8af313c4585457789e22c222b9c4f1160d15c62718aea89d313a456d456f89d22b62275c4eb1599141e2758aca89bf2af428384df155d15ae2838aaa89b3262c26c44cb930e132a146c989051901164c280448ad320a452a882c8a83267c4aa871d115114ee3d9884b104d14b630e8a1b0c3514a62d2861a8a4f187c2ca85da8a4b15a42b589ae8a47267437f88bb1121148637f88bb0e69147e24e84bd0f5212ca27cc0ed131d13b663c800118f5139e5bb859d16f1139603d807689c32b8c57284c7898e264a26ecb69093e2daa258cb871712050e2d489950286267a257cb7713be2de2256cb9509462e5a071cb5516a62c9c4ec8b2881c32cf40708b3e8017002c5a78b3d167e08ac00584ef09e22d3c0718afd161a2c7c00584f109c62d3c0718b51166a2cdc5938b2916362c2c28f8afa84572c444eb8b1281c72cfc59e8af3139a2bd2005c52101c613c458784ef160213b457884e915c208ac25784b109ba1384256800b1c6e38d4538400b801629fa256c4ad151913862728a9689bb138455244b189ba2ad2257c4af158908ae2738ad281c713c427784e309d213ac5918b2516222c4c5868afd15fe2bcc57a8aed15b62b3407184df09622ab45578aa9153a08ac54d40e3957a2adc55c80e309f1148627884ef09c62ce459d8b271652144c58f8b0d15fe147e5758ae313922b92289cb29164e2c444e98b128a0f141c54c849b1535141e2588a9c89f315044c744f19606128458244ef89c613b457744e389de13c427184df09622afc5608ab9155a2abc5548a9d04522a6a278c4eb159d13be2748adc89db13b427584e715a113b62748ade89d72b1c0018ac889d32b5424e8ad689cf12bc2718ac2895f13742578ab289bb138426e8aa289c313942708a9489cb13942738e351c6629ba273c00b14f913962568a8a89c712bc26f8ab0895f13742578aa089bb138426e8a9289c313842718e331c6229b2271c00b14f513862568a8889bf12bc2588a9e895f13742578a9089bb137426f8e311c5e29aa26fc00b14f113762568a86896312bc54784b109ba38b47158a6689bb002c53a44b1895a2a0a257c4af096238bc7168a688963002c53b44af950a12b64c48a808017261453940098012284400544ab8012283c00544a98012283400544a78012282c00544a5801227fc0054007801227cc0054005800a26fc00344a3800a26f400344a1800a26ec0034003800a26e40034001800226dc001449f800226d4001449d800226cc001449b800226c400144999316261c4d54497931226144d44495930e262c4d34493930a26244d244678016260c0044465801626040044463801625fc0044461801625f4004445f92f2002a22ec95d0015116e480800a88b31ccc00344578e62001a22ac72f000d114e395800688a31ca4003444f8e4e001a226c725000d112e391800688931c8400344478dde000a222c6ed000510e6375800288531ba400143e58dce000a1eec6e500050e3e2dd8006868b16e400343438b6e001a18ec5b5000d0c6e2d98006858b16c400342bf8b5a001a15dc5ab000d0a8e2c280028543160c001429f8b02000a14ec4ef000d0a6e2768006853313ac003429789d2001a14ac4e7000d0a4e27280068523138c003427389c2001a138c4df000d09be26e800684db12c4001426b895e000a134c4ad0005099e255800284cb129c00142638946001a130c4a1000d095e24f8006849f127400342418936001a11ec499000d08de24b80068467125400342318926001a117c465000508b623080028457117c001422988ba000a10fc00708b6001210ac00708b200120f7c00708ae00120f6c00708aa00120f1c00708a600120edc00708a200120e6c003089e00020dbc003089a00020cfc003089600020cac003089200020c9c003088e00020c8c003088a00020c1c429001106061ee800882cb0c74004415d863600220a9c2a10009054614f8004829f0a74002414d853600120a5c2990009052614b8004828f0a54002414585260012090c2910009047e1388000823b09ac000411b84d20002089c26500010446131800882170984004410982a60012083c14f000904060a6800481cb052c00240c58292001205fc147000902c60a2800481570484000409b823e000204cc11d0001025e08d8000812b026c002409381320012048c0970009023e04a8004811b024c002408b8122001203ac08f000901ce046800480e3022c002406d80e60002035c071000101a6036800480cf01ac002406580ce0012031c06500090186031800480bf0184002405d80ba001201ac035000100ce0198000806300c4000402f805e0002016c02d000100ae0158000805300a40004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x135c43c87af131a252c4c947fd931a15644cb85368e672f745f9452f807200f4013802500c61bd412f80f1005626344cc883d005200ec4c888610a5e1ff439988a68ffb009c01280630dea097c07880030936215c3fe495d8ff6288c3fa40f181e2263a12fc03b007200f4014802b04be25724dcc5c10d5d25764cc898d107a26e44ae89a0937326443ca8998936b26d44cc49b793420ccc1e689128fb71f6c4cd49b587ca1cf441749b38e3a23dc3b84961864625824d8c9a1066611161e7891287cb26641f284450ec1097e12f899492f320f44bc49ab872e26b24d4c8ad149a22c24d3c44f093126964c7825901e524662e385910b0d0eae4d083ab14020eba489c3ab1341202e4cf89550dd222b2137c26f05261542164cde1094e378a12fc027005200e44c6803b1322218437a8063007a00ac012849b134a26444cc898d0006097c42d82c90e661ff2164c82513220b242ca89928593216c3fe8991134226a41648919064226742cd89928593216c3fe89991342123c1648a051016244a12fc98d1322263c4d380f304be170428188f2935312fc4c9499784de0a4c2ab42c989321c3c3b882c907551ff63fe84d5132d269e4c7825301e5269601d8991133200e401e87948e671ccc4d04997933e1ff447b871d12aa1ba43b688b30b4e16943dd87fb0f3b0a443ce498b8652101a4c4c739105d255e6d88db31196233424c48ff931e23ae12d80f290ef03cc4c7474f89321bf43ed46f5932a21dc01d8991133200f401c8003005200ac24d895709ae268c4c98027004a018c0738987091e00ac01489990076264424d8003007200f443b895713421ccc4cf88eb075e23fc471899d075a0cbc4c6801109721bd424a87370f7e1c5c37988550e9e1dea4c3c98f139603b24abc991131a21844c689931297266441e84bf1295229e4c68999107a264435f85c1058a255a43bc039007a266401d8991114d135e43b89a08113022426b898e9307343c69249819aee12946bc49719c0625c24bfc9fd080925f619483fe92f3140c4b687391055243e4878e0c92e3243c705496f887613dc3d9882c85f70bec4cd4967917222dc4d746f58b7e169c394454d92ce25ea073c6f501ce135c01c898d0a9a1b5a4b0c411080d22be457899e8aa7154c2a8494b897221722a9ca190aa51c1e13e87069227244c4cc84990dfe267419083aa8e0f1c1c4ce42c59322175c16285d4922b267c4558a65115d217e4aa89148a9b217c247854c8f5f263441e88790a5d1bd601d8039007a00a4015800309361ebc4a589a1134626644c686f5086e20f442885030e7220aa37ac9a3132226644c68877107a21e44128993097212fc2c785950932125437a891292bb26644c889a310ee263435f85c1104a175c162898d0d7e26644abc5030e7214cc3b182930dcd25463208586929700ec4c88999007200f43ca47af807600a401c803d131e0224015849b129626844cc898d0f5e20f44b888c08f5f263440587ae929700e401e8999007626443ca48818a0625b441642fb85f227d417d47af9332264442c87fd0e66244c4c680030d7e170441285d7058a1ebc3d6870f09320a4c28185328f5f0a5c3d7480b907a26623fec99f10161c744aa87fd110124f62eb893b8c4218944d743df894e0f7a499cdb106fa36ca1efc3b906ea0f1c1ef49239bee10646fc491991fe0eaa48bc77914361dda48ac71d0fe1244e4cc876114a21d7a487ce0709523822486c73d0f7e1bd437948a7914e26322a6c54d131d241e21d883d12031ce443e48fb8b2a174c1a1866c9107194432784948f771eec44148f38d52290c357454d8a9628942a648c5853a1262297c52f131913f627e853091831ce43b547f990961fe2453c6bf0e69220e3dc84949103169c4aa871d092a1ee43f8487d89ee21ee42a882a90f31b1c4c9487791c623ac4ce8329075921c614c831b0931218e3bf8781135d14be2988a250a5d2186363899290bb26444cc88250b1e165424a84990e7a1bd43b048259322175451c85d29017267c47b871d12aa1db43fec7bb0fe11fbe4a68953135d1fb638a876e8f930d5c4fa83588e6723ac3998a0507591ebe22984988f5b1fe452e87f28f3b116424c420598460814612479782820f3c0d547718ee229443b74795931a1afc39a473391c623ac399899c8da31b444cd476d933e1ba42a0476b8f66212c418475b8dae1aa23a8c7bf092902260448994880310044d14735931a20f428185308e670c841d8473189321b9c387877689930204264899a8e5f26741a9835b020e0de424b407d80f601f449b899a8e5b264423b86230bb91cae3f8844d0fed1ca624f86490b1e161a393c14106d11c962d386128e471c643f847218ff2293c3fb470d8b7e19ba378c961126223a44bb46ef93261dfc3c086650cda24c449789af0ce619c633886e68ddb1dcc52687768dd724dc49d82f48dd321cc43a84948dcf1e0c3be84988a6b14d44c646e586661b8621083fc8dbf211c42689ae8dbb108c4ca46cd90021b3236ac99f129e1c4c46288aa8da3194c3eb86cd900a126229cc539131901f603e86648d8b2654210808703e919be2d388750b0d198e30e8a370c2d197607b80f9092d19664a489370809195e3ce87a10929194e4cd87d308a61f5a326c2d905ae124a18cc3190c971e6c41646159c52)) (q (ReplayFast.packedGroup 6 0x7f60fe8994876b0ed44d0489191222672449c893133917662ec89908ba7174c4c845db8bb626422eac5d51321225644a899c8ec31d844cc4927895625da3b2c7651331249649389a2923f00244bd488b923e268a332c665132516a6445899c8aab24a44d14551924a268a2a7c921134503ae075898e81d303a44c743ff87fe268a2a5c551131d12ce24e84b289d715544c7447f8a96263a221c54f131d0e16004844286ff0dfc1c289ac8087010c4cc847f132108ae2d4822b16ba2d7c5aa8b5301c6270c1158b5d01c62d4c5aa8b5f0ac22cfc5a18b2d09d62c442828b129387263407f898f167a2d0c59684eb0aef2c4428a8b128457297c2bb8b3f167a08ac2bb8b3d14f6297c53c84eb165e2c542b989ff09c215bc2838a250ad62a9c4e18aa894f715dc59e8a5f131a2ca45968a7909d508ae5938b2d045613aa53ccb11014a2c4a53bc253046929d669e86f51a7d29ce3538a3d0d55009e35f8026832f065c4c84a71854a0a9c2494a6f931a1ae4262853494db209c529882c8f4726841d983b112e61e8a535c98f04b601540744a6997ae189c5ec479790aa1ce43bb432d865a124a034c0090866110a030c06900c21e5a077c0ef131d11a624d873b091a11a2294c61f0a5128965128aba8aef15dc5a3425f84be37f2533c25f1bf5297e2bb8b4889c3138457349ff93fe2bda3e9c99b0e06210c3e947638ec6266252cc9a1077e0f4419083b294ab34f44038d3e94a320f43d788290e7e1252526c7451051292631881c70932290e00284969473317c36d8c5c93bf30cc6088c1893b733ac3c28cec9263263406a89cf01a523e636b86a48fff144435247a58d6e1a9a3d1c745104d0f4647c83d1133d1d7e0a0836e8dc31b9c4ef84988b0704fc4ca4579926224bc4d7457190061ffc4d7453d8f3e1e8c28ec6e11345144e1eb815b076d13c6238876083b307640eb849289df266411e82610ebd138e183880713350dae1b5899e89bb126c23444b1932619b451a8668895f267c1b7836902921c7c14644ad932624d42c9866485ab1ea43d2849481c333ac16a8cec81bf20ac52c8826801712bc4ed84ad096213a45c284dd0af215c400584e309de13c45b28b5316ce2c4428980df16262c445aa8b5315c62b94059851d1319037e5758aff01c22c4c5888b5516a62bcc57a80df0a7a263a070cb0d15f62c2c5908b3501c22d2a2b8c5711636160c0718b308af3160c0718579166a2d340058b6693b705a45d744af97862f044ed8bb1095e2eca4edc4e9170216cc2dd85ab82d22eb2274c5ab13b615dc5a684e90af22cda4edcb630aee2d1c59e8b3f16c22d544ed8b528aef13a45998b310a2613ae26f8b1689d3137c2b88b1c89bf15dc51c8a4309d213ac51284de948713845744a3993fe2be2512cab709222ae250ccc6b000e31b2509cca5000a329a508ccb30e8a32d2428cd6d10a235aa209c999082626746e788e51b99104e6e683c11b9d097e12f8df9128e37da12fc99d04be37e42098df684bf097c4d14a0f9c3212ac70d45819c42002471145798ae22c842c089ff09de2bf22b8c579141e13842b84a0f93fe2bea270cae313262b9427084c9131905a65d181691746172c5d2416993222e940b489a0941b325c38f8c98941707d44ca4a07807212543a08826940b264c49a8a018b3619924ffcaf301122bd24facb5316aa15ec2ba849893e7339467c8cfb19d633b466f89fb19ad27b64cc873f107a11bc3b049e78942125a4f1c999107a266423c873d0ec1277e37e876893b319ac4c943919b620e446d947898f1212624ebc99f06460df41b543839b620e0c6d949d58cee19cc43147d18fa2266a0e4c1c91359274e30982bf0c2d19de33b867b0dcd27366118c250cfe264a0ffc1ff1329104e20989471339100e20189a29393263c28889bf8dae152a2ebc5d71321251e4a38992937b263c2a788a71377156c24c49978e3a1fea29bc537131925be4ce83bf06560d4a4a5c37906f6125a49cc0a70152124a491c341067e124a3ccc3bb078626b23c9c7930f321262483c99b0fae29243ec48a7931e153c138854a911b1f4c4cd487988220ca42044861911a26723cec7fb0f3a1fc2424cdb1117e36ca3a8c82f145e20c213ec41904fa221c1aa43c18782268231ec12f0f910aa615483b08c7726841d989f9075910de4ce837b025e0d62107c84910a626ba076c96d0f82145c41340e79846083c612403d8afa15fc4d7403b8c7a18ec4d740398f821d42013c5c70c9e1a9a012c039007a03b401289a3133210dc4d0402581da268c01e803b132200e44c6802510c22682012c98f00c6009401384f901ce03ca21bc98d086e20f427b88550e7220aa430c437086a140c35f85c10db61aa242dc73d092903b64d08039131a00ec4c880ed0a5e00f448389988f5f1efc3d743e593320f943d7c73d105114be35f852e84bf37dc6fc89231272266a076c027004a018c12f80f1131e03b44e5899484bf00f44cc8039131a26843d7885b04be00e401d89910f5e263435f852e8f5f268401e80390f5e10ec4cc898d107a23023d7c027004a018c01c898d00762644073898f01e61afc2e086db0a0623ca37ac81710221262297c5c109ea1b5c479425f907a25ba01ec03b1322266401c898d00c600f4001802900560094013849b0dea097c078852f1346) (ReplayFast.packedGroup 6 0xcae195832c92c325844d14ac783aa074c2494ac584f209d2561c13d12ed2b060d681b1092d251e128823b02ae08d220cc9470832267255fc5090965210e189884313352af6436886f09292aee4368715120520fe41f89988e0b1c144cc4ab9933620dc44646f18b821adc35646c98b9e146435244ab907612ac36486f0956f263406e89c701ad2ad609f8368956701fc06c4a859b2636922dccd871ac616e253dcd411aa529e64ba8d3294bf34646994a499a3234b251cccf11a0d28b66638cda9433331c6704a1194322842512cc291879284e6148c42941f300460a4a0d9802306a2dac5b517e505a60b48bce93ff2edc5e749c382d22f224c5cbb71791261e4bd8a7b1a8525ee4ba8a791a5d25d64ba8a5f1a3525d62e28a391a1117162cf8a2d19e5167e2b78a1319b915be4ba856f0b3e17146474975941a33222b7c9510ade289462a49519232283c61f4919923227fc61549199232270c60b49199232262c60149198b6a261c5fa45b58b5a16d45ef45ad82d216b45e544e5893a004c32684e482d30b240b48bb88c2b18b40df8a488b0b173c36b850d0d4913362e68869093e169c2c98950887f127c437864f123110f64ba84cc842710fc1094281887a0a02023c43d008d137e26f8a848a0f137c5a1850712f62d6a164c4df0b0a18545a2425f8592097a53eca7d04bd2a061648a80956329f45404aaf9b5e36fa556cdad1b7d2aae6d78dbc955336b46de4aa79b1a367a552cd8d1b392a8e6ad85fa954334ec6a74a9f9a72353a54ecd3b1a992a6e69c8d4c9533343c6934a979a22349254acce719f92a4e6748cfc952333a467f4a8f8b6e334a276cc4909d92a3662584ec9517308461a4a8997f63032005c00b17d52a1e0058be8950b2d0c2c244df950a137c58c4a85962a2cba209ce11082516ee70784128b67384470a45ab9c1e3852115c22b17a515ae1158bd0801708ac0058bd489d315ac5dd422b950a16ac2dd85b3045613a45c14a858ad62efa541c56b1779104e7098412921f3814487425f9bea097a540cdf304bd299e6f88a6694ff37bc53342c99b960b2253ecdc9059121ae6e3886a9303371443546059b8618122fdcd690bf517d66b385f490a335944c088511ae126064c08d7c94f734ac53ccd1714bf341451cccef145b3364509ca0d198916de64a85b68b63324c2d845af992216ba508cc8d0b3d28362e28a111426322c5068c9a9427284c6544a11942232da276cc5b09d9163662c858c8ae7315c2b94a1998a615ba2e2ca250b8a28646288a3918c1286650c8c6e944b30ec507cc2713ff304c4e1cbff13172fc44c3cbdb0b6b2f1c2d6c169176916165ac850682d325ec0b485b50b5a2dec5ab858482d305a45d3497b9682185658a8b2a89c32aa42704581954e1382209c4130b02283c70f45818b02389a209c6150826283c70e44138b023892164c2c91bbe104c6ea42c9859237a2435c86b1bba104c6e9486b8592379a302c6051bb6104c6e84605859237922fdc5fb10a235d22fdc9811b0117d62fa88511ae517d64c08d7e8b7316e44288d6e8b7326046bd45b78b6e16e45068ca28b73284c65845b7942232fa2d8c5b10b6e283465045b7942632ba2d8ca11197916be2d785b1141a327a2d8ca13195916be5088cba8b3f167c2d78a0d193916be5098caa8b3f284465c44ed89da167c51c8c688b3f286463b458d8c0a163451c8c668b1b286463a45738bf615cc51c8c648ae72864639456f8bea15bc51c8c628adf2864638456b8ad616e41158b7f0b6115ae0b48baa8a0f141c2db85af0b1a2df2283c169175113862b989ff09c215bc283856b144911ee2cf8992867311ec021898c865f0ce44cf832f10d62672486cdd707a23762324c86f0b2619242c344238842108c4cb899e8247127c0b5813d02451bce00087410e2e1bca3ffc6d70ffd0c9e24f83270252048a03bc49d013e021c03b463d92da1ffa2a6c9a30822262a293c99d06f618f21b3c00112190026004854c86cb149c4c841f5932a0d941b381f48a4300142904921934624d443689208cdf127c337470d893e1c32372c6e51345147e31681bf16aa2d4c2b385611492043c4c640f38a2e190c28f405f931e019c02f80f28cdb20a451688308cd7264c3368a210cd503c64c380f084df09bc4c747c98f92267204ec4a10139101620289a287fb0ff44d14407880e268a1b4c369133d19a633489928ccf199c4c9495f8cda264a371c0070dc517762ee899085eb0bd44cd490380021bca253c4a71205223e447899c915722ac4cf48b39166267a456c8ad133d12a6254895e915322a44cf48b19162267a220c4ab0881036606c898c8a6314c44c645338a6626323ecc7d913351f563ea899a89b3022426c4275800209d23ebc7d713351da63b489988ecf1d9c4cc435386a626724bbc49f02450bce179899a85ef0bdc4cd42f985f2266a17ec2fd13350c7e252831e8b7b128c2de4929893a01da069c0d31319037606e898c81ab03544c640d781ae263206dc0db131900de24d803686b70d6c4ce435786ae26721aac35513390d661ac899c86e30dc44cf436f86de267a1b6c36d133d06660cc899080df000c037419b833626420cec19d13210ece1d989a0875b0eb44d043b1876226821d7c3af1341161e24f858683f307e44ca41fb83f626520fbc1f71329))) (q (q (ReplayFast.packedGroup 6 0xddc270859e92f713841bb84e712f5171627084e706ee171468349c389c2139c4e1495189ce13844a84bdb89c2139c48c8c3c8b6b139c27085b48b5b139c27085ac8593139c27082c881c7139c27080e29513002c5444a7989ce0ddc2708a7895631604558425f8b02097a540c581150121ae2c0886a930316044c04aa7921a2a9a552c90d154917d642285f48bf721146ae85fa97ab24346c44bd3921a362a383c4fb09fe1252382c7050e0e266a5e8c98d01f2010406e4bcf827e25da5e5c99d092e252c13d83549793065c032819c978f267c5e1c14103f905ce0b9817509252f064ef8bfd180926f64c781ed090626f25dfc67d0cf212625dec99f09322b2c38888ae9777264411d8163032d2ee606d89c101b128ce4c885dd1466175a5dbc9a107ae05bc4894bb5891e23dc3b744c98992264a2b0cb550ac22d4a5d7cacb10ca26a25d6c8651596224a5d5cdb91b7621246d18da688db26442368ba98d8e17525d3cdb111b236ca5d2c8d111ae1b7a5d1c4e109ce16b453487329067212c4194b9f8e7e20dc4144b7999be33046654b778b0236ac5b68aaf150226045b5c90f14fe25c45d04b598e6e1cec24a438d917e0e344cf4a878d6e264a005c4e7150e2d645e28b4f173e002a5acc56b00152d3e0da8bb0921b26846c1832f1b09139e5bb890d16ee2de45a784e713252d3e0988990921b267423d8b788b0324344d044e1933213845b5898d08fa16021bbc37713362d644cc48459ac2357c4228b4f13312116422898c9743385c2094b9f89d208aa37ec6fd1335143e287848915c52e765348bb291b70f341b4416182c22e32026c04d004a00da46cc8db11b212625cdc30f062226b2336c83f0cd92bd657a899c9733143c24484dc972f2d5407f8b52972b26341bd8379129619740128ab697271be44304b918a16143c24a445380ae2e32224c45308921fea5c7c45508961fea5c6c03f006d2c3e41f882e943b163c2ea455f8a9608cc23f455b931a156c23a8b0f143a14ca2aec55d0abe26ba587cb0f131922364cd8705098a223250fca1f0fb52e26012804b006d0ede1e783b6916b1c7445a48e591ca2e225c5c99111c6166c4124b89878226725c3c27917052e163b184510ec10c6e332831b0cd12c664c986c716312e0e1448274908b21144cc456582a60c3424b45638aca158c4d74b819342058c5bfc3bf07592df64cc86e709321bfc3b442d385a6125a5bdc42108112dd64c8861f0b2a0d9450b85dc96e70ee44d64b718c3e1262599c7f116661fec148849896df36ac5578b2316db36e46dd89331b42369a518cda71b69141e20b844089bf264c3338a310cd1038e26f80e30a0d2dae2c0804309c12da66658cde8c732f5c31c8bd896cf36c446d8db280c7036403180d4836b2f5c0da8bd893ef267c1b589f706dd26166ca8da684ff266c382898504fd2d965eb863117b12d8e07c898e852b0a7414a87d696c31f6c14b888c96bf021404e4a4b8ee6292c3ba4a1b890a1dca398ca1b0e612d765eb862d17b12d6e4cf8da312662aa46d48db916452d66643870719112d5e4aa8427133d2d4632e80da969f357c4218d6086ef321c3828c8886eb0ddc1ba4b4d8ff60a443f84b4b984619e46124b49847e08e44d64b478cba035a2c4c5890b0d2d16247898e822b166445e85a8821f2d545a9810f022a125a5a1c58709292d0618e89d896732ce44c74b3b8b96264259cc25901d124a669a8d4880f301e44944b379a92355a59ac3cd07690a2e145827496671c3c3fd84550ef12cc63738499165f1c3c3bc42418baa09042ed4b2d9462175a595cd99164b36a46dc44e389c6125a591cab11302243c53f85ab12e216ea1bac37513592c866028c18948b1d8c522876495ff26841e78afe963f1d3448b4b1d891e26ca58dc4c30fb92c662ca86648a6f26344cc84750ec62bec1308a1d0a6d2c5e25c84b288d711ac26e4b1589d6288c221424f8ec2093c3b4474f93361b4436684c30e9d2c3e23a855b0a6d1bf636684990dfa1f62586c9a102c62c2e4d083bf0c752c264c7855909a6152a289c3bf0a252c1e4cd8703128a223257ecafd13412c164cc847911c61d82581c4d509652c064c6884108f2263426286c70a612bfe4d0816d12252bf60b683d71225111635f84449293126422b84510b5110664a4841913352bee130824f0a651e3e332829513b11e2e3c7878b135d2b6e4c68559097e14d23e9c99d15962b6a3c6c99b128a1f4a3c4c6b7137119fe33f86790cfa1e3233fc6750cfa19fc33c8789135d1e363c6849895f30f441eb876e95ef125457684dc95eb166446d85a895e71adc222c5c10d6104660ad8444822f046408b89ac95e31a9451d86aa95df11bc26e4aed8b9e173424a4aeb82be124a574c8f10c4a185a573c8a70886098456549a99352267a572c5c90b8e1252571c47109b92ae64cd84bd128a2ae2570c2730532152a56fc99d128a1c0c4474ab993361c0c55c4add89321b9c388877895b7267444a88930dfe166424c4ad9906a20ec4b344cb933602042654ad790ce21a424a4ad58df2240a370c6e113312b4e4cd84c30cd20a743eb4ad182da056c4c886b70b961aba567c41908221542566c06500ce036a0e5c1cb02452b2e45d88bd09312b2619783210666267449a854e81030204263c4c713190cb636d82510d55) (ReplayFast.packedGroup 6 0x212c4d940818dd6026c4c987b313221eb43a2849f0d6e02043d6809713221adc32287b3093e170461c86f10a32145c4ca86db0f76125438d8a0b092e0224001899916ea1bd43fc408192ee310c6148c210102263c001835313320b943d787a501f214ec28d85190a2e036c24a805d0b822dd44ca8c590dea2c0c07849cb90da316a0fcc99503fa272c0fc4b0390b21fea3ddc14d028e054c581835b06d224d43dd48fb97e21bc23d6cc1b12ee1ecc62846eb81361d1437589930f6623ec3d68c3891f726643d287af12ee020460d835318420b9455a8c388dd71d1447d85030a3614444c6898f13261eb44bb80810dd60d4c1ac89c105ca05340628b5091f71ecc3a28829104e20fc4278999131e20f44c689930c8a23ec33c804114e61af449848fb932619144bb88fb14e52ad628d8b6317711eb63228519093e145c24a87b3012e04a44ce8935157a1eec4cc83690e3e2f7204dc09b1322057c1d847a58a0620f4414409b956a026c35b89928137264c62a86ad0db61e9428c849f0a2e12543d983b10136057c04c8bf1141602243d684950f6624d455e87bb06d21c7c62b873d1331315e5ee89988f5b0d4c1ac814d1332042424b8b7500061bd442587ad0e42315a55ac64513251c6e38c871b156a267a62dc73d15a9316638c871b133e160c1b44c578e360da23d2cc55132619143d24c558b960ec261cc6450d6e29ca375c09b012e1baa47dc09b012e264c35b86bd0dd72f240ce80bf18410d46033843512e60f841f783e707ea0fcc1d1839d187223ec4c886eb093e25dc4c98c530a2e14642ce8351133a239c49a8b9313311bae62a899086a31ecc1a8834913320dbc4aa86e912561bac41f88c098ab314c4c986b714e5314e322899298a3049c0838993133a0dbc3228935186530e64c988fb1322266461c8c3b1181312e47b8540932f212c4cb4c438b821d6a5c9c99d092a2af45c947af8d6e19144c68c3f0a0620f425c86a70f5e2b9261dc83f106e0bd261cc7b30d6e191404b849f0e0a26545e7899f14e6146428b8c35892a1ba438c8c2b8e7a240a610c097092e05340a9808106a9306e099899491f70efc4ce88fb13320efc4c98c1b0102267260dc977030e062c17387b3109629b247dc9930cf202044bb46799326191461a42e78a06146c5b180dc8103025c49a86450f6630a44958865133e04fc4ca4067886a25cc1f783e707ea0b9c03383a301020efc4cc899d1842306c33c899318921ecc4258a6c8cf330844c98c35126a30e461d87b312550206033839d074610d44b983e107de0f9c1fa899913222a1c175808111ca30844c98a05133a30ac47d80970b3a0d24332895f06de242c4828c43132619e40fe86db0de1310e00186f500061bc436d81fd14162efc0448c4291f71ecc42587390006127c53680ed0ea2146424a8c290e2a23ec3fd890906361bd247dc99313221c5448187fb0eb223ec37a4c2b940a30ac502899d1326049c04b859d0692125c332836f060e242c482884b132d30ae4bb835502a630aa624c6b90a362d8c6134c1b877e2674040849f1326306c49a8a730a2a146428b8abd187624aa621c7130fe930f62e085da9857031424b47098a22263a033c2eb010225cc1f083ef07ce0fd46108c3d086a25cc4cc82e707c20fbc1f383f50e122a1c4c8815f13261ae44c68041182a019c61380a50f66212c536470998420bac040870902be306c1a98a0514e6146428b8c2a8e1330841758081132228144ce8353025a199448482eb0e12264261ecc4318420bac61e8992988726445438a05133a0d4c1ad8127180130fe4c684790f2930f60af8c3506a624d461c8c3b0f6624aa61dc15f185130e6432899f179e2652614c955185130d609280970252125c4ce814702a624d43d9836b18672194618c95512552d8e281851116c62632384c081140a0d4c4ce812d12be025c4c98003093e29cc37885190a2e2fc424a8bbf0e120d9a615c99305d6020424f899118360d4c49a8abd0f7630a64cf8bcf1329306e4c9812b0252306a613c98d0d6e1af44c8804101ad308632289929837199449a899c982f2644098819a982b1adc35e81989607051c0a9835b10ca0dc209ac13502be25da1aec12f06f60d72098c13108f6267228ac519007102960528515131d1eee4aa87bb1255115666b8cf519ee276c6618a2c849f1da412784550931142e2858b029377268c5ab87b30aa107460e889948117035404580d6837f2f5c5ec81bf038e125a2acc559137503960cb80e50331304e39c883d105530362478442980703ec07e89ac9803054c24b4bff8dae2bca4bec9a3082225f2189c3130ea21ce44cc4bf581c60b245cb8b3c97e714342e4848b15c52fc636d81fc97d72154288882697d320fc42c88308eb714443ad4bdf8d5a28bc3574bdd957a2b525b7c70516b2240a50fc8f10f02292a3eac99b143e1f52591c50312da29ca2c0cb230b022dba591c99d0b0236ac5578bab16452d6e27a86ae954716045ad4a7d8b022c8a486c58114f921164228aa28b73243442285b88c0b16043024851908a2142541c4e7150528461bb8a108adf139c1bb84e10ade33822d7c3770b5d246627384e11232310a2d8c3770b612a3e1bb8a8e8ad7139c2b544e989ce13a20b4c4e109ce05a2115c4e7045525d6270837709ce25d4696459f89ce)) (q (ReplayFast.packedGroup 6 0x31ea4ddc6b9184d04d621089ba824b049409a4b5b8dae2d6a2e1c99512aa2d5c5e3450f8b86143a4dec1e31379114e0508452864b0c945c3411982322682633c7b915752afe32184bd157d1d7e4cf84210ebd139600684e497070a945c149cb80aa319a285c7b50a15246e3df89ca871311c448d43839b6236cc1c183888d7b0e6c35e416181520582522ca451331321e320858f0b8e161a267c643099e12dc55f49ff950627fa559cab3131932164c7808501dd320e21089948aab25542aa4c81932211e441288e311ca2674195863a926f24dc2a84c7f8c8a153a63ec9a3086a0ffa63dc96d025531e623a876698ef248c13a4c758e0626625c1c335170531ce6ab85f498df31bc4ce4c7180b200da637cacb0b32223a636c5930b0d07fe4ca8251027a07fa635c6230c3116862d0858887830d541ad8131078217525bdc1cf16f5274606d89d101a526964c780551349192e41c864a8a0b02b40578492814b0294282898c98d321145524c67814205645c64c659092267a631c5ad0b6a1ccc0da8bc497572eac52a899a938b263c07789c510ed2f566a2885197aa35544284c61810a2652468c8d11b65317e5e88a4c96e3188c5b84bab9a7a0c3469f41038042007c5aa8b53021e040c4c68561131d2e864ce8d8f1b2a36ac5578ab1121e2e844b88a7f1756260262ec7b7109629b259bcd35166e17d262cc93312ae267a62bc9db133127ee67589fb19d929ee53d85b898ab1edc41347a58f4a216e39f885a98a72154628c48f0ee52cbe4258b2e9887263c42a847e944f1a9451386ac883310644c94c31933e0dec09d89f697732ee44c64c299a7a159469f4c21983230b25d4c99108f22ea25fac98d16522fd260dc98116572f4c5954bf19b722602514c53b14521daa5e8c83713312f264188a29104d2dce073820513592d7e32e8b5e82930da40a4836e96a31ec43da8494960725b424a88830a2e1a92503c0fb01fa0dfc32e49c78a22271a4e7c3bd16e5271e3d9884f14d9154e2a9898e935721643d98a6c934f02bc01b4927892624e401b4389871226b248dc5c308d123864c6883d08f214ca45fcdb11b660e444d5481b98462efc61247f98dd230c22cec83d133107060e081c5135904c6098859d13211f2e04f80a109251af61be8399133e125c46580628b073524260cdb907df355c6d485f507172f4c6cc43678d7623844934249827e27da096c4c10931042e4cf83cf06d102fe4cf83cf06dd02661c588bf133d017621a897306ce24743e5836700ba127c21a897307c20fbc1f383f507e602642c183f307ea0f9c1f783e1086a25cc02e83670132247448d810b1322057c4bb812d14e6264c4c883bf0d7a2f240ce80bf092e10e412485688b0726744368865133e172c2c147cb931a140c1738a728f5f0efc4c845cb8a32145c24a45838b06057c4c88c391325160e5e789948873266c13d8678825b26440af85190a2e1ba44cf8bcf1329042e48e8911123610d41f783e707ea264c4b9810b0a2e30e2085c97303061adc24f84950dd210e44cf810b0de204b436d858310361c6c505410b8d4e172c08540eb81d2273c075471b81121fc2223c83f106e0be20c1c519030504b64b986b7093e29cc28c8495088e212c3a8409993322474488891b1212127c3fc85190a2e1c6c24a86e9157a10e4223899d025204b44d389931322084c35b8a071606267c3e5809701321ebc36d89c714152c0e41b87db0b822dd439686cc940f0be441f876a8ff31fe44cc49c781121fd24d3c993025204b44c888ad8d6e199223dc99d08f616a23eec7e50fb91fe64258a6c8a2b212c3f8436787e6017424f83670a2a146428b849507c21c6c3a0871512051c6e28c849f0a2e1254281898d0e0a020433c46fb89761bec24a436790960d9a382c70513311c2e3a08bea8cf3266c17e89c705ed0d9e4b9849f06ce00e453689988a3712944d7436792e6127c1b34183832a06440c144c9907e20a2263c99f116628dc45643678322026a1a8c05101e10b9e35c899284971ae42628530849320dc4cc42138992131a108c8d90006125a0c1c6b715ca1a9a095c645126e24aa085cbcf1329020637b899880bb01744b98999133620dc4604067926e1992031c0030931017621a897308560f841f783e707ea019c1a88081074e1fe44cc8519093e145c24a851500ba025c39e80630e7a1be455d406386a60d64382835f133e1ba43dd405d8a32127c28b84950e7a14544bb86790a32127c28b84950e7a144428d85030a2a2d8c02e849f0a2a146428b84950e7a042c00d80030a062634031849f092a264c094812b048e19144ce8abd0df22f7449a878f13b2223c1c789a680c7264438d80630492060c4c9824b0c8a084c37882110db62efc505881101121c2c3fa891106cd018e28881f9131d0176173806300ba2fa407889948cf319e44c88a071326040432288fa940f125c0a6814702a60dac1ad871917b91fe64b989990f66212c53647bb8e32240a085c511131e140c4c6851b18a61fe45f4810b140e090c3dd8992940f264c5e887ba8ff314444c785030a36018c08881f88f7723ec4c8410b96c6144428d811102160b9c02e84f88f5f0c9c4c886f113251eb649a892a813714ec4258743140d02061a88067086a25cc1f083ef07ce0fd404d83a901011c6e35b89928dd7) (ReplayFast.packedGroup 6 0x13dc427882e930f2fb468745b9983e340454b44e79a022aba270cbed1622318a1bbcc1f16222fb455385b906ee138427389871aa52e866808ba08b0334042c04b779a022dda5d1cbed16222e8a551cd01154529f66808a7c9473307c51c456f97da2c44553856e92332c445f689189533307c54c4983983e260a0b4cb1102d125d660f8b1117da2a9c4ba497b983e2fb45888aa712f5270e58889c292a32c445f6895097b72c445f68bda8b6b2c445f685b48b5b2c442d640e39622038a399cbed0e652a265f68a8880172fb40058bfb181d29e660f8bed16222a9c53c490f9a02243a4b8cd0112e1342e60f8d0a97f32fb45fc4bf797da2fda686cc1f1a19350e4208b069a83215c245876e995312c465449d58e3a22ca338c9d50ce2218a69dc049006d21c64d1840713de0ffa3f3c65310e112ee3f384ba9a73267c2d288bd116134ce32381cf14e534be0948976995319a43358419195134b609886648b8b04cc4bb459f97da307c588859f1472340c2e24b6b9a022a045b548d98132128446c4d2b949e1e22003c0071359284e50985729a4f21546594d2599aa2faa63fc9a3126a31fa606c98f10aa30323eac7030fa9340e4fd8cd69a0334044cf8dff12b63802680cdff084e380260fcd010f6e340a4efcc1f13bd346e25f88710a712d0657686d70d6114e629a8a150a710e3e1c78b40983b08344ca48718cca21c43344bef82522b0a5f6cbed0c8e2fba5e0cc11183a2f02295c4430a561372501c9a314060ff25a3cd45168d34661c58da89a2f1d043a1849495d7059c5754d11944a284222bc501107a1cfc415444b8896115c2634d0f962229a44c881bf0206318a684cc2304123092683c20d17fa30946028c2088b3094c0b1823b014610d411a444d889a1164263495d933e1c4c263845912b93416588898f167e2e5c2d64cff8fea296c3f94bf5996a0eba589c49516a2240a164cb1105922fd2588cb111626029267ecc07183232e2679c48f10ae1dea678c6cb19c51f464cd8841098a1f4263ec411065225f44f7840698571ec46154c1b8f6e25f226dcc73183510f621e84da9407280c2014a4f8c82190c24a42c98592038c2b08b3e920f2684194843516191f564cd88370fb507460e88c7c8a1f1cfc28746fb93361f5437d89068e8f1d1c3a48530916322bc52788b099df273c1da4ce9933a125c13d872e99cf263407c8cce99c314045774cdd8d7229ca66dc64514e533662b98c2d18812d1e4288d9485fb04a41a9408f85ea023c17e4327827e0c9a2b9caa70ae528465538a108b1b2a9c2c64a8d954e2a32276caa709d9167e553859e8b8b2a9c2e240e5931a03945a34cd58e722662557cda1133e16dc6d48581155e365453e8d91109236e2669c40d081e3242668c40f0881333e4c68041156d33262e687fe998f268419983b096572684190806d877e0ec2035c06b00da282a1b9c14106e52a5e6658ce513e62a446868a971a422a6c69a8c691a922aa46398b2b14f929164d1896d0f66222a370c9990dce1b8423b8a44813302641c68496865f0cbc4d04cc58912326a635c48718d51b7636e842111552efe5df8992997f1694314861a997b2f5c31f8bd899772d2c4c949d3891e1b5c4e9479199d61e446764cb9985e2ff45074211871a084265bc743091a1dba65ac8e5133129864cf88a914c222aa659c8370e721d421b0cda106c2368a658c7b705ae26644cd883710961ce43a846bd909e32b2169cdb11b66233435e40e199d633b407082d2995f268459a89e5136d32b65c884950e7e20ba655c5dd142e176a654c353026304c44c94ca7906e2622360c6b50d8226ba652c4870c46185a04dc96d0326064428c809a825b04b44cd46df8c42189436f4bff92da19145ff421181320842651c99f11b60f3406283709943041c1ad480189aa11fa368c96d110630ca096c12d0da11c064cd88010e01236e46d899e993f267c0a0810a938f25b44e349899096262264ec0851389313e35986d30d591e4e675879319d931364cf83db0e4d2f9620c841112492a9e6278247189908ae553822b13d62f32115c22b17c927ae5eb8bd913d62f1235ecdb10d7a36ca64dc4ff15dd326655e8b42992f26742cd87030adb16a4530886084af095c24c45678ace15b424c4285850a09d2393c99f08421c9a64ac73f08d52cd61998b3490431ab441086ae9927059c2294893933a223c52388928c8f191c4c945098a12143424a4c91836606bc4d644bb897612ca647cbb313fe26445f08be3036a32365e2898a99171bdc16a8902991329546a24c7b9322187c2cb85da8e031c043ea4c6f8d9a126438987fa97cf1ecc427882695172a2c6088c1c97a7267449a88609577264c49a878e852714cc1498530954b1aa44b94a1d814a1a9a2bbc98f167a15dc0714949971a264424d8037092a010c50e43c187822672422c845129117ee2fd89488b5f17ec55245738ae616ba2b5c56b17c92a9e1158be692932f4c55345b797a6366a2d8c5b106ee16dc66a46cf8b623342365c5b1199d17d66ac85f4884f109c4ca42478d96264c367824713191b2e4c886cb13250f761ee8aba84c7264c4ce89910b36239c3c785db13b2098c1a18948984f078c6374b5f80422d7a5eec98d01f21f2c06d4bc7836e2f725d7cbaf133d2eb65d6899c95a72b4c4c94b878f4e)))) (q (q (q (ReplayFast.packedGroup 6 0x379e1948b0a9bcb335c4ed8a388f2728bc35640e181c212843c94c438e7226625a2c70719b9258e5a28c428b67258c35d86ac8a3f263c59e851e882716cc2094de3811203aa6f0cc8b1331377e41c8503154d3776323864507f9334666889928eeb1b9c3ba4ddb83a60c9a58ec8571639376638e88571769375e60885729bab1b5c2e68aed0a12200264dc6b909612d862468c9a8fb72d8412787da89d7078c2754dd38dce2b7424286ec9ba335142fa41578146055a6e7c6cf19c513be27784809b9b075403b4775890e1dd2668c4c50d720c6a58dc24519a120164028b1a9b971b9c5988487149537261a184989b6f133424a4daf92ce26bc46e889096872bb45a14d0195ae316c24a403d96aa00f45a949ed996a27b2592cc691649218624a8ad70b26218227bc4f71a01369e04d86d093ab1c7442584cd196e12522ddc99f12aa27522d5c5ab0b75367632286b91645365e2d288aa97f7263c4cf8d39109e22c42758b09159514d629a8bfa8c57090c55b456796aa159c5a946298c5218ac4d7424b931a2104237824a96b7038c1648b3f1652096635c8b5a82af08ec0ab82589aef038c4c54d2399c6348667c8bf69a1b34a45244d0b96aa045c5a9479199ea33dc3c88a2d10363442683c8c909512a166cb8da71b76260412f85b3082625c43028db51b6e24cc6c78a8499733304510478d95da23e206ec0dd01ae2adc109878c9917212c6594c479a6e3522557c60d0db219c452541c397ae070c5ec4a219432276c67a46c583aa1b123ecca210fb11b164ca825b0d8914d660889950a6a341c65c412d83de076c0964a8d9aee2f5a108cdb1042236ca2accbd70ab22f622dec5990b7910a639e81cd19150f7621487b907b913ce39d84f3155d16c654685b089db13b42d84a8f951a2a3a487c4ed151d16ce48785b28b57243c2d54a999a1a2a625fccd0d1a452fde6868d208ad715ac5fc422b84562fe22c6cc470b192f8e5f18bf699c3342c4ce4ad38ca62b4a368c7b30da10f064ee83c0998b36bc4d14295852a266a280c501131911660e7845898fb31f44d14c278b9e331259acb3513412ffe2888bfe978f07bc6134ab58a062ad44c64b5f803e2d7a5b7c1b7039a2dba33bc195178d0cc6198867698c7318c4cd45398a7226325f9c73f19c122c6458899e8b4316fc2d043378e762fca092c33702490a3638f828c9423010407c81b1009e01ba1cacd9d14210e4e1c983950cb9371e4c78857091e33cc4e988a70dcd37166d88db3113223343ce4351931e03e41a84cbf8da632fa240c483088511ae240846a9b272d545a98d93021d2bbe5778db285070a0c13a4bdb97b628426b5cd6b1b61370e4618db292b3282c03981fc923f256448f4dbf985a284a6decc1119f924666948d3089d7263c0f684ea8ae724642b9424b849626326d7c4110c9a21c26d6c783090e1dea1a2c34511552c966398da1133e26746c788491649342e4d1841110e2342c1a94da58e6628326cfc84b196d36765fe8bda9a1704a4326419b833a27040cd4c8f991e2fda67bccf71a15366e36d86ac95470e2c5514d998dce314a683c733000a341c0df410596aa04145a9451f8e66147c5ec49dd933a0d6c4ee835484b3096411a4d7980fe125a3b9c8630ee5147e5d9851f1321279e6bc8a10873736c46d9895707360e644f34d93800a159a60fcc23184a082460f4561964e26345d98991131e2cf42b084e08cef055433b4d8d84b603a26c5cb3f09c1362642c8b389b0f02240794bbd843e07b410a8bbc8a6b30446168cb90a6a206a6c2cc11176626446168cb9169627d42704d8387320d6a512ca11144a36066118c25103608341048a429aff31cc1c58b769afb16dc6d44d799ace28924c3cb27176635e43998005130d14d65b287328a6314d429844559a1627ec22a4d7b99be33d22dcc6cb0b7115de2bb82c908a62c9a28fc73309c2147c5eb4c45988a16325f0cbe117ed35e6593898d1766264439984e116ba27d26bbc61517b133d667a8d0a9aeb0b4418f4d73917222dc4c786d7091e110c4538d718a4a2b2a6b7c98b0e6535b642c87509ad7355c6d9458399f22a6c6868c691a422aa469a85829ad31ccc6034d678e66283a533c60512e3299c4b84d65999a337a6b1ccf51a1634726b0cacb115d357e5eb8bd9037e12842ac45838b0629f26acc38b1bda35626aecd951a622f52620cc410ae5356e3998c07183135666d48db913022daa4a8c95114212c96554838b164a29f26abc3990736125a6aac4750ec52fbe6d888d91b6505960b283748cef074c5f746718cee19c26a9c0010b9532562408c949a9f1adc4c94abf89aa2afa47cc6d711f228fc3544a39945a28e2261c6f70f750a564c984c3052a137a075c0eb131d1e2e3c587789403264c4a28a009633308c60e8c24923f1b6448f4ad393261b1c58c8ad309313536675878b19d934b61ad8357083234b26a1c94f135d34ee20c8a2288e7264431184730bad343e32381cf0d4d303e5e28c0e9a0321544174535847a14d2607c9c3181d318e2628d42983f307424b4c0f8e662e742704a238e0204b22acc62d0c621262275c559137a120c51184ea97f7308c6164bed89421262588c0251a752bbe46188c9135d1406280846f0a612abe2458aee954f1e6c425882e94ff29fc4b8440b9346102c20d8404952f) (ReplayFast.packedGroup 6 0x19dc3c286ef06a62d8c4dd40e58b962bb40b286d11d0612b40a182470d6e05240724165931a19e44ce89dd0dde0d4c5b18ccf026205ec121866f00de05944cf4ad58f6609d24ddcccf02f601ba397c9990f661cbc645899a8e5f25cc21a87b31b3a263404983f307c2282439782751916059c39c8beb131e26340508b11032a06dc33c86ef157a1c5456a472f92e61ce421a87b317d6263c6ce898d0c8a024c1f983e114122ce4425809b0a761dac0768313014a172c41d883505ea023c24f821300f6124c5758c93171a2c442488a1f1366267c1428935157a12b449586b30fdd09d61f983e11672212c18982f5011e09d2315c98d014200fc4d68c030c551bbe4ce89dd077e054c1a98107092e023c41f876a850b26741df872e84eb01ec105c05d0925024e04989931cf20fcc1f084351b3a39dc4b98a09086a0f841f98e791326024c105899f1376212c3d982750e3e0a145c1899b1b3a26344cc83130e722304536808f122e20ec41a87810f061bbc3598c490fde125c61987fa8ddf10d4000897314120f841f98e791326024c105899f1376212c4cd8d9d131a266439c80ed15da1ecc18982f5042629b42e58b8304ea1c7c48b8645095a2f7c4b786d90ddd39de33c898c9867128c37a46ef82621bba4ddc20b133e25cc504842f08560f9c1f083f31cf2264c049864500021d1408e83a513320dc41b480c5028630cc0a987b31096026c29d876b145238a407680a50b9620fc4c6898f05ea023c5038213092e26ec256896f026219944848b42986719e473f898c841725cc1f0899301261ecc425809b041629b44cc488f87ae01b2368c935186519862bc892a85df191424a86e90ff2198473a420b8c8a00042e5851710ea39da049c9931cf2266c1f983e107ce28244b98093132639e44cd8279133a24d44cc81130e0a191400083e7141225cc10982ef0e7239fc4c6807f1b4e212c04d853b01da12544478abd0b2612b41b58c490131024e4cc87391cfa0b94049820b0a2e14ea105c9990e721b4429d420396be080c10589ac9d07191424a8abd0b262d0a619c7b318653a0647283b08127024c29d8a29014a2ee2368c2e504f2267449a81130e0a191400085190b96223c55e8593156a0264368836a9cff20f446047ff95da1ffa73ec447118139ee02089308ae31b4c36c8570911f267428c85cb0a2e2af42c9888e86d70dac0a18b42950b36a45424e799672266273bc4cd1cea04c44b74e758b4e2d0a1c7c78f071e126272bce57134539ce4b9896d10e139c660e8b5e878b0c441e246e193321ce43704e6f931a01fc187810d01a50bde04a808d05ed39b61238647042e1a9a735c49517222b8a734c2c915062f345f08dbc9ccf36e45b5c98116d539964c885c116e92c1e23c88e30bbd12ce32184b280ef075403b8993042601ec5834485931e2b2c6b88485088536362ae853298f31e0c63c4bdb98222f6a577caef1b61066e4c780871b19031e0cd89908187030c06381969cc709ec5604e61931e2cfc5cb89c29cbf268419083cf076537966608de496d72a045b58a7f12e616aa55cc4d109651ea64cd87a91571291638b8ad4837f06fc53489908a0f268c4aa8a44837b06f42eb43c5878a141a4d4c905121226a272ec83d0a061edc4c44e5b8ad220c472cc7410b9528ce23b8a32992f325c4ce4e578842100272ac94b050e0dc2729c2c5093137764ca842f083e3772650cca106a5230e46184a696731e6c64540e9967203a26fcc6bf1bf1394605080369c9f238c4cc4e4d82822652725c065035539264c18a9a9c8f056c722cac10355390e64984929c831e6c7144e3f897a280271ec6b70b36176a71dc79b109e383a6f1c41f062e0e12511c83914452f463a28bd10ea114be704852f05911fd66f187f49c73188c2ec4257970a095a71bccb50769325e4a28c969c6b13d45944c97933a238c64b452f8a5e2ca2719c443114e35c26cdc6bf1b3538c64cf8141017d366e38386a6926f216444042819346191449b427f850209fa595c15b1655053e0a781211b3513c64cc873f09e1366e4cf814106d903a66cd80e891e71afc27a88f29c5f06ac716c1311c57189c65548058f3620123c9c16d0f262b42036c15b00d938a6427851114d9389e39e8a4e9463267c6d18933146138964c684c5187d388e42d824e9c4326643cd8c8a8fb31d3c36687d89bff05bc6ff4e1f996a0ec270ec99504b6385218fc0fd063d23466e08980827304e405f433991a236c2022c3390089386e28c85171a010a06140828e960b266442d8b049c3313543f84d71916e22e46b84e17928a218270ac9950842384e0a08a0a86e710841b94bc3932a10845e14e118d6e293c3534e0f906e383642d882e9c1730146108c409c1327fc5348be09c0f1ba43dd4e058e3e1fc264ec98f01ee3272473c8e70769380e4cf813906f627da2c4c5a30b1138061eb8bb71bfe244a6e1cdc31b6137fe0b584929457191435b8a2a94cb1544532854e9bfb263c07b8c8494571a9c51586ac943b089c50e4dfb8d7237e628186a69bef30b42c6456f8ade33d26fac0411be703e40374d238d96348a125c98d09fe092a6f8c6b916510f461e889a0977726345948d0494af04c45dd47d194ae1f426f7ccf9153137a64ed8cc290fb038c1648b3f10fa2ca263ac4350f4e268a3b0cc750ec1)) (q (ReplayFast.packedGroup 6 0xdde21a8009132217044cc8091131a01f43d983f307c20f9c1fa8a0912e6264c32f86610c8a060c35b8bff1872022450e88fb132a145c0a18dcd1686000439e858b012226341f984350012264403e83f507c2264c4ca8dcd12e60f9c330805d0c8a060c47d81431872145c5a180010926266439e85c10d6e28745ff87b3141225544cf813b06ee0f7448d43779796007407c802506ee12f22c5c0b1170e24ac4ce858b131a0fcc6e6805d0f660f84504897302762f2c0a6801d0741162e4cf8e070e461c1413e88590cf203140a984bc87432fa425e437797d2036a193c02500920e8c1d08e5085df084c5438664816319143d6409192e61ecc048883d133101f63d9897300fa2634048883d13310246281856880fb10d4004899113261adc3228b231332162c193809100ba1f2c4b9843507c20fcc00489910f660ddc32480b113261adc32285c10de22dd439689950db601f441f8973118101f60a6821300fa19940b2895f092624144ce82af000a10e424c86f504e61b220a3c2ef0cf2051c183815306e225544cb46c990961fda157c4970cba012427c887710b202243fb872b118905366e682f905ea124c0a68497004a2f72077c2af00dd02464b9843507c20fcc00489910f660ddc2c5864913261adc322872f183a02540398091011a257c17c89990d9226342e086f1143a1b6c37980ee8e5f00244c8843513260f9c1fa89730cc11bce42c83128d93140c01384b90f4919de12d8c9c8cc3318432fc6450de21b6c0fd42ef8e0a09ec1778bd28c932ffc4c9458b801226444c98bff131d02c61f380b1086a00244c8899307ea25cc080864511f512f632e805d092e124c02480f1132911ee28180271bf2194452844378426019e033899286ef2ce44cc4327864e0ddc322899286ef10d400489910b8200044b98bdf0d4e146428b8b430bce17742ed8a1713310c9e0048991150d0bbe727899c854309e41a940098012264a105c503107a15a2072c4910edd034628c8517012502e62cd8bd281271ba424a80390de501de03f8bb88013266404984351b3a01dc04d884b0f660394382864507c20f9c50489731c52322c460873914da20ec41a898f133620fc07680a5001207342e68bdf048e1acc177899f017224d41d48abd1d06164c4a9894d0fde050c43188dd122e225c5e9871f13ad00260528739131a212c38286450b962e0c38a8c2b18ce267c48b8909122226741df827b086e19745dc821300fe33a46248008817326341f08a09133a0efc13d84370cba2acc3ee40098cd219c447e8008812710d46ce898d00ee026c42587b301ca1c14322809307c230dc6a88a0912e61b6c36b86d9131e02e43e589991916230439c8a6d107620d44cd8d15107e03b43408cc106ee1ce436b898f0db21b4c51e898d0f6619140688649133a0efc13d820b121221d4150899f086e19745dc82130cc9082e51e86450f661b4c36c873901a219246c8899d039a276c4c686d7131e2e5c6088b3f16520b24541822b0016212c66b8b430e52162c5d98c8f09c2302c5e08cfd15163114620890f0d96332c54a89f319be260c5fb8cf51a3a34dc5508c69064e24bc2bc865f10c6287c4788c2517fa245c59784870c1a37043b6871d1abe29d45e289331b4629e46a4897b155235146398a7b04150c9e39c89db131a2e5c59487b319ae1fe4495899f1b4625343f7893310c6287c4788aa917fa2cbc243860d1b82357c53a881b178a34a419343778b962e0c38a8c2b18ce267c48b8909133a19c41df827b086e19745dc82130cd10c9e6a4897506ee29e46398d4704170e2c4288a8481a3180c1518a1f0fde198205cc99510961ecc1f983e107ce0fd44b9849f00ba396c04281fb012a0234223899880ef039438284350c8a024c1f983e107ce0fd44b980d10cee263c25e899b00ee02e4049807b00fe082a05cc0b9064e1914368899f027e2652193c0dd1b9a265205cc99d077e266456a8aeb01ba127c02e8097132a0c9c042899f08f61b6c51e8c9d03f6287404a82470d6e0be405c819688f71ecc32286c91706145c4258a6c80ef12f44cd8973141210d40728677131e1ecc06887050c8a024c1f983e107ce0fd43978aeb01ba0174697897700fe267449a86d1133e27dc1e68077014a29cc35d86b3133229b45d2847b1d022934223809503f101de1f38a0912e610d4322809307ea0fcc06887b30cee263c25e899b0e5e2bac06e8d2f133a1b4446d871f133e0f3402e807f01ee127c6ce8bb9133220fc48d85cb00ee29341d84b838f6630d256acdcd13291f7632e809300ba125c3e58cce8e5f01ec6e689948ddf0c3c1ba44bd93321ecc64540f394da03cc25e87dc8cef271c4cc420b80ba03765388e4281a310d46ce898c819f033c068819880ef10d4322897314e6091c5268c931052024c1f989990e7a01dc4cc89e50c8a024c1fa8a0912e62bb424e849300ba03dc06e86d10316267c5e7899480ef1a944ca86db00ee327410540838ba20ec203cc08300f112b64ce83bf05fb0bf44ce43a9926a2af449540e581ca266c3d38c8b1331059632286b7140903964cc872f07520e941d08745086a36744c6809307e60f841f3842b085e28244b98ad5005600cc153802f0f66322c5f5898f093636744c68645109614ec076831305ea084c072853b1096263433c8715122e) (ReplayFast.packedGroup 6 0x3002227c9910b1e2ea2223c6e709221dda21bc0430ba905f60be817b01a90fd64ce832106ea1f221f9ca150ec906f60d881bc87430e844cf43e78d5228fc35240ff88fe03fc2ab43e1932619144c9859b0d6e2aea1eecc77092501ee03d8dcc874f212c4aa871d0f662d321d2c3b512e50e861438c4c873b34dc5508c6915522ac42098a7f13020c9e6dc8da9071631cc17bc9191a950bbe71f8992854732d41d64275883224d4438424997c229a464742078e723662100cbc513222ec45348d6e835329c44db41a7878e0f2c6014165901a20544d7414d933e10841244111832a06440c986bc817b1be43dd402591ee33ca004c009132210d44b98025131e144461c89928123295468a4081933e395424b4025886a00244c88973004a30e44c9407d933e23dc530405d8c9e19ba012c07d004a017447b85190a2e1ba400489910b821ecc040864f0b12169c635884b0e3a255436687fa8103172c04080d080fb25cc4cc807d0e7220fc3b5407d87c200244c885190a2e0174374899b040202441f982f50e0a03442c7899280bb081c4cd899f086a140c4c685170a2202943d9800913220f841f3842b085e28244b9884b062609d402e89930c8a1adc05f89950db61b6403e8213040201ec0b289091222267433286690262163c4cc85cb1a2e12ac33880010e2a245c24983cd186202f402b82c103520dc203ec0091322265413a805d1336267c281898d0a2e14641f983e107ce0fd450482f500fa053409d81f902120dbc1ce81a7157a166c088407d8012264400082790b96267403e843e84eb266c21a8503131a00244c883f307c20f9c1fa897300fe0be404a80750cbe264a103cb391331069e4ce899506f604ec1ac810103f102fe32286f0812f39a46204025804a266c59c8998804b26643d98973004a212c536407d85460a7c0484025804a0fcc281898d00f637344ca40258f6625cc01281a7093e145c2e5851912e61ecc17b8017001e0f9c5048207026201f404b8873157a02fc4ce834f04e9081e1fa8a09024626520d3c84b14d90096004899107c20f9c21a8a0912e6069c1098a87040230fc484891d00fe137c1778a05132604c42c781830956081c4ce85c114e61bc450e85170b96183c374885b00022abc4cf8e03092629c45e5802518e10bde4c68503107a15a20d3c32712e610d400489910f66170423d898d07e60f841f383f5085610bc504873917d6069c1d089111096026c29d80ed014a1ba455e899f133a0bdc2498055132a096c64f875f17861c7c08481a8874325cc21a800913221ecc2e0847b034e0c9c1f983e107ce0fd4504899504b61ce44c6884b118214ec189844705ea1c141d0884b0e7223dc38e895501a236b44cb864f0b421bd21d0c99f193e1d7c5e18e1502260424039814c8353281c15741a78f660f9c1fa83cf034e06a44cf8a0b01120dde425885e864f1ecc4258cb28273267c24b894b02710bde4cd827906260bd2157c71b10ed08064cc809102621ecc004899107c210d4504897304262a1c61f807b00fe264c0b2805d0c8a163c0c18739040221646b68a6d01da172c0008493133a19144c885c10de21c545b7890306a60d543ac8757064e355c4a585d70bce202a100c973086a00244c887b31332084c61f89930c8a0804048858f00fe01740b2807b150e04c41f08a09187202f42e5827d8e72212c4608715163e240a104c84b0fd902f6538899d0c8a060c1098c3f0b8230e450e89950a2e172c1a880010926015c07880bd006e0e8c1ac835312961c145c1899e828f351c42840c59a2e2faa048c009132210d44b98091131e14443d9870b17d61d0c44186d715e1024603e87b3001226441f983e107ce0fd421a8a0912e602444c689990222084c543807f00f601744c981650c8a26741778183040210dc4af89050b821cb43788c3916ea28744ca86db0a2e192424980c5133a0f441d383a5073a2c441ac8d57129616ea062c147055e08240fc814302760314643899f04fa2e0a150c04301b5081e4ce83a3054237fa100c51114da15245784111812226343d9800913220fcc1f0843512e60ddc4ca81110b82083407b80951326191435b8bff0de2287433586db190a1bcc17c41118222264c4cc899111c6170432286b70de230e449a81830e5a176c28b85e719321be448d8897089e0e3a088c2f7133a02444c683f312e610d41f08009132201f44ca8dcd06ee1704215842f141201744c986450d6e1bc461c8183143a1b6436985170c92124c088899d132a264465a83270bb62f2c3128209040e08044ec89cf094a15e2088c35912962e54088858a85ef0ddc4cc8091131a1ecc004899107e60f8421a8973133e0e8404a844707ba07340db81950e7a2e0c261870505ed0f761ee85190e7e20a21d0c3a11b9a26521d0c973086a0f841f9800913221ecc03e8999133a267c1d0800104f20f7428c8b9f0e7e12f21d0c3771412017424983a1093604241ee8355039a06dc3828b82874301744cf8435001226444cc809100fa25cc249849b07ba255402e8493131a1f2c3d983e1141225cc39e83a1133e267400e827b06aa355c38c84c68743125c32e802501b619b41d04649933a26442e0800104f22d0c1a985e7196a176a2c5c99d131a124c012832717ba1bbc1ac44bd89920bd21eec5c111061c342e58e111325))) (q (q (ReplayFast.packedGroup 6 0x109c4aa8a0289ff264423c8b8a89f7206c4ca80031a12125a25ec19110b609fa241c71310121fea220c4830c46198a012c8570e3a2d343f886e709aa2d640124431919a365a20ac9a114e22bf205ac1cf1329015e24880570dd502ce05a80b305e90f7e4d18427080a073c4ca4393934229c448943639346107c4d18431039e10121abc63917da06fa1a6c7b30aa90a061c98c02847f073c4ca41d7847e11020d3c4950e2a2c4a0beca750006138a0a2ccb507a20eca02ec519132a075c4d1805d05021a6c34480a50d46144428b85030f66212c4c7898d062605141288992828b26344cf8163133a0efc190852700ee008413d8379029e12f43e48417082a2ee40be81a707660db4219814507be300a128c2511345076655e8c7e83af140c4ca898d08b214444c740d588b2263a045ccb50c75017602e89a309f614444c784591329019e5a880bc80bb1a6c02e84350a2e1464379405d89f61a8c4cc805d1086230202ec66f133a13fc2868329077e058c02e81d71a5e04a40a187c906c6312a02ec0a509f608ec28685030cde26644ce84ff077e0a0434d86890d3e1a8c0b1805d0e0a09e44c98067093600fc1ab85171705019e326849303b2139411a887903e6265202ec99d065210441df895506a627744c9813100ba022c01f864d069a04ac3e180668117267419480a501aa022c25e8d57098e1c642e546f38dd2141a337c69b0d461b444c9450d8d36141c27fc87310ea172a27dc50313190d5e2d3866f0e52295a140c503014a263411d8b63199d094655e89350a9d088e3738916829f149c286407980f2265208ec4191216101a05cc8e30171044e523876680f326fc34d86a302c601e411181cf0a32145c4c989a30226267c1df8e5e8227267455e89350a9d042e1df8e5e80f326fc4cf82510d360294351816313ca268c2888503131e263403084fb133a0efc19084ff0d461a6c4df83570a06263427d899d1326267c190816304a214444c78061022627940a083cf014a31d4140814f084e04e408587a101ee01e4042811d134a275a27fc99b0a4e1ecc4c6898f133e0f3c0a7849700ee1bcc6fe44fb93ca1a6c35189930a2e268c28c8abd126a153a1abc9e513461a6c05286a3128e264c4c684ff09f60d5c4df899f02c60efc72f4357933a24d455e854e822726fc4cf89e9133a0c844f289a30f7a09441e7869b0d46058c2888503131e2634030814f0a22263c4df899f13d2267419083bf02820f3c0b181130a062634288898f13ca268c3de8251014a007c6fe885906ae2ce44cc435793360c4c03b41139582252c24b858b06da04bc1ab87c9022501860d8804f01f20104030806e93d327944d187bd0d46145c28c8abd18fe264a4f2c0a5086a251c281898c937f02944df8435132a073c4a38503131927864258778915323141d983d11151275e249832b1a5d26fe34d851713461464374850692df267413c896e92ff1e0c50d4761933220dc3b0497b934610441918e5692eb267c210832318611e466c78d3715420bdc59243279a3a34dc5508c6915520c9c53e40b9817226722aac9550aaa2904445478799ea1e443c38cea92b72144492cd0d1a8d0a3624689b284ff17245714113822609fc146491f87e612fc373491d933a0c8c28640bb965202ec5934905904e2f2441880a5107e01da286c99d092e252c28648538a0625ac4298c129207264457285d491f726841538bb6918b26841e78333076519ae4cd898d0a0620e435c84c50cd629ba392c48f11ee1c922c5c25b00b606aa142c99d077e149a03bc98d0cba01dc24b414f8042267c0a0814f0292108409a858b08320a1201cc96d17d6332401c43f393320fcc3b4488f932204bc0d680c69107074c0ea8a70876f056c1db420185920802430cba309c22642213c42712b6267a42fc21503de2e5c2b3898e901712542448af686ef02241bb456b8ad62f5c11584e917662ec44f48bd8808b01144c845498c1e15223fbcdaf1339162e2c589a28fdb216c73547e7832639d23ecc7d9133516d6430899c8ae715cc0fcc5b51cd104264cf8995027607e408489f6812f16d404b477583c61dd23eece0113411f566ea898e8cef19dc4c747c1911e26823d6c867148902f643380bc8f4b31e44cc47a1879e2caa036c06d13411dce2e78b608edb0c4458d4115822a26723abc8f5123d04b610a812c8e5f1f544cd433d867a074c5e74723934625fc1fe454f9346249452e854e80f70b6403d405d8b9a017203cc09f00f10f1612283c48e3725cc50e470d854e324a385c7a1157d10a60ca842889c7138c69e47099c12323a2aac55513451bbe00e8019037d1866011801f037d06960a181a50c311b263e08b16823f047408f83688d7b26746c88aa2899f133c24a432d84b61c24196466d91ee29644cf420f90c6083c37644b5896a2ae2335c5310fcd19864d0891313ca0ed232fccb9133117d62fa8d451a8e295468a8a488c9310844ca463f9bfe26c22d0c4a314e9164635f875a8403303c100458b96ae04d4531888a8af329944d1456992aa1fea2abc73913310dc65728e1086db267c1b889e106d91526369860d0ee5023631f85d680e3023403881f68a1b09ec4ee44e39a7e2eac27144c3931e122428689be897b2674109807f129634b223dc591087e179c2ed434d869e04bc1a68679011e) (ReplayFast.packedGroup 6 0x12e442d84570d4214ac119849908962e14433808b028a2752088c111133116d635c8999107a17042cd8479187e2c1c14984b916e21bfc582453d93362ce44cc4111814a263c36b84eb089a265425d806b01be26741138225044214f44cf8b1d0c76022c4278b0909321bec4ce898f0dae13ac29e899f109e2c2424c8713107a1c8c2da8427022225742ae8ad68df7266c3cd86fa8b6b263c36b84eb133a213c3db87b50f622c241ff89930932106437f89ed0b6914f64d182830842266c202853d108234ea37dc71313361c04366841907be1fea226c9990df61a644c6444b933e1c4c226844b0a411bee05189c7131d14e602981b10355059635c8538800f34f469f8303000e059234dc83d1311192e38489908b77304c4cc4237846e1de2173c63b134210541eb89770b1604c4173817f1902266225dc99509762634051898f0b76271c4cc45bb80d6089c11085bb0e3a267c141899b167226622ddc221044e01ac2dd84270e46266c59c89988b7701ac06f8227044226744cc8b3913360a0c2ce44bb81be26740358227097610642dd864b0d3226622ddc99f0e3a22f42d288f70b3a24541ef44bb8976192c34c8998897701ac06f8227044a16ec25d4699909625e2325c221044e01ac141899b1886377a2ddc99d133e22f40f781e312aa21945d785bb057605145d644bb8976267c38e80df133a22f403582270442268c47b85a51a721b7443487231a2e377c4cd44bb933e1c7406f899d036e369c42584bb0b3b267c2d2807c89771ed40c8819f00d6037c4ce8227044202942138723133620e432586fb0d3a12ea2aec7b51c310a0e4d184210e4509de13b828280d701ac4c9452b97e6019e24a885b00cd141669e83031a7d122e3f484c680d701ac4d04485912a28d444844579056296c414406b80d619144d186430c821a64347869d014a0d0419f85051272263c4c6884f08ae345c4138b51091614aa22dc59b0bbd115e68b882a815320f434d406b80d6263405480a71342031649187bc80d7029435c89a10f7a0d0419f8505131e0f9403586a1018a1ec45a040c58d42263c714899880d726843de8341067e14144c783e512720ccc2ce832f01be26741138225014a0314035883d1331031663680c508ae263c4278693161225ac4b2899f0d72267440e8b511046116c4cf83d1090a22c222dc3af196a266429b846f1596284c2998763116224fc22d855c88af263c4cf899d08ae266441e811088af125438c8c5b133103164ce8c6d07ca213c0628b5108ae26623dec32f1346141c4b687b30f7901ae4d08341067e14144c783e50666267c03589a10666267c06f84cd133901ae51b89a102860d0419f89390d720294282898f15b60ccc4cf80df133a01ac38e899e80d701ac50a8aca80d70d0419f8505131e213c199832f043a22cc213806b1246126c5a884950e821d4250ac6d709d5282e5fe8dd680e7282c0fe80731581284e65a87d31331281e58a898e940b135458b459d9342167419989a312da1ecc564459d934200cc197899f0b3a02b449185068b3b037c052899909e7263c427899f0e8a267441e8a9710561a8426684f316a1037e06f859d13460ca44d0482d82ca34fa2cec0a5140a029c056898d131e25b43d9884f0b3a20b2502c0df140a1ecc4b68e29133128164c780af06562682480cd091b2519266848a431035037e06f89988a7312fc29c45c587a20eca1b2c99115ca095e471859b1751037e2e2825700661d1411382250442029406f822704420294051898d0c92268206fc98f138e213c4d189a101be1a84345887b133625f43268b1d120e18ec4be87b70e46264c472849f084e263c1b2802491c31d543a985d490f720dc3cd875081bf315406f897d133517161138221014a26842e2898f01462634324c83d1672212c4c4899b12f2306a2e2c9c7133e095c3a282270442155428e89948aab213c4d187b70ea220dc4cd872308422652285c1bb1359113e4c885c7089d0a8e374855484af089c1128999075617144cd8221014a095c4c680a3054625b4350869313461c8c324899f131e213c1e889a10e721c746e3848f15f10a8e12b898d0146263c1138b811322264c4cc89a10b8a266c11080a510f6294c5ff897d109e315212bc993044a089c4cc8b81054626842e2899b0442029441e82570146263c480883d12da1a74350897d089e1edc54b885b07cb12e42854257933220f44c884790d6e238461f82930972095c39e83e5170a14dc3508e5284af266441e899108f21adc4818ae50b2a163c2eb885b04ad21ee39c887a8b8b089c2e289991702264471289928e1311e42ea457390c22ff450782c90e1236f44c98a130ae62c6440d8005037d1716051898f13321e6c6934127824e1712501c3d10cc127de47185a8870f264435b8b8a85df264c35b82ee8703281c1c08387180527ce4c786d70a22258a4f4c49516b21dca4f2cbd917ae308c6128b190cfa18524dfc6611676244a4d2c99d0822355c4d287c9025e125a4d2c99d04f6360a485ca470ec5110e38f879684c3229c2218261093120262cd89028fe30024462413b82760dba3e1c507133d1ef6564899e8f0f337c67a878719d91d9e58c84fa8e5336a45558e668ba728ec2e946a3907e396a34dc85b10551a26293814f004201da337c0a5104d18e63a082088a1b)) (q (ReplayFast.packedGroup 6 0xb24594811b01c62cfc59e8b2710b2099c4d043e9958e265216acbcd17c1099e4c8849b001a264c35c84f50156191c199832901ba267c4ce89991826214c4b2883d04ce1d42163c9951822077c163426793262ed426688f70e2e12546288267081d034e055835707d202ac08d899306ae0cbc06989a106660ca44cf899d099a266c249849b0e0a0b544cc87a90f7612521f4c9a102360ccc1948999133e264c4ce84cd131a124c24d88590a0620f45a8882e841f2cf44c788bd11762b2c2b389bd16522182069c3f307f2034c4c880ab0236264c647835709260b9c1f689a1196a2bac1f48a71041d0fa608d8993099a034c05583570926126c42c899916a21c741f4875087f3267419489a087e7267c19989a087d31d4c48b423f988a08fc61b420f934213344c8803f09360ebc1078e51131e21645d98dd916a20f5c3a88bc5133220f44c58b290a3d0b2e0f08c11058f308c610420f87a2216424882c70e3a1dba069c9910156046c4c98c8f06ae124c17388590e0a0fa41fb83f907da0cbc32389a1066615344cf899d15d60ffc22688bb117a264c42c8bb3145e25ac4b280d312ca25ac51788bd116e22e44c984cd09360a9c4cc88f71ae62e5c107848f167e218459486b907e6247c207420f92ca25ac4c986ed0ee2083c33886e70e2e1acc24a84b70961034e16587cb131e2cf436b856710c2034c5708b2904de326a226c75713220fa41f683f707f215344ce8333133e21645d98451172e266423785030a221132237c82b15b21acc699899488a322ec45e898f167a14442b38861132a37c4699444d9652362a207c67109610b2e4c88b8d0922216416588f70e3a1dba1ffc48513390d5e0ea899485cf36f46208995039e30da14ec3d1137d07a628b85191cb2069a011c021004600744ce8411123907960f481e503550a6e13982990aa50a5e1918b7a852725543cf892a84c3093412a89ac847b15b44ce42318dae26e2113c5cb0a75089641c8aa68443233c46a89ae843b335c4ed8d7a8433268c0e7828283ff2f5c5ec862f0c6626ba0a2c19113261ae452784b90b32199208bccbd06ad0446719898e82031c8c4cd40d3931e2b2c6b88480815f022426140ad8e460ff44cd87ab1965024e35f8993149e166c25c866480d703b4049405380d626540888053014626340a2884b04420894113806b132a044402980af015a028c4c68101134212ec06f899d01a6045c1e7899f0442089c035811100a602bc11280df133a028c4c68995015a04041e881ff0f6a1ec44ea899283ff014c05280a3131a1a6c4cc414593421c7c38e899f193e10844d186991331045e48983b313321d1465a883d0dce2df43bb82310ec5034e1108225044e01ac4ca811100a602bc05680a3131a04044d084bb01be267405280d307a20f3c4cf83a7131a076c0a28b4d0f6a1ec44ea899281a7263448989990e8a21ec34c80d313361c8c14d8271022d051621383df0e460ff420c899b0f6e288a08bc4270fe504064d082e707ae04f41c940d3931a05944c940a792da2f9a029c221044e01ac4ca8111131e051442789a10976037c4ce80a513321ce44e3887b13361c8c213829300a627e457e4053814a089411380df00d604441108995131e05144cc8913053a2684112806b044e0ecc65a80a5043a037c4ce84bb022208641108995131e05144cc8739138e213c43d899b0e46109c149899f014e0e4c24f813d158604c436b8053092212240d58b510be217fc0bf8e290d16176a029c98f109e229c23f84d5132a2b0c098813d093e32d44d18723083e106c2138999131e213c4ce847f140e02240ff810100a626741308ae708a22e3c2d487b7052d014e11e8131196a26644ce80050dfe148c3b2876907e62b5c0218471107e26441e183bb02fe045c0d580d300a635e211ec499047a1d9437c880a853b26342798992852f10641ff4293933e263c427871d081e134c14987f30d1e1a1414e8296881f267c38e884f1ba61b9c3088796852f0a5c2584293931e134c2a5829b0fe505164278aff0e8a26644e3887b0506266a088c111131a028c4c7844d1342265425d806b01be089c1128221014a26640a286e50e7215520a2c999178a263c6e089a11b1e26744cf8da1163a18ec4c98999131e13342dc84cd109226642b58b2905922a0c5e6824918162f044c786d7167a35444c68ded134630444ca8723084e106c20f8145134626543918d29083e106c2b5800b05922a0c5e6824918162a2c5e08cc1151e26646f68c110f6e1ed43d8879b16a20ffc5768d1517fa143c64a840f180a26445d98a7518320eec4c585351a1611ba0a2ce290a561a8429e814505261c6426745b993361ea471d455f931e213c36b8dd912c6123c3a1874109aa1f5439284948a7b1cfc5cc452b931e1b5c295898f109e229c26982290aa62d4414d87208a57263469488490ad6002c59482c915062f341248c0b151633045478999167a354471486a1052606442878c951c7626445d98a751a2a0f0c1dd898b1a16147c67e846f8b1a15cc2dc4293931e213c0a287130e32126424a84d50abd0516427855d1a0104462268995097601ac06f899d044e089411080a50222028c0a2828313362ce44cc4145933e14f43918427133220f44c984cd028a11bc5a88988828b267c26686b9133220f414987350a66) (ReplayFast.packedGroup 6 0x19f402c87451106266410380b7177501664c98b191a1232ec4d083cf039e26443238119076225cc217842b077626645b980b5079e096c5d98991131a2ca468280611396081c24b8ac700b60a2418a8058816f266437389a10a0620f466e8973076632d41df8763133a11d45be40b58a06337202cc2d1059d00be0068bb31322191c4ca81cf0842264c5fe8c37188200bc4ca842105922ca44ca81cf01c62cfc27a8c3718822ff44c981d303aa0f44006864700962d6c2fe8cdd00ea30144b98c23184a32ec16383930cfa266447b86e708860da2017cc8f05ce01d460280591846279458c82c703ba1ccc4c58bc50c1e268405a83d111ee052408f802f1c8d02d608c8973144e1a944c68b290a223412017c02f158d012e5d984e9191e012c5ad40b38a06212c60940ab922625cc2dd40598c0217945e28bd91add01263738d5516f900de3658a9519c6260c2c1400d801a267c19989a0801b016402483e307ee0fb41978bb31322191c0068037167a038c64782e70ac21b5c288803f132602d442789a106660ca40b3899d018202ac59e80e317660f444cc8b1d07ae2f144c5851f0e662ca45ec8bfb0bc20962055c3af196a266402b8b1d0156030c4c58bc518e202cc5a984e1165202ec05b82f48187147c3998b2916121562060c745081d02ae4ce89450dae2cf45d98991196a266438183ff178e083c2b3829b04de13846f8866880af267437f88bb07fd00de4cc8059006e02844d08329133a263400680a50936191c41e8993099a213c5a883e51c1900de006884f001a144402c80ab1322266419789a102ce2c441f68057171a263441e803708fa030c36b83290ffa03041e888ef11ea0ebc65a80c90ab6264a064c98d133a264c3e986b9127e250c6c640c3931a14fc29986b91325030600689a10652267459382c9191e263441e83330a221b5c3fe80c10ab6264a060c32f132a01d40a58c1e8157266402c83e9163a0036006899d06522682006c9a117662cfc0718c8f05ce26440068bc513161ccc4c989e500eb265460881cf17fa30dc705402b8a6a3102006c991001a263c02c8bb3167e038c64782e7172e218459489cb0e8a266441e80cd00b200344c78055167e038c64780a100ea08540558bb3167e038c64782e7131e2e5c4308b29132201640b389cb073e264c35c804907c60fdc32380c90182030c01582f5026225141c740ab97fa30144ca81cf11fe30dc1658c4080eb2cfc0718c8f13220164006898f13960e7c1998bb305ce2e5c4308b2900920f8c1fb832f159600ac4c78991007e272c3a2805511ee059c050814b00ea140c11240758cf202ac0678ac1034201d2066c7a50f0611d4485407580ea21da055c991011e0bd456080cd033100ae4c78059133226444e5839f02ce0ca45d98b3f01c6323c1738b9710c22ca402483e307ee0cbc06480c101860bd44c9813115bd003659f80e3191e2ecc4c882e7164e13844c68b5316aa15ec4c980590936133419780ab07da261c4c58bc50aea1ae44d0833306522b2c069800d092a12e40ac857f0afa040c32381a300560e7c4cc883d10a623dc0a58ac1182e0d0c4a186648687266460b84b10cca19c449f89af11ba04845be41a3967e038c647898f176626441738b2709c226345a98b550af6264c02c84cd065e02ac1f6898713162f142ba86b913420ccc1948acb01a600340ac857f0afa191c0d188f7196a266441e8d3916f9068e1d781a311ee263424d84cd092a12e435c8acb00aa26440ac8999107a1cd423e89a7182e214c5a284b111262594338893f0fee26bc44284a706862df20a5c0051a721262090c629094d046e5a8869a801b2b2c0ac800d0236191c1e88717115e265430486070bf2073c4108af88237048453883af133232d408d41218c8e23dc38b88af132a182430385f9039e20843b7411b8df20ffa069c3291326016419780d3036e345a069c98d09361254383898d09721ae44cc87350e8e1d2c1ff405984ce0cfc4d0404b8c0217945e28bd905a9012602487391331012602483331341012605a811b00922cf40718c8f04ce0b9c5d9898f01a61c144c88c3718820fcc4c7899f009604840a58dd907d2016416783d71341012e4c78b3d01c6323c2b0899517fa30144c9899102b20cbc5d9864718220b1c60c8c2d18462c6468484fb03ba2b04087849710c2012c59481ab04b20f442fc89a106522ef44ce43f3978a262c399851f17ae2f6459483f3131e13d436b80210c2a213c58443f39abe126c4cf832f13420ca44ce86470e26264c26683e5162501264cf80d3023626444ca8ac7009226540e78c3718822ff44c9811b158e3044069870501562ecc4c88647000a0fe464782e7180a306429a8c2d1316308c6128b4b178a0fcc5d989910f9602944c68b2719ba27d4270896b12ca23dc38e8b3f0cfe33ca1f9c159182226545d98991180a30641658535185a206c1f98dd907d2114c4c68999107a1e92024c04907f2323a024c995039e30dc6208bfd13262b1c608899f015626441738c0518320b1c1658535185a308c58c8d0903ba125c0248105176626441fc898b178a05640d881ab089a1f2c59384e113422cfc1eb8dd8889b0fcc588840f87d237621fcc0e305922cfc5938dd90e1a26821f9cb3f14d6038c64643e9854e2682133cac71329034e08d83e901a6))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1922228c22b089b002c6058a8a8893263c59f8b9702d10b3616689908887267c19080aa874f1c742b4437d92e623ec66243599bca266218ecd91153a31a459b86bc85cf20f42818456853b32ac4c840b18162140c4c6429390c626bc4768778825717042e88b0b132103a64b780dc81a31d243ac87508163110c3d98955132e03a4068896d1096396c0958449074e26844c980b10f8a266c208870506520f8c4cc41cd8da60b9a095c7b3088626841df80e906521c74004812b12aa25b428885170a32212c2e58e5901a2263c37480010e0a2bac2e281cd0c8a264a0e6c2930ff2221c25680dd13321de43a688c081d3268422183290e3a04ac4aa80a50326067c0e6864f10ea25b428887b310960a4c3fc829d0f6602dc044864f0326067c4b687f9132e212c43a849f06521c740048cd50ed61f1c0748a71063a127c4b687b31096265c05b808919aa193c0c9819f0ff21f1c074899914e221d41d385c70b120b2a18ec991077e056c2e283b70b4622a214ec8f715da1f9c2d38c4b0262222445a837d063a1e741ac8c6b0f5d03a63278193033e1fe4194871d00120a7447b83b70a2626442e387dd131e016c4cd8cb1158a0b0454380e8876f08dc599429d90ea193c19480090b460edc0b8829d136215021dbc5a310ea0ca400485890b0e264418e83bf076e26a2221c96d133a264c32286d0855f13e442c82ae852710645f282931335103e4c7805b033504ae207899b0a32255424e86e90f3e25b40958992881f14444c7807b132905564c8899d0252055417e8e63018d100e4cc87650ec61c1461d440194be32221fccaeb027e275a1fbcaeb13ad0fce36186e28147263c051825319390fb64c780a306a1089e4b6822687d3213c3a843e393222dc42e086b716ea126423b872d0bae04c465a83528463144411842018402268a1ecc6ad145e1aba1d6c3d1079a1de21cfccbb12010e3e68a8a5f12490e164c784890dae281a11bc2370edd0de639c8dca86d32f5c5ec86ef0c622fba1abc45519e90d0e4c986670cca1aec338432b829600241998408860b33d467b8d0314590bfe18b83d907090bd64cf828918990b9e233846508c6118431086c10dc50b4637a80030ac90b3e4c881311a9e1772166c5d30bb10b2e37386ed11ee121c56e42c79342056c462429b9b1e36545d089730b0109ce18282ff192109be4c684bf187d099e1958b0a84b31fac245421f932206540c888e308e2240a107c42712aa1c8a106c5ab0876104a103c21f177d01a612983cd062e1094034420186660a0a0fbc38b0e5103d607c805101e9077639f8c268347127c53841a182fe162a0cccbc514d20b520accbc11889052e2018a090801047624882cd0ee1043e13984d881a72b1c28e40c98402283a061c5a109c5030638e88f7196d02ee4168d3c816f1c7428a40b190ca02c2055c99f050e0de41b6402f90b22fa45e48bb8803b2a445498d0319c500364c989a1001a00bc59e80e3191e0b9c4c786d70ac22ecc4ca80751976342458c8d93023a218459484f509d500360178b3d01c6323c5d98991001a263c173856100360074087886116521bbc399898b178a13d436b86b90176056c05b8647132a01d40e781d51846309465d8259019e19f430080d2805f00345d989910c8e00bc4cf80c1167e038c64782e7018606d43998bbb0a0626546088075039e096c6118c251a1227344c98bfd186e337433a81e1041a3014620897312ca25ac60c89a10156056c2ab8b27019223dc0ac8003009e06c407c8041103603ac03787110295056647b807518462654612820d1326342424b811d000a121c33f8a4a829721643c540c381822cfc0718c8f05ce2f14061411d932a192403a40c1823a264c0608b290592323c1ab82e7005e267c0068991132a073c0a5884f016e191c4d08a710a22056c3e080cf133226744b98a6d099a16145a8414b978a030a08ec02f133e155c6ec40d3840e2662064c0b711f6033c00a8266818300bc4cf89910c8e26540e781d503a6264c0698995039e13d44c986b903a60754017899f001a264432386d704b202ec2e889a10182220c1c983d7178a030c2bb80c90925030642a871d0181034e1738c8f05922d6c59389a101a6032406e40d38e3a215c06040cf93420f5c1c940c980020f9457640c393262ecc4c88c8f131601d44f287328183123c47b8771133100be4ca81cf132600bc5d989910c8e17445ad8c8f05ce01d44f2873313162f140ad89a081572ecc4308d85020a290a02cc2c9131500be4c9805905922ca40718b3f1322191c4ca81cf09ea1ae4060802f195e25cc539402f818201641648b29132a1ae40718b3f09ea00bc0068bb309d22644323885513321ce44bf89a1015631441e7877d178a206c6998bcd00ea25cc4b5896517c20eb43388559077e12fc258899c818301644ca802f001a26640718b3f05922ca435c80c110aa1d142108647107a26844bc887d09ee214c4b989650f6e047462886710cd2276425f84c50dce266c2cc8c7d1339030644189a080b32ecc4c88c8f05ce01645e2898b0e66264c4f280748177191c4b989f10d5502de007801704cd016602c8994809301244cc40b5868e0d3c063405993420f3c0e78c371882323c5fe8c050596264c12d814108420b9c4c881b50e6600bc0068bb30c8e01d40fb8c251976) (ReplayFast.packedGroup 6 0x187204fc98f010e016c32e809f11d5029e28880a6809b05d40264343907a2a5a0dbc99111c6192a0cfc19f036e19446cd415182a60542164c2c917c22f8c4f58058866b0e3413442ef97fa15246088d6684ff212c1db426d8162336a046c477011909ae68881bf1acd09a6428817d1a8907ee5f08b4f01c507d66b38b4f0a55046619a828911b5043e4cf83cd06d9024e071852f167d00564c9801504fe0bbc0878865065e26644d0826504d209ac24e89a30f52024c4b9863f02320b5c4c88c830b41024e39c8582802b09fc177826504d209ac08780931342228c44f8867065e00540fa899903f625944b5826d0e721adc23884b112ca19c44f0426d9322198413687390ce2212c3bc426d89621acc39c826504d6212c2688343087a0eb20fdc9990e7209fc17782690b0507d613f82ef04d225cc136884b14da266200ac8651346268421a827f05de09b4132826b021e005404488a51142227c19789950842086412981cf133607d40fd89450cc226fc4c88c6b132e137c10386cc85df024c451889f1b3e2b5a087c8651342043c4cd89950e8a024c13f88a3113e219c425877905de25cc4b2896b0402264c32389990ce2275413284d109620d0c359843d927e218a177c8a30126227c3a2886710d2172c2c18d9f15ad08b64ca8ac71c39043e3a2809304fe228c44f89990f36212c653876f04d208b456b409381262652069c05b0c25024e2a2854313420f3413f8865134622844348867065e034c4c885870402191c0e988830b96264c4df88e70b36163435b82411a1e25ac4b2809313261adc1778a0115ae1f343e784f08127024c13a893f0f6e193424d8ad70c3e1b7c49d84d10905024e4c889930d6e166c04989d90f1e199413284cb087a043a241c4830931161e4cd832f10ca09fc2a280d31322266441b87030b0d034e4d18421134232bc4cc82a7054a220c0698283080a1edc4cd84190e5e1f945e845a98d7e26e22a2c54515ae21a443385cb12e6173c4cc885b08ae212c234c48d08d21d542bd45a390b60b9a2a3c07f1261151613f886710d2172c4b9899904da212c53645439332168c13f80150a8a26841e6886910ce0cbc2a189730cc226fc4c884d50fd9150e2d4827f002a151c2a1886910ce29b413685b915ad168e2d4827f002a151c2a1886910ce26642d1897314da09b42dc8ad68b4726844cc82a5002a09fc2a188a3114221a4432832f097616d456b4015914622844c7801509762b5a00ac98f0b52005443388690b4516ee4d1888312f516e65c8846d1325168e5c8897308da264a00ac98f002a2664434832f10ca219c5c880170b690056434898f10ce2e44432832f0b4600544cc85b5893606444d18e3b132a266c56382828b47227c45189a10b46126c433832f092626640c889a10e7e3504152866108ca264a2d4c86710d22e44432832f0b52228c45084ba8b5326844d18435132a08644cd8e3b133111964c888e308c90d0e42589930e72372c48b85990685168e1e68855196d168620389930832166c456458d9c7a26422c4c4bb15ad161e4cc88e309e22b5c3d4899288e317041f384711c210c7e29e8bc082a30dfc0a8831e8b0b126c0b38e11132113fe4d18435043111c64718470895312a4409880f093111c62e786b7097a11c42f5845a88db173c47c40939326166c433846d01262b5a26ec6c709fd09fe450886910ce09fc05b85850f362d4468b8aed1336212c246857b10ce21a42e584dd10ca0cbc4ca828312e620ac3aa899888cb11c4232427f90ca268c45089951326074c0ea886710d2172c4d0889f016e212c3da8b511a2e2bb44ea848d14e215ec26e899904fe1d544c88caf12e6115a2c2c7b5016d160e42587b5104d15fe1c5885105350de642583788afb266423c883d0ec515ee47b871d0ef515de1e78e468aeb30dc4c88bb114d213a416a846281c7038c5f08be313d635da2b6c455179a2f8c0cc8bb31aed15a62b4899a8ad7147c6b48a69176515a638189450fa2318a0acca8902b1118e29a853d15162f04231416988aa05a22b3ccfb17ed159667d8bf88ac333ec54c455d99f22fe200ec6cf0039156e3678ce48aaf1b2c00e45558d9633922a5cc2f0b1915266178c408a8315ac604453f8ad6302a005c56b001508ae1158c088a7b08ac60545358456002a299c861141914ae4308a0e8a3f218460342c9859227fa28ec2c91505038e07189fe8a2b16d44c645138db2152223ec8e308f907e60fc8a0a82e305c43c940d381a6268a151c2a31345099e13389a08127064404945098de6268a27dc66b132513de4b986a2834f345c0d341a98352268227ac509101513ce0fc8dd689db170436986b50d610b3e09782ce89d7379c4d04145836e0512270c7f1134105960b2898c86cf250c1b343df92aa0f7a05cc0b9133910c6218899e897b064c25e434d869a268a26cc1db0ee9133e4e8898c823b0f4408e414b8296268a25dc84f0ab9122e39b87ac890b1e844d044818e761dca103c1e3040d11361f28066849330dc1648a8304561124124844c88ff2d44714447d8b362b2c3818945112d11be2e08b7108b502f639e87b10179118639c8832889b113423044679c6a2cfa232c9910d6e20220acca8b02b1118627684611889118e62284ec82b30564276446198162f0222ac0e31505114e58c86ef197a)) (q (ReplayFast.packedGroup 6 0x1a0c59f899518222f042318d77188a04b400e89830e7226744b9896d18fa34a468a832908221edc4c78b97167e35446e08a2f12d625944b689731b2226445348c371762276c34d884b11ee262438e8b290bca36b441a8ccd0ab6348469a8aa118d2018c07c8bdd055e0b844a7893b135e218c14e88df02620d52031cded01863524639838b0b0236544288d4513262ff46988d81044900d668a8991133a0ca44b9896d145e35446f68dc11b222ec427481990a7a30dc5e2899518fa1edc5e08463188a00d4031801d13061ce434d8a8711ee265c05b86af0a523294148864704ce123c42b8dcb0dce15ec679899f0e3e1c3c1998421071a236a133c957040217946d08ccd0ab6099a1afca2f12da25cc18e8c7d13290c763db898885772de42b342258ade3472031c12d00b2018c594873d0b52293c4c9406380b2018c6bb412d94d235a40fb406396520d0c59f4035841e191c3c48992804f35446e0812d1a2a05d461b8167176213a44c8816f033214f45348bc500c62ca402c8d6913be31140058a8b0b6207dc00e8983006a009c6f68da3133e0e742e88d29133a26644ed8c37176213a44c881990a7a29a45e28b2900b235a44ef8c4512663644112855b1982332a112cd211a6a2a846348aa916d636e46d4838b18e6352417b8d1d133a266419482251982332a112cd3f1a7a20444c8881716e2205440689db19ea2f1466f8cd7079a197c2f286d70a22123c2968ae90c2e23f43608aa5053a38dc15d85d708ee1bd20fbca69186e30440d2cc1905dd067e098829c825b2ce44cc40719a6a2a746a48c6918e607da031c19f12e6009c031899d132a31f472e899880c705d40cf81671322267c1ce8035093608944cd8a551a2605d40cf896b12ca25cc281816713221afc0138ded133e0e745d884e902de066429e8a69186e2f1401a8647046216a459f86d31aee30445e084631ad2311460c899305de00744c18d2900c625046a6847b133e344c6e08b3519ae373c6908d510639018e4cd839d02ea140c0b389910c8e16a44ca8993098a108436d86bf0462263c41c879b133a0ca42e8812d09f6223432987d715a6137c5b88571100e11cc24388f1196a069403180711ce108964c9899b10721e6c4b98503133a0ca426289950842196444687d7100608944cd88390ca625ac4b286bf133a1b6c369868d08f60e94031835f1a590896695874104490d7e1af895888f732d466a899910c615f20cfc503033e2662214c7b712f5067e4258c12804f05d40b389910ba225b42148503004e067c68b8a28885326540b38bb109d226440b781990a7a29a45e28b2900b235a44ef800b151605d461b8c450b6226341ce85d1085225b451589928853263c59f8b97133e1084594899d065226445348c371762025c00e84290dae1794666855b0a8611ec6188d29133233346a8896d1182315c4b6899d133e24cc6d18d91106e34544c98d210ba6197c69a817d1a3a2a8417b8d3118d231cc6a28aa9071621446d48d951b7228c4435825f082625c46e0860488f72ec44c88a69165230dc04b86d70bca33346a8896d133a267c4998da31b22335c66f899913b62ce44608cf50b42159469b8dc115420bdc6348c7315520e2c6d48db91302097c20989710c0a28c46ca885106b20e3a214c5d913250e760ba8167134625b431485d10c621a9c35684290b960e7423d8998873b26640ba85d10c52268c4b68631186e059c4c8816f176213a40cc853d178231142318bc50eb62cfc5348df91652263c4c68b97012e00742f28ccd0ab6150c6f5849b1b8218744ce899f126636446a88b391a2a33041ce447b9322238c23d463f8e3e245a214c175186e059c4c8816f176213a40cc853d134625b43148bc1188a118c5e285d10eb62cfc53486311bf22ca44c7898d172e025c00e85e5199a156c2a1842910e621b44ce8d911b8226644cf8933134625b46f58d5116723454660839c885305d461b8167132205bc5d884e9033214f44d1896d0c522f046228463178a17443ad8b3f14d218c46fc8b29131e26345cb8097003a1794666855b0a86126c4d1896d0eb62cfc5348df9165230dc4c7898d172e025c6668deb0c3a1c544cc899f12da246c214899d1b22370468a8933198235441ce4631934619144c9462f9322238c63d8b7114661262221c99f079a110a314c16713221adc4c944019b2226742008a5f10a2352c6ca8d7e8c430cbc19087c28c3b268c4b685090a2e1a9a30ac51111f1099e6608999143228842b3832680272684009800f02be099a309c991077e223a0ecc1d9134517f64d083d70cc117e6665855481a7124406945e5931a263c5cb8b29167e30dc4c88a69176230441ca42cd93222dc424c8477059917864fb899c8bbb25cc41342958d2e1a544134063852a34b418d8063129517664b680be8ba7264435b8e648b7332d472f4123801e2b1c091435591860d52230c83d08c116d66668a1887fb1eac3d383fc880310041c745a19a3a347c51c8d15106e330a081c52b1ace040c54645878df2319a2b6cb9702d207ec6228df7047e30dc60c81571762147a2a2cdb111ae36ca2a1cdef075a1582297c2c903322eca1ceca191442159c68e839c89972a746344483978a15b21cecda30739045e08b8d6688e3352469a843d9a42159c1d6cd0319bd0e360a1814116e2) (ReplayFast.packedGroup 6 0xf5c02d858b027a1054538833f124d1686710899b045e2652104c9a310962ce439c89b3133608244cf8d2b066613fc4ca4587931e213c400422f934626844cf8333040223ec117457f932a0504362403795da17fc3008208806300c401b44178b0614445f583c98f620dc21dec50301662ce434d89730b42266a188c3b907920eca0ebc3bd082e0c440eb45218e221df4290455d80162a2c5fe85408a4b0d0409143fd8672151429283fc89cf33044cc8cd713b6348a268c999106e1b8208bc1171a210f16665821c878725cc46243ad9776140c66e438f8f0a1e0c50888d886cf25941b3435787861db20fac5ad03e90c262ae83ad0ac90bde19c8545135d01c600e8207130601c2103ccd71b9e03120fdcccd19be0d5a0c2cc25040e308a0abc99f134615445648427029103166908de90739015e4898bf507560cbc02b4037891e00dc4c6899503aa263c4d0864702ae220c06289910d6e166c4cc88e30b0103164d0870d018a17f20abc15713221adc4ca8037039e191c2e0860d07b1055e66b80370c8e26540e784d1167e2ca44c6851d089207ec29e8bfd178208fc61b815903a6263c24881b51332330439c89db0aae33c46f7838f13363454690884b078a212c66b8037167e2ca44c6851d089207ec29e899517fa2f0411f898f198233c44cc89db071e345469081cf186e05642ab8def0e7226840da825b0922050416381570c12123424383bf1aa206c40c28d8f1b02030c5d9800d153a2eec6658c6919be33d468e8d3705ee31cc25b8ded061234446088d66878b267c2c88c11034a359c66587871a3a354469b8aa105ee37b44cf871d1342056c6e0879118e60ca41df83c5198a17ec27383b30b8a00fc42883c907aa122c11b8d290f0a34c41818d4489a3193c5dd44b781da161c741438f96722662181c0c3060637ca184c9a102b637044628359077e0e3c6c7857e85f3266c6488cd3158201fc18482f886cf20ec1b344b389a212dc25946518a7a2f0411f43fd9b6236cc19c8ba711ae158a117c2f5158d00de01b899882af0f3c0ad81aa806f268459c803713221adc471859b0b0100de243898d132a055c61b83fd133e370411789db0b2237b40da8d511a2a266c4248da11652147429a803706520cfc1a08d8f091e263c224807b0bb22f844918cd70a7a126c5458a4f1982243c54a8983063e31146788d21064e33d466f8ccb034a2eec327cbb30d6e18342ff83d882af014c4a3403787fa267c38e89db0b2237b40da89951aa234544cd8b290a3a26341078d29091e263c224807b02ae2f8461b803707a2182453040379b82267c38e815b109236841d98cc1077e363c3278cd7006e167453a464f876606841c9443f98060aba1fec9a1132a108419983fd132a080439c896d0c8a0ccc1e789950282108424889c70da2161c113898f0292387412d80850aee2644304843e87fb266c1fe884b1965192e3cd83e8849f207c40c824e8b07145c2c1464991ca231231bc9591c8900c64ca86490c1a00c431b842113420ccc28186b90e46086432385ff0d5d19264cd8b39133118de2b389988063266459c80308c63369417741b78ba2056c0db4629860a347230ecbcd03f5185e46f85d6868b0afc1a2448b87a20f5c3bc422f8f62122a018c999133e183435c84910a0620f44d0803112e60b9c117873d149e1aac0298435134614244e387b30d9222040448d888063266441e850300621ed44c44031933e00c44ce89990a061a6c3d8859e8c0b073c0298946834304f40d089768bb301ec06e40319332266c01889948b5319144d140319342140c018869b0b431edc63e41a59822069201bc31f08c6311401b459f891a36da200c32908011646322896d0da1161649f84a98cf612a22c0c9910be230f21aacd6906a9117e22f8d428afb054c4ee45718cae1bdc3ec456f99ea15922b3c503006325b40184529998233c2285c99d0e06385a27dc0a500a61a9a26fc08f029d11ee701808088e3114c28f8c1886ab304460c83550a950e961d28a748577373c15d430b9a7a0c2c69f445399b2114c177439d99960e72181cd3d1a7e030c18583030a1506966b481a488c335a46d2443d860e06fa200c33119890e9631b80ba873b156c21e438d8b2a0a721afcc11183226546fb854b08a60d565fe8d66864f345419341b7836e2642148cccb18e6156c23841b78b3606da134c9a106522dfa133c9711b821812112c1051b0105d64c7808501ee21da031c83f106100d639b858680631ecc230402d932a096c709402986520ccc6b0899c801f003c4cc402798ae28e2007c175186e059c4c8816f176213a40cc853d178231145e2800b151616c42e8800f005204b400e8027073a29a46948b391a2a260c4c986b70ba618544ca8c11131e2cfc1368ded1b822ff46a880310a06263459485e5172e33342ad8d91133a3304016403182ea264c00785d10b0a1ec44258a6c805b197c50c8d1d0aca34dc17b8d31154216bc63984010716167c5bb8d0904d23652014c0591aee2ca42c88b3e801f28bc031896d12e62674112817502ce05bc2e8849b001e0044014802d00620e7401a8026844b263472e8c7d1329018e4cd879b194d00d601a8837133a25cc4b68a2f132a0c7463e4035933a00d441f835e806b34544c88bb109d2066429e8bc5186e00d436d86d70da6))) (q (q (ReplayFast.packedGroup 6 0x87e1948620811b02344c84209832211920ebc42d03ad07d62158356809b0a9c02641198232267a0d9c533035f0b2428f403b9322030c23b8991133a0c8469e8d3f1756030c271880d1296078c01d85d7059e06b665a87c88097012c1b740e59bfa05d442c80e483432cfc5d880e313222ca45dd84708337263c07c804f055d05a64cf83db08f505462be8438807734f469f8a75102a00ea08ac16917c104464c18a9c8203267c19d82f481e729d431a83a481cf266466083c480e30a741208dc880c31bb430887788097109c702836c806f056c12d8060806326841048999006e164426680bd1346172c4ca864f0062041c4cc80370062012c4ca80bd099a172c4c7825b00b601c43cd8837173e0c64080849480e326641048037099a02f42c889a30b962654018804b131e01c4386833f0682248c2ec849d133612543cd8b9e80e304444cc80370062012c4c7805b132a096c05e84cd0b9608242c889a307ae37046f6815b1aa20ccc0a08421022a15fc2c5842f085606bc073833100e1039e073859113460ccc05e89450e061e6c41b80f30705039e07386470c8618dc42d828708ae0dcc41f837f062a0542073ccc10c9e30dc59f84550a6a263c12d8bfd04562a2c4878d151b1e0f5c0ad81410a72162c0d684e30b9606d45a28a7316521adc2248bb317c20eb418f81a506aa332c1ce855701ce15542a184ca81cf33046658d8f131e096c1eb815b028214e42c581ad09c606bc0d98d29172e2cfc608864f186e266c68a839d17fa34d40fa8d4918e60e2c14d88511a8a34c468e865f1a22039c60f8b7318062e6c13983151ae9045601b859113460ccc4cc803100960f5c4ca820902b60b1c4d8821f11060682088c64f133601ec03681110f6a212c5364111817a13342e5836715da125442d83e7192a115c36985ef0c1a1b64303860f106a2b6457b875d0eaa1d6425389af08be24fc36a811509521262083c46d08fd04066c380ea80db0f5c1988a7100d901c65388484809702f437587390b06167a018c995133200dc05e84cd0b9616444d1820902b60d9c4b5897300621bac275804b0202213c36b80711392044426a885b15ee066c1978259020e0fa20cdc209006e16444d1899500e2266405e84cd0b9600c4080884f139213544b98e3b1336216c36b88a702b61bac02585fd1106083c38e857b0b3a1b9a083c0d10eba0ffa038c101133200dc01886eb132a02f426685cb0b22268c10480710e1a0cfc1a089230bb2127471d899a8203266401b80310dd6265405e84cd0b9616444d18209131e1c3402d8071067e0d0449185d90f9612744cd819b0f3621647074071933200dc01886eb07ae25cc4ca8591134608240ad821f0c76074c0d0404b92e60ccc4d884211106040201bc209133200dc4ca804b00e214444e38e2913461ec43da864f0f1901c61048037132a01c44ca898f04b600dc02d89990412012c4cf8141079e268c32289350f66153c0ab892110de15dc2e58085135603aa038c99f079e05040ad898f0b1606b412d805b0e1a0ccc62683a105ea15dc04f8ac7010a037407581a1056e331a025c99f079e056c4b689731346042c4d88649045e0ccc3a2899b0ebe2514381879b106e2bd43ed4037933e0f3c10481b51332212c59c8739133600dc2888079014a28bc28c85170a06263c59f858716522e5c0b4833304922f846e08995028210843af872704b601ec0a4871f122e1e141c78a1100961ce4425899f06660f3c393871f122e1e0c0618db3028210840a4898f04b61d7c59f84550a7a30dc59c8d151b46056c0da83671aa2183c30585f311fa12dc3388ded0b7a1b9c25085771296125c02a8d8f020e0cf42498bfd000230145e08a4f1a523114378807117660eb4318404b8ede124425e403793321ce442582090096160c29d8037134626544cf8333079e193c39383e70e3e183430787708097266459c899b0e72212c4ed8cd7133e0f3c6d1820902b60d9c6a8896d12d625cc01889a31bda370408583331b1e330432986d7132a0804302872717fa191c61b87890e3e2ecc00689170ee213a46658601009608ac10e86af02b2194429483090d662a546f783270a8a218a329c99f12da268c199820902b625cc4d889991672266c1e7898f132a0504100842104b6074c0a4811f0f962b1c02a84bd82ea15da1b8c4bd06e1193e21a86048a37332c28d464b909620c22d0c511014a327228dc21d1a39142e57283371c210e0e1eb815b18be2e7c2428e810a15087e10489a102b60f5c1c9807b1c42266a080c97312da38840804049907a01220c7c8370c9500c64b689a312e600c2091c3390a8a146c1c140cf93420f5c0ad85fd0766033c152818f024508264cc89910d6e166c10f82090b42170414e86270bde194c4c886b70b36087c26680bd149e193a329c6530b822684710899b133226544cf83330c12263c4e384ff0c29194e4d185870c8a145c579464f8b962bca304c99f06660bd40a083d700f637fc2c545ff80b605bc1538e508b4308244d0899913221adc2cd821f11c6212c39c85830b0e17042c089b3053a267c2f983cf06661dbc38f87271329161e4d1864504a108264d0899913221adc2cd821f11c628bc4b6897313462e2c2e0858100860a7431385f30bde08242d084cd017a12545278d2b093a265456885871342) (ReplayFast.packedGroup 6 0x19c4179821312be191c34b820f0bbe09fc15f88aa8503335c4ed8b3f08aa0c9c6608c37121e2a544c18b29177606bc4ef807283fb14f419389db1a521c7466b89a31a2a266c6c88497183e128c03086e7169a083c18f80750ca22a3c1038dcf19960e0c4948def043a31cc54d8d1d108a0e920fbc0df07be0aba039ccc11b2230dc62284e7067631a40f28ccb043a34740fe8d311a7a0cfc03941e5835e07da0aec71d01861e0c030408f9332263c0ae80f7006226744cd89a30822268419489951ce61ce42c18871086a096c03d884b00ca1c7435b808f04f211c40f2817500aa124c563849f02962d4421383130619023e4cd815d00fe26844d1899500622674208832910e210d47398739109601940478c3b062620ac3d88519149e10da0aeccc11a2a335c4ed89a113462654018899d133610441948871086a39cc1de8b2904922a544c18b3f08aa263c5cb81150a7a30dc0168da100ca35446c88d291b8205741df8bb1177606bc4ef8c4509ce0a046d882d308f6268c42588170742191c320814b084603045a84281835e34542018d1d043a07dc665415d8062266c4d08065132a26744d184111096057400083a10182293a0aec03113362684032802d132a263c12d899d134610441948e730e72160c425807b10e210bc6e08d291982345466b89db086a0ef45948249152a260c59f8b97022a30dc2158da11aa21adc6c8847103ca05744c7884b006226744cd89a30822268419489951ce621c421a87390b061adc032807b04b611c40f2871d050209ec21b86470c82052c213834f0e72212c38e84a3051a23dc237434f8872125a140c9a3006226741948e730e72160c4388435131e096c425871d0d6e0d6c650835302a604c424b83a10c8e19040a584270792079421c415d9a7a19e454d8c6908ca3114273892918e6346455682c708260a1c4c08db916da36c46d983911ad636541a783970502013c5ea852509f234c42498d1d1822087466581a114220574315447b868e19e2238c49b0792124c098852488df2d4413f446588aa0c7a21ccb5103350f2639c884b0e3a126c28c85c90926115c19888e100c10e864d18031133a0ca443884351ce610da17ecb4f05a907f66c8899d1a620cfc63983a11a3236545568bd5058e34fc2d58817050e0b4c5f841e5814a0f24337407398e60bf2016c065131e268c018899d13420ca44cd86b7132a13fc03d84650f6e0b5c01686471332170421c86ea805b26646ff84210282096c1e7884b0e3a1adc39c80610ea21d4c3aa85c10dd617c401681fd0922175c0f2802300e511964d1899513362684018899d065213fc032841112f6191c4cc8e73086d10e630683d8886f1bac30686f0845b0a1c20940658b8201920f0c929130631cc54e8d19108a0d5c1ed4101850e16aa032c99f131e268c018899d1342266c35b899503c204043048627086e01944c780850cee028411640659332182402d8101133e0f3c0a083290842052412d81690aee019414e85ff026214943264437934601ec0808dff133e108412d8329082225ec73985bb0c8e343c56384fb0b4210e20f0c9991342268c4c7899b132a01ec0f082d71bfe34a43db884b19ae00c44ce899f079e0ca43af837b0e4e1c7c0a08421029213fc61b89331b462cfc22a8b971aa21adc68a8d91077a1ce44ed8b29086e1d4429e83271982243c54a89831b8208fc00c8bab08922a6c5d88c69035e2aa44ef82c7188a139c4948c731a3236e44c082870b5625cc209423f933e0f3c0a0814904b604e4027891703561d4c3aa81bc83c326644d18031133a2cfc22a8995133e2ff4115898f172e26844cd832909fe25ec32384111ce637ec5948115178208fc35b88710e360f3c393825b1a522f7c38f8d511a2a1ce46e081e10c1e03920f0c2490706260c59f898f172e04546028647006226744cf83cf13460ca43af837b028210840a4865d186e096c4998da31b2204e40df8037009e2ec443b83ad03c218c46088c23040e14ac19d8d1118d23334554821d058e34742098d31050e0cfc26d4449877e0f0c4824439962205a2201c33b1a6231a419f8402886f038c08a8bb11652056c1df83c305cd10b600186b71a7a29d416e8595156a10dc06d411581c62d3c08a4403955231cc6ac430d93361fec5a682af033610b44cd807f061a0bea150c07f01ee0a84201442d89221ddc37384a3092e0c1c21c43db858e36e41ed85aa86fb2ab41be43ff8ba626621b9cc6909ce2aa4494831918e634641b943e9982230646c88cd71332276c660845501c614f4193831f151e2a544c18a9b18d226746b58aa9058e16ac14389811b723464639892909ce37dc6c088f709b10f6e4c0828685fb2d1c1d042e385c60b8417e43c5925208746398d1d074b35741d0cd91133a0d045b68981050e16ac1c7c25f071b2ab41ab89331b410e2e6ca83408707335c54a8de90aad0dfe660851a86fb0c641b9cdb90b56260417a40f3932229d4079838c86df16dc555435787162aaa1a0c38b1b550cfe69b8d4a867734d454f43278a6a2a2a005c00b15150c666f58ab0861337ac54042f59bd629fa163cded15610a6e6f68a80850f37b453f427d92da268a139c4df1335055e2bc815684b325b41be40e5993a0392014c32f0051090635b846e845f1ee413e410b82b6042a066c0cd1331)) (q (ReplayFast.packedGroup 6 0x2b3c1888c03061901565b1804f1c96035a023cce90946088a016c58f122e1c5411340178e72212c00286450f6625b40c18017005a011c07682a2805b001432284ab005a2534030402d800a26844ca8031133a1adc322821f12da0cb400b80450f661544497802c808f02c462e4045933e05041e7884b131e1ecc4b687390cde159c4cd831300f632c41f587270ebe37fc4608149095e1c7c1bd828f0cba011c032801900fe05d422480db00aa0112032c5c1047d005e00286450956005c4a68060802f001400b864512da1ecc2a8892f0059018639c884b0d6e170428983d8805b191435b884b0e7212ac2e0851307b1005e68a8cd713b600142b38b2912da092454a8983186e191435b8995065a2cfc22a898f172e045429e884b0f661ce4337899b062600c44ce89a1043e12ac6c880091aa2209c058899f1b4624cc1e7814108421c9c3af81490e3e0dec5e0865d188a30446e0810b1982139c0d08ccb043a34740168953002e2a746238c6918e62aa468c8db9130224342098a67146236545ea8d291a6100b64cd84110619005e35b8c290006170407940059332001442785111342268c00b8973086a29b43da87b10a15005e4ca89a1005a00144278511134600c44ce83290d6e266c63e87b705b20b5c71480cf0fba25944b58259002e1d1444185250ea20a0c09888350b820a7449d85ef0be217cc2f488a70daa2dc2016c739000a0cdc4278511134600c44ce89a10652266c2088995005a1edc2ee80610c8e293c1418715176a267a030c005006226744cd89a313420ca439c89950d6e376411884ff133d00b64d188711ce610d420b40059332263c016805b1342268c018899d0652266c20886b7132a01ec12d8017000a021405185a101d6216453687b70f6a1ec44388ae506e21834552400580c200c44ce899b0d6e268c4d0898f005a265403d801707ae0194194841100e61904321885b02ba1edc16b85c100da023c313858b026e04f4325864d14e21f2c41a883b0bfe2e2470f884b0086125c3ab8825000a09ec49d86550cb60f8c1e0894f1026341a0aec0730c8619043238061006226744cd86b7134626844c7802d132a01ec00b8065065210444388ddd03a2052c2158427083617040ae80010b960dc430686a882bb00c44ce832900da17043218641131e096c02d83d70d6e057409e8e2f0a4905764c78a7109261f2c70f83b1093625241dc8b510e3210fa039c0611346263c4cd899500f6268401683d70062267419486b700e61704036808f0c4e17bc2c583d9027a10d420a407380c200c44ce899b0d6e268c4d0898f005a265403d801707ae0ca42088871086a170453986f10bde01b414e81310b1e172c000852514e201cc249408f85ae01ec1eb829d026214943268a7100e7387c2ff80430bad01864d085d10d6e056c018899b133a268c4c7899500f637fc13c8329082205bc0b58cc507460d4c098829d005a00040b6801700c2190432185cb0be20dc2030c5ef02e1005e12d805b07ae0ca412c806d002e05ac09e852503561704716403386822db44c08287071e104a016c9991342263c4ca808f10961edc12d802d1b42019438e8b3f006226746a88d91077a1ce45948033163201cc5d58019198211545cb81150a7a0c9c4ed87391a52212c38e8cd7134634544b98dc1178201846088a8f0ada1e0c54a84e707360782039c66f11ee0392019c9a31342263c032871d1096265404787390f6e1d446608b3f08aa2e5c018899d077a2ca408a853d064e276c694825b005a368466b8d511a2a36440198c550cde370403980f9009e066c608831f151e2a544c1815d086a30dc62284e703ee1ce4425871d1136226444e8779190e1d340f441f79b66100c68e821d199606840fe8a1082bb263c12d871d13462674194899b082207dc1078647086d01ce39c803300ca00c44ce89a3134226544c78dc110962cfc5cb83bd165204544ed8d29005a368466b8d511a2a36446b5815d050210d461b8249152a260c54d8c6915520b1c0398412850301944258995131e26844d1873902ba00c44ce8d6b1b822cfc5cb83bd165204544ed8d29005a368438e8d511a2a3644140864f176206bc1f442819a52335c59f8c3704922a544c18a9b18d22aa416380730b5509a64c7825b03a62b1c3e5805502e907f63c2891680e70a1c4c08db91a3231cc49484e708ca3112019cb3f08aa263c5cb8995134200c44ce83bd1652045429e808f0f6e212c39c89a3133601ec16b8dff1a520c4c12d802d1b42019438e83291aa2104468a89731b82330403982e105b609ec69e81fd01f2013c0fb8281176210041348033177101ce4d089a30062267419480650e3a212c4c7899b132a023c39c87b70ea225cc6608dc1145e2cfc22a8b97077a2ca408a853d064e276c694825b005a368466b8d5108221adc68a828d01f2013c15f83bf17622eec0d789df151e2a544c181f700e50afe03d82d71bfe2674194841106a61e8c0988af909161e143a98a110b010a364d089a300622674032871d1096263c4cd899500f6023c16b8dff0e721edc4b98dc1167e2e5c1de8b291a5200b46d08d511a2a0a341df8bb1035e05741f4428d92e625ac517884b0e721d4441d899b06261c744d18031133a268419484110d6e32841ad83530f46171424b8d570262122c0a987550ea6) (ReplayFast.packedGroup 6 0x26444cd8031133a007c00b898f1342056c1df83d70e1a00dc1548021131e096c02d8999010a168407589ab13460cc40164021807600844d1834d10e621d4113403b803e00144c889a102b600c44ce8613132a027c4c783d704b6016c723813d14e21f02016c411131e096c03f86770b4202843e584570c9a09e461d4021933a266c2088991004200b40aa864c806f25cc585402d9336267413d8150803f007c00b8dd9003e005c425802d12da1ecc04d8060805b00145d984e9167e038c29e898f006226744cd8991003e268400b871d1096335c0da8d151b22268c4ca864f1aa230dc4cc8d2913b60ef45fe8bbb180a2f043188159188a081c6e7801d1bde0cec634803712e600b448b4037934626744d0899903ea0efc0ad8dc10e3a364418885c50766100466082370ef20f5408e803f19961e1418183c4805b37043c2878314220e6c061892918e60d5c1638413050e26046dc83411b2a2f541bf8d30803f1ce44cc4017806226744cf80170642268200bc017109e14444cf8005132200c44ce801f0f6626841e7815b077e1e8a00fc9a3002e213c288899f000a26444cd8031133a007c02081b113420f3c0ad83bf078630544ca87a30f6e34cc4bd401f800a2644018899b133e268c011899d0822005c427851113420f3c0ad83bf03ea0f0c0a7807f0762042c3d18745085e1edc22b883f04e60bec18082f9016a1d7c4ca4017933e00c44ce80170642268200bc005131e267c4c88017134200dc4ca4017800a2644018899d133e005c4d0815b077e13844c7896d0f66212c1e780051322056c018899d077e007c4cd83130c8a00b428187a2805b0a144ce83bf079e1a2403b84191c9a055a00fc0a50f45006e00f80211209005e4cc89a3133e00144c889a102b600c44ce83bf13360a141e7884b0046263c39c83b1132a05042108037023e04e422482690851001600287b312da34944cc80050c8a1ecc4b686b7133600c44ce89a1002e006c4ca802d01be00ec4c787b312da127403d840f054614644d5403b807610d4283887510e6172c4258a6c807705b41eb821f131e1704586803b082900b6322896d0d6e0cb44c7805b0f66060c01689ab06ee03aa01dc1cb027a04c4715858a805b1ecc4b68517009d006e4c7801713420f5c018899d000a191410f87b312da1adc4cd899f132a0cb40a085c109f6006c0b681d700d2162c02a83510376017c42c831501120dd4025401b967e2684018899d000a191410f801707ae2654055899f0282263c02d896d0d6e0cb42e084fb193a391c5d880e31a5224cc6d184ab172e34544cd8d91186e0f646fd83ad1652092423281e5188a00744c1801b0062267435b898f0c8a087c1eb805b133e17044b6832d09f6327405581411c8e060c1ec8a730a2e01146ff809f005a0dec1d185ef033e1f2200dcb750db2011c0048dc119820e7419d8d5118d22aa418c841305ea26046dc8d1918e624a400d803a808f25b44cf814107ae263c35b864514e6145c018899d043e02ac02d832d0b8213ec64e8e4707b217bc14e813116ea162c0c18045186e2cfc5cb8bb101c637ec5948465188a09241d681e5003a260c69489331b4636442dc802d1982175c046839d008629d419d85ff1252124c2d785251b82011c1be4055993a02ac4cf898f00b605a44a58497084e10741b681b90e3e10fa00dc01b02f9011e6a883ee808b000424a858f0bde0a72016c96d0c8a1adc4c7899f07ae170427d8031133a087c055832d081e027c0438317062a30c41bd89c5083a0db407d82b719dd005e00287b312da212c39c80170136018200bc9a1002e05b4002864512da1adc4ca832d1096263c3d987390cde159c4cd8313006226744cf802d0032007c01084a100fe03dc559817500ee133c10d84910a76010c2dc869f0baa0b142c786e7044e1c543bb402d805a26544cf814113420f3c018899d1336005c0eb816d000a19144b686b7065a212c4c787b30e7219bc2b38313043e209c34f80450866086c02a899f079e26744a5836d1c621c7c213841d169a2b3c02383b91806035c06c804305c20f02022cb3f08aa263c5cb80050ace2ca408a853d1342005c39c896d0f66212c018899d0c8a087c33789950d6e0cb44cd81d7005a209c03c8bb1035e277c682869f1aa2267c6948065133e266c0048411008a0a5a032c9331b4605b419383131a2a36442dc835f0b620e0c4c1806516c610b454d8dc106e501964cf83cf00622674322896d0d6e0cb4425898f0f661ce4337821f12960db4718871f084e10742128b4d0622300c1ff8447055d01862c18827009f02c4151402d932a267c4d08031133a266c00b816d000a19144b686b7065a212c4c787b30e7219bc2b38313104e1a7c03c802d094201fc07b8ab305f6133c10b821b012a010c2dc85c3058a2b3c37382a0805b1ce4002896d0f66212c018899d0c8a268410f899b0626159c4c7866f132a1adc1968017104e267c0a083cf02da00b4219821b00aa267c1e7898f133626744a5836d1c621c7c213841d169a2b3c18680fd01f6273c023402d9342005c39c800512da1ecc4258031133a191410f899b0626263c33789950d6e0cb441380790d3e23044cf8141079e075c0b685b900c2013c0d58627037a0a743aa802c80c3267c1e78739131e266c4a5836d1c621c7c213841d084a)))) (q (q (q (ReplayFast.packedGroup 6 0x5966dd88d082bb36e4184415b9b720a6a0abcdb911a10556666855a82a3370416341459b820c6209ccdc11219045e6f7833a822b158419d410b93060cea07dcdef153503ce0d789de81d735a44ef40e7860a1592053c3051a3d023e67a8d1e80af2c3402b4045814e0112043c087132101f603e899e8037023c4d040198032006a066c6990779001e18580068157065410440a7805215aa04ac5b1070502366228159070501d6496894d125501b65a8884b1a2e209a018cbd717b2070c0e4402799ae0e540134029822a017a010c98d133200844b980b280432684010899501d603344c6899313321a641de88f70e3a07bc0f185a5005212044ce8599117a397403682751a72051456b4021934226344cc89950d320ef4075898d133203ec4c98021132a033434c89db19ae073c61b8cc1164e14745fe8095121e2a5435c8647133a029c0468bb31a2a0b244c1865113320ef46d181850c8e26746c78b67011a345427380ab00ea039c68e80b50b5e2aa46e080311aa21302075c98d13321a644d140df88ba218a066c999019a2ce44cd40cd9342266439c8993019a26344cc802101be036472e80fb132a27bc075854d133a1ae4323810b01e612fc25882990a060592085c99901f6265406f898d1326036472e89ef01d615344ce80cd11ee0ccc13a810a81d726344cc869881bf26644c68699134503364cc80cd1672266a066c139133e03ec4ca80df13de263401089991cba268406c80eb12c2267419984070832264c35c86470e8a20f4281884b0216033408b87308273266407d899501be267c4f7898d1cba268406c80eb12c2264c19984070832267406d866107a2042e4c689930d72008407d86471332140c08b837881d726344cc869881bf26344cc8699134503664b980b2811b2514668406d802a0ccc13a889280b7268c4b6805a80af26841df816307660f441bc404987a20de201ec9990e720122010c02116722662010c9a1132603ec3238999131a0554010899108f200f44b987951bf612e42e385a2807b05540108057007a05441948999131a264423c89930d72266c07d883d04de03646ce85c1132a220c0e98cc50936003c26b847310b9015e010899d007b26644c6899108f2264c35c883d027203641b24021931a264c0aa86b902a2266c07d86470a0636745398973132a0754010832918fa0b5c046402182aa30dc6608b270a3a03ec0a88d15132a2ff404a890f131a140c4c986b90c8e29cc4b98883195e267c115896b12ca36744cc8dc1133a363c07584cd167e145408580df176600341648ccb178231142ab839d130630446a88021144201b40ad899d133e264c4cc8b27131a0f5c2fe8057075e0cbc40d84991426344469c893f0a5623bc01e406d97662cfc5938bc500da01cc512415582a203ec0e7899482a326644c689a30f6625b41054031858e260401889730459008668a8020826f268c09b888a81f7263407d89a30ace26620a3c6730399050602a83551bee08944e1413d8ae62d940fc41399332238c37c89e2826f298c2a84073967e263c3778072823f0b0c1d8411d98ae348207ec1af183102465ea8091019d03ee4cc80fd12e603ec4b689a1131a2ce44cd8e5d12f903ee07d898d132603f44b98999133a15a44b689a1132a080403e899e81f703f44b98993133226344b68a2f1342047407d8e5d12f9023604689a081f70ca44c6883d0d72266c262824b160229bc3cd853113221bf407d87d9077e0a643828ca8823b267408e8999131a264c07e8a2f133e133408f81910235047e4cc899f099a02f44f4410b817a263441e86b9097e14045278b51096a019a06fc98d133220f423a810b01bd04764cc899d131a264c2b480fd134225b44b982011329045e4c681db042a346a075c4cd03ba03aa02bc99d036e0f5c02b4113867a06a2085c0d910b500860558020820b34444f28394808b18c453489e51766011207ec999131a02ca07dc99b0c8215c4527407d91ee1c7469c85a5065e083c03e40f391ee1c7426c84cd09020b2c24c80f30a42219c56b87e50fbe293c3838b1681e723dc38e84d905962b2c24c84c70fc6148206fc99901be2632010cc691a3a008405a8c7281d702f45a88067149e281206fc4750a6e2bec08940db89ba264206cc98d097213f206bc257132101860308d8e819f297c4ad40b592320cfa055cd290675029e30f85970b822c1a04fc9a1001213aa00bc9731b22370400b8d51168d02561158326811f05cc53883aa811b2bac01b40879276185c4d7406d978a2c9c4c88bb300b201b2010c99f1b420082036cd67173a01b2042c50312da111203cc1fb1a3901ce0828bda80db2c9c4c68d6716ba14ac081821513e901961ab8aad1092368a030c93318c9017e28e852e80b7268c3df892080ab14fc5e0404f85ea0832025c767022d011e69e8d3f17560c1c40881bf0ece279a022c1b319b100ee17e82c880671ecc3db897a80630a6c08040219a322124010402d8c9a0f72010caa907b5007e68a899b17aa051c69e8d3f17562924183826b06b1005e6c88033133900160028b3913310016018899d000a268410f83290b51001600289910062267400f80171342056c1df83d7055200844d080051322056c00f8031133a266401b8017132a193c71487b50f622bb430a4021814e268a00bc995000a) (ReplayFast.packedGroup 6 0x29a45d88bfd172e104419483df0f6e34a407e8da1133235442818691165213cc4258b390e3a23dc6528d15169a29d462c80f48153265407e8da1134604f40148cc113323544002899d1b1e02f442484cd0b96041422c898f167a34a47208e29109e11fc22a84831a2a1ed4054850f09862ca4608831f17661f8469f80fe820b02f426685cb06ce264405585c10d6e238c5a88a4f01b616340828a6d15e618bc36f85e70da904f64ca899f01fa2682082c9910156163435b8a4f0bda1ac204ec05f178a270c04e410390961ce441b879b106102265e28089020903fe2418bfd16422f140db8a8f134202242a580f51b7e0e7c09e403d834a33647308c23184a0614594867d007903f64d1833309fd02be59f8483178a398404ec0fd173a356a044cbc51aee032442f810280af261409c8db504ce104a014c99900ae00a44b6405793362ce2014c029011226844ca8973134605040e7807c805326640148b39133500a64b689a1132a015c4c8808912e626644d18141039e11644cf898f163a213c51786930d3a014c26681bd01fe02bc491802902c2036a014c005133202244b98995134205044cf80571322268c22c898f0d3a06f4594823b039e058c58e8053046a093412a8693145e34a42758d8f178a2cf424181b702d621246d081f5176633046a88723041e022c31d841b03e6079c0ba83bb0f322f0468a8d0b03fa02745478029151a076a0b0c4d3098502be4c7884f093a1394057806681ff213c11d849b007e0a9c0338ab702c2135424880fe83bb1c2c71d41db83f203d20dec4cd03ba113204ec07f060202720bac98f109e266441b87030f3613bc63741419346073c10040d581aa268202bc96d132a26844cc89731346073c0ba8995134605044cc8c97133625cc0e7808900ae2684100807c82eb267c100899b167105064ca89a3039e022402b899912e605044cf81af13362ce20a0c1ef03c6266447181411342268c19481cf050601f20a0c99b0f5220dc381847d09e22b5a02bc05712d903561e68392803726844cf83210822006c14b837919620b6439c884b0dce0f440b9891707661c7c1a5836c80af26544d0808912e626644d181cf00ae05b44cd8201133e28bc26680db0156143c06a40db96a212cc03340579332022447181db00ae363c4b98089132a34a40028bc50aba30444d181cf13422664471859b14d233046a88201133e36844248c971a2a07940f687130a4629d4197820f02ea263c59f8b9708b2120c0b58bb101b607445fe8bc11652050427981bc83cb266404488e3093211dc12041db89a2266a0deca8f01e905d6287858880af25cc04489a313422664471859b0652015c0ba8973011226544cc89a113460ca402b81cf11c6166c100897d0822267c3db83df0d6e133434e82cd0156019c37f8713089606f443f82650cc905d64cd8945106e1e6c0ba874f0b7e075623b8e38837b1cac1278cfe83331c4c25d41759332266c3d4872f106e1c0c711416d928a20dc3818804821b02ac03340899332022459c401b933e0f3419081cf082210842048cb105b205cc00d833d0c760d240a6409d821a02720a3c05f03b6120a07ac557037902de5ea8174811326844cd899d1332001421d899501121ce4517896d134631f419481cf0f6e0864391899f084e1c742af88f704fe11642e94089932a266c4ce81d7087634544b689a318fa104419481cf0f6e0b5c16c821906c61c8c2058173133e3684213863b0772014c51789650d261a744b58089133a268c4838999000a174c194812b00a6073c20583630c760ee46858bb109d226440cc84510a7a32d45348d291b2233046a88bc5109e110453a8c1117822a3c05b884f1322266441e8479089e0f944da8cac816f2ca402c83551ab6155c72480b704a629dc5fe82391692359c18a80f5132226746d88db31b8607540f288c90ac6051a07ac16d12520e746df8c2301ea360205bc99114d22ec44ce89a3065236446608999167a07e41ce892902da36c46d98dc303aa232426985630aa502264c782531806271404480b681eb07ac07a41fd8a0a0c2c13041fb98e624a405a8047033d07de62b8d6283cb2bbc25288be83c31044326829683b72ca41a18b3e83ab26746d88db311960d1c1f141d189062f144c88bb114d235dc6ad404f934231a402741cd81361ba20e5cbd5008e28e2025cdb11b660e64465804a81bb0a2406e41bd9c920e740de415d99ae114c5b4815c809f34641ab804e82bb315c6b1404f82ae057402741c99a620cfc63985fb17aa0dbc6be817083870a1c1c58156837b24a40b641bb9a32055a0bac98502e904066348c73020101860308d90801706d400541b98a82002a0dbc53f001506d601d853e82d705ac29f41019a320d5c08041b388c20bba047cd29011d05be49480b514aa05ba047c08f016a34c42fa41b1909a1d5a060c84b0181039e66b8d6501cd06be19182828357042c724839d1a7a34fc5d5843d0349067e2da862880f3335c03c419b9a322ab40a88413050e055c0b28db316ce0cd44c241759b6a099a0b8c15702b608b2080c15702b60402014c51d005214f45e08c110b5a03f41aa89e51bed039e2b78de901cd05be68a8d6282db31cc2fd8aa902a205b410641159a5204520b6cd1902ae0a1a01dc51d0076017a0b5c48308aa18720b4cdbb04bd)) (q (ReplayFast.packedGroup 6 0x267c4998d9113b6157461b8b3f09060154622809519ae0ccc6d18c5d0cde1a0405c83bf00460a1401580f501fa0aec6608bb902162da41708c6906a62aa40c481cd00ad02e66a8899d126636444ed8bc50aba30dc36b8b3f09060154622809519ae174c02d85e500a60aec6b28e4918d22aa46608056804f26744cd84111a2a267c4998d91003600145e2855d186e1b5c59f848300aa311404a8cd7066610846d18c11147a2e5c1958e7317fa191c6fd8b211652398406485490576042c6a88c691552009c01182850172354400d8c37000a304436b8b3f0906267c5fe8b21172e28f421084110656191c1998e731bf62ca406485491266266439c884b13b6335c6d180090f6619bc48280fd000633045b48057039a34440bc8c23184a0614336867d166102e605c8134804f26744998d911aa231a45548d150dae2cfc60889911762330401340b998e602d4494804700f102de05d8bd5016734644c28aad02c500a600d8005133202dc68a8bc50aba30dc36b8b3f0906015462280951a52335c0598b291cc207845cb8c11015e00ac15d810b1aa2266c4ed8da317fa33045b481f702de34c40e88c73008e17ec1ac8029017102de39c858306ce1b4c01a87b30ed602dc41a8a1f0c8a026c3f783a881732ab409c80b883c7238c69e8d3f0176203440b88f10c4a1e04253822106f107861b387390db21b4c51e89910ba602ac47186b70b3616342f685eb06f218e45258a4f10c624fc3c741cd9766006c0028c370399076e12e82fe839f304466b8b2100562da40fb4183934619144b68183039e14220ecc9a30c8a25b40c181d9039f145c61c41cd97fa02220b8c39d02e106f64948d31037a005a0b8cb691252358c6398d3102e1069e6398135933e368c49981a680cb24a46398d19026a01945b48151039e025a0e1c933039a0d5c698815117aa070c0b041d7925206b20e6cbb313222ff409d41bd9ba234a4698417197aa07320aec111125206f209cc15100c205c2013c4e914d20b545908c371aee057405a8d3118e634640ab813902c20a1c1338d9d1b6a2ca44c280270121075622f88b4833731cc5ea819a83a3311c63985fb026a01840e441cf86d205c20cdc38b033506c64b581b0839b17ec6be819b86de066a0decc69035b31cc0d3caa91a32066e0a8817082eb2da4080416990961e6c3a8416382ca05a40b141739a66354c563417182ae058e14381618b5625cc209414187160e340a885ab050e055c0b28db106c2261209ecc4718e636446348d291a62005c28686e5169a36844ab81c8827735dc0228b6903ed04de00d8005178a39844c78b97167e30dc5fe8044826b24a463980b91a62315c6b14115814a140c5dc41019a42358c08a80b50201047668a839d1822266c0d58c69155205442d5828702ae07ec68c410581822b5c0d340ff8a0e160c0e640d19aee34a46c78cd71a2a011408e8b69021631a40678c571ac5033e6948d8f133a02d46988c730173066c68c8db100ca05c205bc48d0c063a0a054c99f06f604ea053c73911e21e0462940a38f6609fa042c98f0a22157a034c0ab01b5017637f85e080b730444ca8bc513222ec40e88d7708a500a60678d7c8037006c4cd802902062662027c99108ee188c59680a6809b35dc0d9401b8052266405487b30c8a006c026850710ea21cc2e5884b14d901364d0804d133202a43d9802900ba212c536404d9342267c0028999005202a400d804d133a24cc6c88cc1178a271c59f8483036e2ec46bb816b132229a40758a8f0d6e174c6d186451aa2087c029805b133200a4054801b009a2674322821f132a264425586b70b82267c4e387b3079a028c027883d0a06021423c8937110213b436c83ed108e021c040892f0269013e0028999005202a400d804d133a34a44cf85d313221adc322821f00a624cc6c88cc1178a271c59f8483036e2ec46bb816b14d203ac5478da3131e2e5c6a88b2906aa2ce42ab8d151c922ff402784f30521016e66b89db16722a5468a835509ce04440278c731a5224a2029c99d1322170453a817d08ee188c16785d706f606b2026c99109561adc2e086450f66016c63f81370b3621bc4a6829d0b961b7c536401b933202a43d98029003602c44258a6c8037006c4cc80a90f6600a44d0805d109629b200dc9a1015226644e3898f132a02e400d8d91133e24cc210807b04a6073c6608005178a2cfc24181b7132229a40b58bb11aee03ac54785d31b462e5c02980291aa210d443c8d29196205cc11a8bfd04720d542ab8c11016e075c21a899f0646263c4ba80a300d2110c24b804d06a2078418a8375029902de66b89db1672159c6788d1516523484279810b16d231a46b1816f155234c463980571a3225440ab8d09027205f405b8412803726644c885d3134210d41f0801a817302a44cc89910d6e170432287b3005226742cd88e301560e1c2ed80ff09561ecc4a689110dbe034405c40ff8752145c4258a6c810330c404040fd99ce241207bc8d30dbd03d607c80f7029d029e0ea899080af05bc51c8c73014e346469881570122015a054c9a1027a268c4ca81cf005226640028bc5086a03f4054897d0f6e38a44c78b3f08b2120c0b589911762174c0828bc114d235dc1aa8c5d19822f1459f8483036e263c4d18435039e25f40b58bc1151e364422c89910b82) (ReplayFast.packedGroup 6 0x164400a8d5100f630dc5e286d7167e120c02a8c4508aa118c36c86d3172e01a43868057124636840648d8f01b2001460886d7133200a405780dd165100a600d80050dae2cfc2418999178a30dc0158cd91aee27940148bb280d3133405e85cb147a26442e9806911c616342f580b881bb120408d40d9803a26641b3859110921ce447b884b0e3a36b466080d911ee34f469f80bb14ea203440a88b711ba1e0409040d9873a0572064c013198902e639c884b0dce15ea00fca3d003e003a056c42f07a6378a048c0ad05ae19345758dda805b2da40b78d6318e634c41ab815102c20a1c0ab838b0396024200fc4cd133202f42e58739109620ac2c1846900cd00564cc80151672266a00ac01b000a266400786d311ee1c7437586030e72212c48b877f0f02005400f899d0db200b405c81f51b2235444ed8c37178a1b5c59f848300aa311466b85eb17b203345948e61034a373c2ae80951a522ce468a8207022e31a4208807b065236843c284870922030436d809b0ea21edc5a888711ce6127c2178457014a0394064899d077e09e44b789dd0cf232840a9865d092e01044dd40c9892600fc6608b691ac605bc6988c73002e141418580c3038237ca05cc73910961c7448b87810efe1bac2f580c111ee1b4c51e89910ba61adc14e858f16a21d441db883b08bd026e3c0877f13b6335c41d8aef017602066608170807b26741df841106521ce44388ce1198a1edc62e82e105be09ec0e9815f024e2ad4482402d8e3a212c47b896d04da1ecc1d389150d76037a00fc36708be298200ac01b000a266400786d30db223dc37586030e72212c38e89170efe1e0400a899d1a5224cc6c884870efa206c4ed8bc50aba30dc36b8b3f09060154622809519ae30445cb8bfd164233640168d511672033468a8b29040e3984064810b1a2231a46b2807902de34c4639835702a205841438157003e0e2a016c999001e1ce44b680b10a75005600a836712ce0752013c02705ae0fec0764027884221e4441809a801f26640078b391335003e01e899d004e267c199807b0822003c4b9896d1ce6080416b80d4801f01ec013803d133a34a44ba8d91133e006c0028a3d133201c405c899d133e0f341998009001e027c06c8660801f006c36b80090c8a26744cf83cd0666108451e86db13221adc61c84fb0b4202041a882c1057a043c46d89b7166a04fc0078347005902e606e870d017202b416b83f101d903560e98ac7001e0352076c3f90c9903766a88c37178a1b5c59f848300aa311422a84630ba6016c2f2817d01c200740aa80fb18d204d463989291a422ce468a40d9854a2baa05cc07b0e1a267c19984210402074c4418ac70c9a03741ee8277023221c465182f105da19740ef82e9022a2d7c7368e7b092d01c61738dfb0e7e389a02bc3cd066608044418660807b006c4cc83671aa2267c01383cd0666108461b8005178a1b5c59f848300aa311422a846318221b643698b9710961ce459c899b1a2a00f402b897301b210ac2178b291cc202bc05c870d005600745fe80c900e21edc1f8864d0cde042409f88db02920b041a889048173266400d8005133e009c01e805701b225cc59c8d1513f6354461b8bc50dae2cfc4c885d3070e016c2f2847714ea006c00286d7167e115461b848308c62f1402a8c45003a34a472481551a42368c4cf80b912660724660819e8173006c00286d7167e115461b848308c62f1402a8c45003a34a4724892918e617ec0678cc1033d01c64cf8bfd1a52304466081ab073a01c4056c97b0b76026e1928ac680e334a46d1899f1b1e31a4067819f1a22011c1028929024606b202bcb3913361ce44258367079a0ccc21086d90da628f4056864711062cd433088e513220e1c2c686b70b3617b42f5862500ae1edc3a888350eaa26bc3bd893f0e1e1e3c31740579322166c472827512c227643c7826300e21c3c3bd403d93322ce44cd87391096009c4cf8421147a25b401a853b013603b474182270d02050c2f3829f093e04642ec829c8053238c01e40279a52266401389991672006c0028999133e07841b38d291096276c5e2855d186e1b5c59f848300aa311404a8cd70666368c36c86d3172e266c68a802912e625b4517820103a62ff402b87b705ae27f472e831d0c9a0c4c6a88b29106a00fc66084e71cc20bdc085804502e2047469e8d8f05ba0b6c1df835d17ba138a02bc01b0052266c4cf896d17fa25cc100868d0d063454002899903c20d9c69489db178a157461b86d7167e120c02a8c45012a335c1998da30db21b4c13a8c7d1b1e354466084e7021631a402b801b000a2f142ae8c370dae2cfc2418055188a0254273810b198230445fe8b2113320d9c4ed8cd70db21b4c51e8a6911c6166c0f180b9007a1e3c0b885ed174e11dc22d40b9803600145e2855d186e1b5c59f848300aa311404a84e7021633046088bfd164226641b389db19ae1b643698a6911c6166c0f1803d0f1e05c45b3837880af2ecc0068d7716d204740e7816f067234c463980b6804f2ce44cf899d1266364400d8005178a157461b86d7167e120c02a8c45012a368c6088b971332009c72e8d5116523984057805712e625b45fe80c90a92330408e4057803600145cb86d71822266c4cc80271cba2ca40578bc51cc2354442587b706261ce44ce84111a2a))) (q (q (ReplayFast.packedGroup 6 0x81c08b8cc116d2358c0b78d3118e6014c4998cc502e20284673804880a726746c78c6902020ce405b401f933e0ccc210899900362ce468a873913b6335c6a88d29002a003c5cb8005178a30dc03883e70c2a160c59480a50a322cfc02f81b50492398454a801f00a601a43d880331782293c5fe8c4507b21bc402282471b9e081c67381170092016a034c01b1096266439c8313133e014c499800f002a10840388583003e335c4ed80050c2a2ca41248a95178a398402f8b3f07ce14646d18b391a2a3544694807b172e30dc0348647149e25ec608805500021c5404e8c4515d6245c660802b0356376c3c181710c9a34f402e80c280d3212c00a801b133201c439c8313133e014c499800f0842160c00f8cd713b6001430a8b2904922a545e281b5167e0f9c1998da3167234546a88d29172e30dc1ec86f118922ecc0798c450092392466084e717fa04ec0e4405d807e0b745ee405b933e24cc6d18d151332276c66b800d0101012669e8d3f09c6205c25180490151014e00d8005001e266439c8583002a267c2108071003e335c4ed86151652092454a8bc51cc2368c59c8d151aa22e5c6c7805f0c2a2cfc4ed8cd71a522f1461b8cc11822015404e8c450056139c0d58b6918d2358c067401f80360f9c28c899f0666212c4cc87390c8a1ecc2d983d9189e0c4c00c8c4900a610441df894b029e00d455e83a9003e2c0a029c645189e16cc3d983e70a32212c39c899d006a24d455e83a9160601d44a9859310c6224c48b80990e3e0daa025cacb0b7900a62668066803f164c03a836b12a6218c31f4015801e00544cd801b132226642e086b707b21904321885b106e05a200ac00f002a006c00289910b821adc1ec86430c8219143238999178a007c01487b70f62016c63e4029803600145e289991322170400786b707b2191c32286410c86005400f832910b6012c01489730402083c6d080251a2a20dc0b440299332012c00d89910b82003c35b83d90c86190442d80291a2a20dc0b440299332006c00289910b82003c35b83d90c8619041f3851900ce36445e28575186e2ec42748a6905aa0154622801500e22e5c608875b034200742f285d30362014c3238645003e354469480291c923684634820119820e740cf81bc80b7172c5524025803626644c885c10d6e0f643208643021a36442e98d290c8a009400d8005186e26445e28bb109d229a416a8055188a15d459f805b003a021a029c99114ea013c39686230caa198c11983f28097006c0028bc5133226442e0800f0d6e0f6432386450c82190c00a801f1a52216c60885d3172e30dc4cf8da312ea24cc100817d01c225cc3ad80710342006c0028bc50aea30dc4c88bb109d229a416a8055188a00744cc85c100e21adc3ad85e502aa03ec0258d15106e05a2025cd511a420724660819e803f34a442d8c3713222ec42748a6905aa015462286b70b8215d42e9899d070e035c05584771652019c5a88a7500b2267c6d1812d08420ccc100801d021225cc070875b0bca055407d801f133a26442e088e30b1a166c1b386b7106e05b44a287510c5e03dc02e401f9a2a35446c78c691a42033c660819e802b266400d89910b821adc1ec86410c86216c00f884b1a52266400d89910b821adc1ec86410c86216c2e980150362030447b871d16a209fc48b8751129e1dfc3aa8753107624f200ac01b133200144c885c10d6e0f646a886410c8600546c88b391a2a2f142ae8c37176213a453482d500aa311404a899d019a2ca402c812d040e042c63483290c8a174c4cf8053125231cc09a401f933620dc0b440159096216c4c886b70b8202ac2cd8b51092a1d4438a88e1122d003e007899b16722662009c2bb1a063482007cd2913322ce400f899d0652005468a80690e1a003c4b980d4801f005468a80690e1a007c4ce807b001e1b5c36d804b1b42004c048404b803630dc0028bc50dae2cfc2418055188a34544cc8a3d002a01c45948e6100d22e5c60880af0056007c660839d08aa118c00e899d1b22354403d86db015a003c00980c51c9231a44948c731a320e340a88161050e055c00d8005001e1b5c59f8455186e120c2318bc500aa31145948e6100d22e5c60880af0056007400f899d1b2235446d88db3119a00a40e68bfd009503564b680c8818b26741858505077e07d4386832913321ce447b884b0e3a36b4061805101f201040e0806f055a0ad415883b102be2bac326827907b9004e4ce83bf0e1a10441948999001202c44aa87b3013e004c4d58aeb14e203a43268279158a32bc1da8a03025e277433c828b058610c416887f480d3007c4ce84110652364400a807b001e006c61b8005178a1b5c59f848300aa311422a846300b60074034897312da39cc16b80c5010d01a66a88d910036001436b8b3f08aa30dc2418463178a0154622805b003a266451e86d30db2174c4c886b7009e3924634899d00e209b42f280291b4224cc660839d033e01a2062cda101aa0802043c01b000a2f144cc85d31aa200a406685e480d324a4698819a809f264469e8d3f14ea203440a804f08ee23a4043402982aa26644ed873911ee212c38e80c5022e36b46348a75125231cc68c838d02a205841438165130a2f546988cc1033d007e6948999003e2ce468a401f8036007c4b9800f000a13344cc80bd0b96) (ReplayFast.packedGroup 6 0x2d4016402f8dd6121c2f185f70e3a212c39c85cd0b9e2d440828e1b0966012c165402d98d2069a00fc9331332276c66b8201198200342948174801f00d4113400b802a01ec00789990036007c3868923005a25cc4b680c900ae26744cf84cd017a002c35c83d90c8627a2005c84b00360014594805f0a3a266400a801f005a25cc4b68057133e1c3403d89230192267405e8849099a36846c78a2f1aa234a45e28c370016190c5278c1108c6015401e8c4517fa2c840178389133100be5d9805900560074660811c8017006c0028bc5165206d402f8999002a007c016897312da015c4cf870d00f6248c064899d017a13346d08d8f12d628bc6a88d2903ea003c5cb8c3707b21e2412386b31766016401981910e7e00f468a803f001e006c0028015003e00b44b9896d00ae267c0198b9700f607d46948d510e1a248c4b580c9133a363c6d083d90d6628bc3c48bb302be266404581d30e46107c20d8965005e08a43318043178a2ca40058c371982243c107873f08d6016412381b500be01143db827517fa2f0462280d903662f5c5ae80310c66129473789af12ce12a45464045803600145e28b29036a017c6a88999186e20bc587883515b224c403f8bfd1782311406c81b316ba2a342c281fe805f266439f8b990ec22cfc68a802e807f1764538864d04ee198443883d3081a2ff45e08159188a036402281b3167e00c40df84f5008639ba01ec79b1c1d00ce594801b000a2f14007802d145e1e245d9805907b21acc0da805f002a007c4b9896d00ae267c386807b124603244ce84cd1b42363c4b58d511a522e5c4cc8c3701b6019c5a88de117fa34545e08159188a036400680450366083c59f81990ab100be00d8005178a2ca40058c371982243c02c81b501e6311406c8bfd008900b603d8015003e1c34491800f1332006c03883e70c2a029428b8519005a02c4014899d082200f4217803310b20d440178647149e00042ec8aeb07ee12b4093827b00ee125c16f8c9d03e2052a017c01b001e0f9c052861506a226741df841100f61c3449183d90de2091c01782d7054a09dc13c896f158a328432e8ab701e205dc08f402f933a0efc208807b0e1a248c0fa85d915d62b1c2568129024e09ec3e4819d032e01dc24b8181019600ba01ec0c9133900ce00d80051332003c1f385170a3200b4014899d082202c4052861500e201ec00a801f0e1a248c39c88f70e3a00f46d680330c8e19045278b5109ee00042ec8aeb07ee12b4093814304f614b4069865d01fa01dc07889c1038e0acc0374033803e0054386801b000a266400783e70a2e146401680291672330468a807b133a009c6d08d91016218540388b2904922f140da8b3f014a35446948b97186e0f6437882471766339c079839b018631142ab8e4918d22aa409b839d125231cc68c815b02c2055c143402d802a007c386807b133e00b4013c0910012009a017c30f05ca080a016cd8f133a006c0028615133201c45948249178a398461b8b3f172e005400f870d133e2ff402281b500be2f04622801d079a368c00783e70a32029403d89231aa234a40fa89db1672345466085f9073a045c634802f001200d4016402f80ae033c217819f0066293c6088001011217645758bb3029a0cf41c0818d005d00ce6c7899d0c2a2cfc1f380a5165230dc1ec86f1048e2ecc6738bdb0c320da427181d6805f062455b402d8cc2068c581401f9aa201ec00a800f172e266400d8005178a30dc66b89db0e72212c59c8d15003e2c740d888f70e3a2cfc48b8483036e00b44b9896d145e2594338805306520efc0668c7d16521edc16b8aeb1982243c54a802f0036266437584870e3a23dc060884b0e72133405e80db149e0b2c56583d90b4a16f431686dd182a1c8c01f8ac6805f364401786470402083c1db85a5068a186a017ccc10e72212c38e89170f021dfc58e8b3f02d623dc0d88cd71a5230dc1ec87890d662ecc14980bb01e6253c7248c45076e31a427385a5118e24a44558c73038500b600d80051332007c58e8b3f09061ce4425871d122e1bac24388f7018206c459c8d1513b6335c6a88d29002a003c5cb8bc5186e01c41f38583165202c41248e61152a00a44ce8329077e016c00a801b1332007c06087390b0600a44ce83bf08220ca400783e701620294038884b0e3a245c3c286eb09222c74011828501ea03c40168647006625ec48280fd005e010403782e102f60d4a016c01b186e00145e28999003e2c7459f816b00e22ca473084830e72212c38e89170efa005406085830052008c6af80eb188a26744998d9119ae276c1248a95001e0f9c058878103622ce468a8d511a520f6462786bb017604dc724820718d233045fe8c110059016e6d0805b0c82304402a8b511cb60274622874d005633040f481ab1b8a026c0b88cbf14e9016e1f380a50e72212c38e89170efe23dc06081b107b2313c12386bb0526339c4a7805b16a2169c30d88ab068a269425082ca80b723dc00c83b7134a365a029c73910961c7448b877f11ee03040d8899d099a036c5a882cb131232fc2cc87530e9a0a4c49f823c803f266400d8b391a2a276c66b8d511a5200540078005178a30dc4cf8da308420ccc00f897312da28bc4b2896b04022ff432381d30a820f643c482470d721acc0068b2900be2f040468c451b9e)) (q (ReplayFast.packedGroup 6 0x24cc01c403f9a2a34a408540118e72004201ec05908ce35da00ac843002900e655481bb000d00a64cc8029009d00de00d800d030500d6006801b03b1000600080208047003400d8d9d1345001e0118007028900ce00d8c4e8063006c05f89a2805f00345ff89a2805b006c61c89a280532dd44cc40238046058200dc01b0041009e5fe8993000a2f140dc402597fa264c0028bc50a81008e00382f48007000c4d1401f81fe268a00cc0391345005e4e389a2802b23044d140118a76268a007c9691345001e01080011325000e0498bc5186e001c0d98b3f0dae000a006c0010041002e4cc835913b6023a004c7b3134500160028020800f038c5e28a690099000e02c8d77165223cc59f4001932a2684003800313321904000898f0a220772001c0090652006c00386410c8a191c0018001131e14444cc899b1a2a002c4b9810680171b5c63e87230402002c3db8427133e368401240099332000400380090c82263c28881dc8013006c00386410002263c2888999001225cc08340098002263c427899b1332267400386410c8619143238511000a08044cf80670b9e0e14261848904e223dc4e980b8800f001c3cd8de0800f006c000898f0dae14443c48991000626644cd800706520024005897308da332423f400b9616059c064400986521b5c004812b0c79001e00d8999133a266c00280010006263c36b85110f12264439c89f309aa001c005897300ae267c47b80290e3a173c6e3400b8a2211b4664806c800f25b401a87fe800700044cc8003131e1ce40c7400380160ca4000898f10aa266439c8511000a266c20880030c8e1914042899f1cae06bc4b98c548007266c00d80050002263c36b85110f1226440fa800b13e621544cc873913b6335c59e848308aa2f1461b8d29010a13544cf8da300aa118c6228a95001e24cc21086d70a221e244c883bf1336104468a832913b6029c66b8367000625cc4b6896b1ce6101416c82d7001a354457582070766330408583c70796001c0b8400f9b22271c00789730bba1ec43ff400f9336354468a801e80172664000898f00161ce40c7400b933600044c7801b000a123c42a89990e72144436b8085133e1084199800b0c8e191451f8723154a0a543d887d48017335c4cc89db003600140008b3d0906115461b898f0a22118c54a8bc500aa3114042899f1b46266c36b89f309aa34a44ce83671b1e30343c48bb31aee000c4b9896d12d608041fe8bfd001a33046a8811c800714442368cc900d90006000899b13322ce2000c84b003600145e28999001617342e785d1001e01ec00a870d124600444ce803708fe2cfc0b58027133e027c1df84110b822ecc5a88d511a522e5c61b8a6d014a140c28b86870b962ca442d817300021c640798249026e1d44031801907ee1764622801d106e04cc25681291a2a2ff413d80c71982125c566839d000601cc17182eb0216067c69e813c8023212c4cc87390036001400585cd1332173c5a88bc5186e051c00b801b000a002c2e08bb3178a26642e685cf16a21d4441e8b2900b220dc03d8015001e1c344918011017a172c5368973198230dc0a381b7121e17442c88057006e363c03384b31aa2155c6d088491a5223dc38e8dad1596008c0068bfd0239008e38e88f70e4601f436e85f70171005e02a8c4480230054007800b0b9a173c5a885d11332267c008805712e611fc425899f079a108403d870d124617342e8899914da029428185170d0e172c42d81730002176409f8125067a236c0a4890501fa0d440c382b701050046386807b133e009c1e68421124607d44cc801b001225b46ce89350116076c65781a902260ecc39c8883029a04fc0928131031605fc0c3838111b605245c982b90556145c03784c90a8e125a007c01b000a002c2e08bb30b9a173c5a885d11aa234a400a81f5172e26645e28c3719ae276c39c884b16720c4c0a387511a2a14fc0db883b107a2ca40078b1d03621bac38e8b3f0922178c243891701e62f643c087850e9a19c4622809700d63304273809516d2042c6b1816f1a6231cc2fd802f002210bc00b8007018607146fa4011933a0efc20883291b2231f41d982d702822f5469e80c305ba0b6c02084ad17b9003e4cc801b000a002c2e685cf16a21ce44258751107a2ca45e281470a7e2ce468a83130b822ecc6a88d29002a30dc4cf8da30666008c6d1801b000a002c2e08bb3178a26642e685cf16a21ce44258751107a2ca40a3853f1672345414a831313b6335c6a88d29002a2e5c61b800f002225cc2ee847f04921a1c2e58b3f152a1c5462d80f3122e31143c184e71982042c678802d1652006c0028bc5186e29d40618599156a084c5fe866510fe0342016c92918e617ec0328061026e05c2008c01b1332001400585cd0e72003c4cf83330842368c2e78b5110961d4441e8bc5028e06dc29f8b391a2a0c4c4ed8cd70b8235446948015186e080466081d3001a243c5b48a951782358c6228d31040e33c419f810b18e617ec0168da31332276c69e8d3f1756205c10881011b1e331463e804900220172016c17117aa01840594023933a364401182850cba2ff45e0808d188a00b42e685cf16a2212c39c82950ba200244b6853b044e19b43438115045e1c54109891112120c6c051402d803e25cc23f8905026e01cc10380790216) (q (ReplayFast.packedGroup 4 0x1da003c021131e0efc4cf8527088619740208ce700a20d441218245062e0c541fa837502f603bc0874003801235440028023003e006c015899117621704017800b0d6e000c01b803500660064014801d02aa39240098929000d00160028992801b0034008400b801a002a001c00d000500560068014806300342c3402d801a142200bc00d002d002600680088057003413e401f8b5200360068992800729a40014019978a1792007c01b186e3304487400b801e1b64018400798e6001a000c00113362ce44cc4007908a00e2000c999000209f4081802b1b2235444cc801b000a008c594805f000216a400587390032267413e801f133e368c4998d29000d00ae00589990e72000413e85a90b060942005c00104fa064c0ca800a802b266400a8020801726642e58010800f26644ed8cd7003630dc59f845508c62a540028bc500aa31146088021131e2e5c68a800b1652398404e802b040e00fc6348aa9000e055c68c8c73125205bc6b28bfd008d007e2d489990e72007a005c9910016000413e802c8017000428889991322001400d85a9178a2ec42748a6905aa06dc29e803d01d630dc62280950d6e170466b827d0012140c09683d9006e040c01980350bca35446e786d91a2a00a46c880e71aca04440058c69007336444ce899f1b46) (ReplayFast.packedGroup 2 0x9930002267401580030a32145c0184003805600344cc400180022ce44cc400180562664006899b1342264c00f821f1a2a2ff4013800f003630dc0128005178a008c594803b178231146948003077e145c0158519006200b44cf8527014a266400b898f000226542218007002a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40008808000084080000000000000000000044010000010000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40008808000084080000000000000000000044010000010000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40008808000084080000000000000000000044010000010000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 76, 86, 90, 175, 182, 187, 207, 215, 219, 234] 0x40008808000084080000000000000000000044010000010000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j8.mp hpred)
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
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 93 ≠ false
    have hv : Q7.OrbitH7.ext p d 93 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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

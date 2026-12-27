import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0xfa1b435865) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xe7dc8250)) (leaf 0x3b05e0b015a2a85202c))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1d239c728e3)) (leaf 0x1aa2644a893)) (.fork (.fork (leaf 0xbe1642b847) (leaf 0x13783e)) (leaf 0x1de37c6788f)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0xba1540e815)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x150870))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1035ff260)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x122894)) (leaf 0x17e27c4b81f)) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x136e664ca)) (leaf 0x1c23746d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x87)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x9611421803) (leaf 0xf75e725a)) (leaf 0x1ee2fc5b837))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0xc157b2f4)) (leaf 0x1b62744d88b)) (.fork (.fork (leaf 0xc21642a849) (leaf 0x128e4a276)) (leaf 0x3d06e0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x20238440861)) (.fork (leaf 0x15a2744888d) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x10e615266)) (leaf 0x1c634c61883))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0xdd5b3364)) (leaf 0x1ca2d4528a3)) (.fork (.fork (leaf 0xe21a433865) (leaf 0x141e7c284)) (leaf 0x1ea39462865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(inc h 15 7 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 74 [73, 76, 106] (by decide))⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 23 6 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 79 [75, 95, 15] (by decide))⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(prev h 38 4 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(forced h 2 1 (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(inc h 20 3 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(prev h 4 7 (by decide))⟩,(up h 77 [78, 69, 109] (by decide))⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 34 4 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 26 7 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(prev h 12 7 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(inc h 41 5 (by decide))⟩,(up h 114 [122, 98, 50] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1101f7)) (.fork (leaf 0x1de1bc3584f) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xeedd63aa)) (leaf 0x3d05e0b51642904a034))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0xb8569236)) (leaf 0x1ae2dc4b893)) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x12163b272)) (leaf 0x1ae354698c3)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1622b41882d)) (.fork (leaf 0x14624c41803) (leaf 0x154878))) (.fork (.fork (leaf 0xba13425845) (leaf 0x10960b414)) (leaf 0x17a2d45683d))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x124898)) (leaf 0x1822844e899)) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x13be70280)) (leaf 0x1fe37c6d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x640a813024043084)) (.fork (leaf 0xf21dc39857) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x12f8ae)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0xc8589310)) (leaf 0x1ba2744a81d)) (.fork (.fork (leaf 0x1021842f85d) (leaf 0x130e5a27a)) (leaf 0x1b235c4c859)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x17e2ec4f89b)) (leaf 0x12223c46889)) (.fork (.fork (leaf 0xe615429813) (leaf 0x113e2026a)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xe2dbe37a)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0x2d03a03c0700d219824028) (leaf 0x144858)) (leaf 0x1d239c728c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(bitC h 58 1 1 (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(prev h 17 7 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(inc h 2 3 (by decide))⟩,(up h 75 [73, 91, 107] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 32 3 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 46] (by decide)),(prev h 25 4 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 39 7 (by decide))⟩,(up h 111 [109, 127, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(prev h 6 7 (by decide))⟩,(up h 78 [74, 110, 14] (by decide))⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(inc h 36 6 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(up h 72 [71, 70, 68] (by decide))⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 28 4 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(prev h 14 4 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(low h 52 [51, 56, 60, 36, 20, 116] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 116 [115, 114, 100] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1f23dc738b7)) (.fork (leaf 0xda1942682d) (leaf 0x14785e))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xeb5cf252)) (leaf 0x16e2d459833))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0xb4561234)) (leaf 0x1aa2d44a815)) (.fork (.fork (leaf 0xae14c23817) (leaf 0x1388c0)) (leaf 0x1e2344678c9)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x104a07) (leaf 0x152874))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x105e04406)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x123896)) (leaf 0x3785009f1342584701e)) (.fork (.fork (leaf 0xea1a432845) (leaf 0x1408d0)) (leaf 0x10e1dd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x6704e)) (.fork (leaf 0xfa1d439865) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xca15422843) (leaf 0xfb5ef25c)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0xc4d82302)) (leaf 0x1b62ec4f89b)) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x12ce52278)) (leaf 0x3d86f0d81ae34863096)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x17a2b44e88d)) (.fork (leaf 0x19e27c4888f) (leaf 0x2bf))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x110e1a432)) (leaf 0x1ce33c638c3))) (.fork (.fork (.fork (leaf 0x720dc19827) (leaf 0xe05b924c)) (leaf 0x1ce2dc538a3)) (.fork (.fork (leaf 0xf21a433829) (leaf 0x144e82286)) (leaf 0x3d8770e71c431853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(inc h 16 7 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(inc h 1 2 (by decide))⟩,(up h 74 [90, 106, 10] (by decide))⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(prev h 24 4 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(pinD h 10 1 (by decide))⟩,(low h 79 [80, 77, 75, 71, 111, 15] (by decide))⟩,⟨⟨(up h 50 [52, 58, 34] (by decide)),(pinD h 39 1 (by decide))⟩,(bitC h 45 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 21 4 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(prev h 5 7 (by decide))⟩,(up h 77 [79, 93, 109] (by decide))⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 35 5 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(prev h 27 5 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 19] (by decide)),(inc h 13 6 (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(inc h 42 4 (by decide))⟩,(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x110a1f)) (.fork (leaf 0xf61d439853) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x12c828)) (leaf 0x1ee2fc5c8b7))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0xbd5732e4)) (leaf 0x1b22e44c889)) (.fork (.fork (leaf 0xc21642b849) (leaf 0x125643274)) (leaf 0x10d1d3)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0xee19c2b847)) (.fork (leaf 0x11e23445883) (leaf 0x185703604))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1338b6)) (leaf 0x17e2dc4f83f))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0xdb5af24a)) (leaf 0x15629451883)) (.fork (.fork (leaf 0x1ce1dc33827) (leaf 0x13ee76282)) (leaf 0x1ce394718c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1322240c809)) (.fork (leaf 0xee19c2b837) (leaf 0x14e86c))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x1005f93f0)) (leaf 0x1f62fc5d8b3))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x121812)) (leaf 0x14227c4d897)) (.fork (.fork (leaf 0xce19431843) (leaf 0x13466127c)) (leaf 0x3e86f0db1a43284d05a)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x17a2ec5a8b3)) (leaf 0x1a228448889)) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x13683c)) (leaf 0x1a233c6588f))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1288a0)) (leaf 0x15a2ac5288d)) (.fork (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x149e8c288)) (leaf 0x1d239c54869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(prev h 3 6 (by decide))⟩,(up h 76 [68, 92, 108] (by decide))⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 33 4 (by decide))⟩,(bitC h 40 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(inc h 12 3 (by decide))⟩,(up h 81 [82, 85, 65] (by decide))⟩,⟨⟨(up h 51 [59, 19, 115] (by decide)),(inc h 40 6 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(prev h 22 7 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 79 [80, 77, 75] (by decide))⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 37 6 (by decide))⟩,(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 72 [68, 80, 104] (by decide))⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 86 [85, 82, 70] (by decide))⟩,⟨⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 43 7 (by decide))⟩,(up h 116 [115, 84, 52] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0xfa1b43582d) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0xe95cb252)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0xb255d2b8)) (leaf 0x1aa2744c895)) (.fork (.fork (leaf 0xee1642b817) (leaf 0x11b62f26e)) (leaf 0x3b8680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0xee15c1b817)) (.fork (leaf 0xfe1ec3583b) (leaf 0x1518f2))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x131832)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0xd1d9c336)) (leaf 0x3785f09f1342584701e)) (.fork (.fork (leaf 0xe619c31823) (leaf 0x137e684ce)) (leaf 0x1fa3746d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x5702e)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x160eba296))) (.fork (.fork (leaf 0x9a12422843) (leaf 0xf95eb25a)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0xc357f23c)) (leaf 0x17627c4d893)) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x13c848)) (leaf 0x1b235c69857)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x2023c440871)) (.fork (leaf 0x10e18d) (leaf 0x2b7))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x10fe18268)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0xdf5b724c)) (leaf 0x16a2b452825)) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x142e7e284)) (leaf 0x1de39c71867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(inc h 16 3 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(prev h 0 5 (by decide))⟩,(up h 74 [76, 78, 106] (by decide))⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(inc h 30 5 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(pinD h 24 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(prev h 9 5 (by decide))⟩,(low h 79 [77, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(prev h 38 6 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(filled h 22 (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(inc h 20 7 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(inc h 5 4 (by decide))⟩,(up h 77 [79, 73, 93] (by decide))⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 107 [108, 105, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 27 3 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(inc h 13 4 (by decide))⟩,(up h 82 [86, 90, 18] (by decide))⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 41 7 (by decide))⟩,(up h 115 [113, 119, 51] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1021c437851) (leaf 0x149862))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xf0dda256)) (leaf 0x2f05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0xba56d236)) (leaf 0x1422644a889)) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x12363f272)) (leaf 0x1b635469853)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x20230440841)) (.fork (leaf 0x19224444809) (leaf 0x15587a))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x10a60d418)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0xd95ab248)) (leaf 0x1c22844e891)) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x13d673282)) (leaf 0x116a2b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x12620c09803)) (.fork (leaf 0xee1cc33857) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xff5f725e)) (leaf 0x17a2ec5589b))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0xca58d240)) (leaf 0x3705e0a013a2684a01c)) (.fork (.fork (leaf 0x10218428821) (leaf 0x13365f27c)) (leaf 0x1b23544c859)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1ea3945a8a5)) (leaf 0x14224446889)) (.fork (.fork (leaf 0xba1642a815) (leaf 0x114e2226a)) (leaf 0x1b633c6588b))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0xe3dc037e)) (leaf 0x10f1ab)) (.fork (.fork (leaf 0xf61bc35863) (leaf 0x148e8a288)) (leaf 0x1e23a473869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(inc h 18 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(inc h 2 7 (by decide))⟩,(up h 76 [74, 80, 68] (by decide))⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(inc h 32 7 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(prev h 25 6 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(inc h 11 6 (by decide))⟩,(up h 80 [78, 72, 112] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 40 3 (by decide))⟩,(conC h 10 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(inc h 22 5 (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(inc h 7 4 (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(inc h 37 4 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 72 [70, 68, 80] (by decide))⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(inc h 28 6 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(prev h 14 6 (by decide))⟩,(bitC h 20 1 1 (by decide))⟩,⟨⟨(up h 53 [55, 49, 61] (by decide)),(inc h 43 5 (by decide))⟩,(up h 116 [115, 120, 52] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0xde1ac3382f) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xed5d3254)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0xb6565234)) (leaf 0x1ae27c4c897)) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x11f637270)) (leaf 0x1e234467891)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0xda19416825)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x153876))) (.fork (.fork (leaf 0xa213425845) (leaf 0x132834)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0xd5da4246)) (leaf 0x1c22844f89d)) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0x13ae6e280)) (leaf 0x1fe37c6d8d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x79072)) (.fork (leaf 0x1ea1d439855) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xca15426845) (leaf 0xfc5f13e0)) (leaf 0x1822e45b8a9))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0xc6d8623e)) (leaf 0x1b62ec4d88b)) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x13d8ca)) (leaf 0x1b235c6a899)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1ea3545a895)) (leaf 0x10d18f)) (.fork (.fork (leaf 0xae15429843) (leaf 0x111e1c436)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x12781e)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0xf21a432829) (leaf 0x145e84286)) (leaf 0x3d8770e81ce38853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(inc h 17 4 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(inc h 1 6 (by decide))⟩,(up h 75 [76, 79, 107] (by decide))⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 31 6 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(inc h 10 6 (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(inc h 39 5 (by decide))⟩,(up h 111 [109, 107, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(prev h 21 6 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(inc h 6 4 (by decide))⟩,(up h 77 [69, 93, 109] (by decide))⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,(bitC h 6 1 0 (by decide))⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(prev h 27 7 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(inc h 42 6 (by decide))⟩,(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0xf61dc39833) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x1021041e821) (leaf 0xf4de2258)) (leaf 0x17e2dc59897))) (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0xbf57723a)) (leaf 0x13e2744d81b)) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x126e46274)) (leaf 0x1ba3646a895)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1a233c2884f)) (.fork (leaf 0x19623c45883) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x10d613266)) (leaf 0x2023045f8b9))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0xdc5b1360)) (leaf 0x388590aa14c29051822)) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x1428d4)) (leaf 0x1da39471865))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282501a01c03005409004) (leaf 0xba1340e80d)) (.fork (leaf 0x1021e43b869) (leaf 0x14f86e))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1025fd260)) (leaf 0x1f62ec598ab))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0xce595242)) (leaf 0x17e2844f81f)) (.fork (.fork (leaf 0xd619431823) (leaf 0x13f84e)) (leaf 0x3786e0db1a43284d05a)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1ee39c6b8c7)) (leaf 0x1a625c49883)) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x11762744c)) (leaf 0x1be33c6588f))) (.fork (.fork (.fork (leaf 0x1760ec1981b) (leaf 0xe6dc6250)) (leaf 0x15a2944682d)) (.fork (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x14c69128a)) (leaf 0x1fe3bc738cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(inc h 19 5 (by decide))⟩,(up h 91 [89, 95, 75] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(inc h 4 3 (by decide))⟩,(up h 77 [78, 79, 13] (by decide))⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 33 7 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 26 5 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(prev h 12 5 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 114 [113, 118, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 26, 74] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 23 4 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(inc h 8 5 (by decide))⟩,(up h 79 [80, 95, 15] (by decide))⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 38 0 (by decide))⟩,(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 73 [75, 65, 105] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 29 4 (by decide))⟩,(up h 103 [101, 111, 71] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 93] (by decide)),(inc h 15 5 (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 44 5 (by decide))⟩,(up h 119 [115, 127, 103] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1f23d46a8b5)) (.fork (leaf 0xda1ac3282d) (leaf 0x14685c))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x129822)) (leaf 0x1822c4568a9))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0xb155b2b4)) (leaf 0x1aa2d44a893)) (.fork (.fork (leaf 0xee1642b847) (leaf 0x11a62d26e)) (leaf 0x3b86f0d019e3184704e)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0xbe15c0f817)) (.fork (leaf 0xfa1ec3983b) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xd214424809) (leaf 0x103e00260)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0xd159b244)) (leaf 0x17e27c4781f)) (.fork (.fork (leaf 0xd619c31823) (leaf 0x1376674cc)) (leaf 0x1ba36c6a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x4f01e)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x14b866))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xf85e925a)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x11e88c)) (leaf 0x1762744d81b)) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x129e4c276)) (leaf 0x3d06e0d81aa3484a054)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0xea1cc32863)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x2b3))) (.fork (.fork (leaf 0xc214426849) (leaf 0x134838)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x12689c)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0xd219c32849) (leaf 0x14267d284)) (leaf 0x3d0760e81ca388620a4))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(prev h 0 3 (by decide))⟩,(up h 74 [73, 90, 106] (by decide))⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(inc h 30 3 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 23 7 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(inc h 9 4 (by decide))⟩,(up h 79 [71, 95, 15] (by decide))⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(prev h 38 5 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(filled h 14 (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(inc h 20 5 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 77 [78, 93, 13] (by decide))⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 34 6 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 41 6 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x112a23)) (.fork (leaf 0x108a0f) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x12b8a6)) (leaf 0x3d05e0b816a2c84a034))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0xb956b236)) (leaf 0x16e27c4b817)) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x12263d272)) (leaf 0x1b6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0xf61cc1d833)) (.fork (leaf 0x13224444809) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x109e0c416)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0xd85a9248)) (leaf 0x1422744c821)) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x141852)) (leaf 0x1fe37c6b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0xfe1dc39867) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xfedf625e)) (leaf 0x1f22e45a839))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x120890)) (leaf 0x3705e09d1342504601c)) (.fork (.fork (leaf 0x1021842e859) (leaf 0x13e8cc)) (leaf 0x1c23646a899)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x17a2d4568a5)) (leaf 0x16224447889)) (.fork (.fork (leaf 0xe615c29813) (leaf 0x11462126a)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xe35bf37c)) (leaf 0x3543a8570ac1562884502a)) (.fork (.fork (leaf 0xf61bc3686b) (leaf 0x148689288)) (leaf 0x1d239c72869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(conC h 8 (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(pinD h 18 1 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(inc h 2 5 (by decide))⟩,(up h 75 [79, 91, 11] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 32 5 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(prev h 25 5 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(inc h 11 4 (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 40 0 (by decide))⟩,(up h 111 [107, 127, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(inc h 22 4 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(pinD h 7 1 (by decide))⟩,(low h 78 [77, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 72 [71, 68, 88] (by decide))⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 28 5 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(prev h 14 5 (by decide))⟩,(low h 85 [86, 87, 81, 69, 117, 21] (by decide))⟩,⟨⟨(up h 53 [54, 55, 61] (by decide)),(inc h 43 4 (by decide))⟩,(up h 116 [115, 114, 52] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1fe3dc738d7)) (.fork (leaf 0xe21bc3582f) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x12a8a4)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0xb5563234)) (leaf 0x1ae2644b893)) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0x11e635270)) (leaf 0x1c234467891)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1422741081d)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x106e06262)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0xd4da2246)) (leaf 0x14227c4e891)) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0x13a66d280)) (leaf 0x1c237c6d8cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x6d05a)) (.fork (leaf 0xea1cc32855) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xca13424845) (leaf 0xfbdf025c)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x11f88e)) (leaf 0x1b627c4d81b)) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x12de54278)) (leaf 0x1b235c6a8c9)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x17a2d44e895)) (leaf 0x19e27c4780f)) (.fork (.fork (leaf 0x2a0340380600a213824010) (leaf 0x11161b434)) (leaf 0x1ce35c678c7))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0xe0dba24c)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x145683286)) (leaf 0x3d8740e71c431853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(inc h 1 4 (by decide))⟩,(up h 75 [76, 73, 107] (by decide))⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(inc h 31 4 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 24 6 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(inc h 10 4 (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(inc h 39 4 (by decide))⟩,(up h 111 [112, 109, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(filled h 44 (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 21 5 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 77 [79, 109, 13] (by decide))⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 35 7 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,(up h 71 [79, 103, 7] (by decide))⟩,⟨⟨(low h 40 [39, 36, 48, 56, 8, 104] (by decide)),(prev h 27 6 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(inc h 13 7 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(inc h 42 5 (by decide))⟩,(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x2023fc7b8bf)) (.fork (leaf 0xea1cc31833) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x1021041f821) (leaf 0xf3de0258)) (leaf 0x1ee2e45b897))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x11d80a)) (leaf 0x17627c4e89b)) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x125e44274)) (leaf 0x1ea35469855)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0xda1ac2684b)) (.fork (leaf 0x15623445883) (leaf 0x1568fc))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x10ce12266)) (leaf 0x1121bf))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0xdbdb035e)) (leaf 0x15629c51883)) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x13f6774ec)) (leaf 0x1d2394718a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x19222424809)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1308b0)) (leaf 0x1f62fc5d83b))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0xcd593242)) (leaf 0x17e2844f897)) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x134e6227c)) (leaf 0x3e86f0dc1b63284d05a)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1ea3946a8c5)) (leaf 0x13625c49883)) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x116e2626c)) (leaf 0x1be3446788f))) (.fork (.fork (.fork (leaf 0x1760f41d81b) (leaf 0xe65c5250)) (leaf 0x15a2ac4682d)) (.fork (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x14585a)) (leaf 0x1fa3b4728ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(inc h 19 3 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 77 [78, 79, 93] (by decide))⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 33 5 (by decide))⟩,(up h 106 [105, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(inc h 26 4 (by decide))⟩,(bitC h 30 1 2 (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(prev h 12 4 (by decide))⟩,(up h 81 [83, 85, 65] (by decide))⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 40 7 (by decide))⟩,(up h 114 [113, 116, 82] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(inc h 8 3 (by decide))⟩,(up h 79 [80, 75, 95] (by decide))⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 37 7 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 73 [75, 77, 65] (by decide))⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 29 3 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 13, 93] (by decide)),(inc h 15 4 (by decide))⟩,(up h 86 [85, 70, 22] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(pinD h 44 0 (by decide))⟩,(up h 118 [114, 126, 86] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1ea3545a875)) (.fork (leaf 0x1da1b43584d) (leaf 0x15069928c))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xea5cd252)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0xb355f2bc)) (leaf 0x1aa2d44e895)) (.fork (.fork (leaf 0xbe15c29847) (leaf 0x11c63126e)) (leaf 0x3b86f0d019e3286304e)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1f61ec3983b) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x105603262)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0xd2d9e33a)) (leaf 0x3785f0a013e2684701e)) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x1386694d0)) (leaf 0x1ba3544e85d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x5b036)) (.fork (leaf 0xf21d439865) (leaf 0x1616bb574))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x12e8ac)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0xc3d802fe)) (leaf 0x17627c4d88b)) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x12be50278)) (leaf 0x1ee35c69857)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x2023f44087d)) (.fork (leaf 0x11518d) (leaf 0x2bb))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x110619430)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0x2642c81d0360680cc11012) (leaf 0xdfdb824c)) (leaf 0x1ce2a4538a3)) (.fork (.fork (leaf 0xe21a433829) (leaf 0x1438d6)) (leaf 0x1ce38c63867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(inc h 16 5 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(prev h 0 7 (by decide))⟩,(up h 74 [78, 90, 106] (by decide))⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(inc h 30 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 61 [57, 29, 125] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 24 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(prev h 9 7 (by decide))⟩,(low h 79 [80, 77, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(prev h 38 7 (by decide))⟩,(up h 110 [106, 78, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(pinD h 21 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(prev h 5 5 (by decide))⟩,(up h 77 [79, 69, 93] (by decide))⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 35 3 (by decide))⟩,(up h 107 [105, 123, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(bitC h 5 1 4 (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(prev h 27 4 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(low h 25 [26, 27, 29, 17, 9, 89] (by decide)),(inc h 13 5 (by decide))⟩,(up h 83 [84, 81, 115] (by decide))⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 42 1 (by decide))⟩,(up h 115 [113, 99, 51] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1f636c5d87b)) (.fork (leaf 0x1021c434851) (leaf 0x159eac292))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0xf1ddc256)) (leaf 0x17e2e45b8a7))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0xbc5712e0)) (leaf 0x1722844c889)) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x13a8c4)) (leaf 0x1b635c69893)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0xda19426845)) (.fork (leaf 0x19226444809) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x10ae0e41a)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x12581a)) (leaf 0x340380600a113c26048020)) (.fork (.fork (leaf 0x1ce1a433847) (leaf 0x13de744e6)) (leaf 0x2023846e8a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x18620c21803)) (.fork (leaf 0xee1cc2b837) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0xffdf825e)) (leaf 0x1f62f45d83b))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0xcb58f240)) (leaf 0x2f05009d1342504601c)) (.fork (.fork (leaf 0xd619c32863) (leaf 0x133e6027c)) (leaf 0x1ba36c6589b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x17a2ec568ab)) (leaf 0x1a224446889)) (.fork (.fork (leaf 0xea1642a815) (leaf 0x11562326a)) (leaf 0x1a233c658c7))) (.fork (.fork (.fork (leaf 0xf20e41b819) (leaf 0xe45c1380)) (leaf 0x1622b45588d)) (.fork (.fork (leaf 0xf61bc3584b) (leaf 0x14968b288)) (leaf 0x1f23a473869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(inc h 18 6 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(prev h 3 4 (by decide))⟩,(up h 76 [80, 68, 92] (by decide))⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(prev h 25 7 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(pinD h 12 0 (by decide))⟩,(low h 80 [79, 76, 72, 96, 112, 16] (by decide))⟩,⟨⟨(up h 51 [52, 35, 115] (by decide)),(prev h 40 4 (by decide))⟩,(up h 112 [110, 128, 80] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(inc h 22 6 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(inc h 7 6 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 37 5 (by decide))⟩,(up h 109 [110, 101, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 72 [70, 68, 104] (by decide))⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(inc h 28 7 (by decide))⟩,(up h 103 [104, 101, 99] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 60] (by decide)),(prev h 14 7 (by decide))⟩,(up h 86 [85, 88, 70] (by decide))⟩,⟨⟨(up h 53 [55, 61, 37] (by decide)),(inc h 43 6 (by decide))⟩,(up h 116 [115, 124, 52] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1ee39c5b877)) (.fork (leaf 0xfe1bc3582f) (leaf 0x148860))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0xee5d5254)) (leaf 0x1722d452895))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x11b806)) (leaf 0x16e27c4b893)) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x139842)) (leaf 0x1a233c48851)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x7e0dc17827)) (.fork (leaf 0x14622c41803) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xda1442684b) (leaf 0x108e0a264)) (leaf 0x1822f45a89d))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0xd65a5348)) (leaf 0x14227c4c821)) (.fork (.fork (leaf 0x1ca19422825) (leaf 0x13b66f280)) (leaf 0x1fe37c6d8cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x610a212422843084)) (.fork (leaf 0x1ea1d432855) (leaf 0x164ec2582))) (.fork (.fork (leaf 0xae12423843) (leaf 0xfcdf23e2)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0xc758730c)) (leaf 0x1422744d895)) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0x12fe5827a)) (leaf 0x1c23646b8c9)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1ee35c5b897)) (leaf 0x11318f)) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x1358ba)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xe25bd24e)) (leaf 0x1d22e454889)) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x146685286)) (leaf 0x1e23a4738e5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(inc h 17 6 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 75 [73, 79, 91] (by decide))⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 54] (by decide)),(inc h 25 3 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(prev h 10 7 (by decide))⟩,(up h 80 [79, 76, 16] (by decide))⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(inc h 39 6 (by decide))⟩,(up h 111 [109, 103, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(prev h 21 7 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(prev h 6 5 (by decide))⟩,(up h 78 [77, 80, 74] (by decide))⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(inc h 36 4 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(bitC h 6 1 3 (by decide))⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(inc h 14 3 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(inc h 42 7 (by decide))⟩,(up h 116 [115, 114, 120] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x85)) (.fork (leaf 0xf61cc29833) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xf5de4258)) (leaf 0x17e2dc53837))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0xc05792f0)) (leaf 0x1b62744d893)) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x13b8c6)) (leaf 0x1ba3544a855)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0xea1cc2a853)) (.fork (leaf 0x15a2444688b) (leaf 0x1578fe))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x10de14266)) (leaf 0x2023045e8a1))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0xdcdb2362)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x14167b284)) (leaf 0x1ca38c52865))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0xda1341680d)) (.fork (leaf 0x1021e43a839) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xa212422809) (leaf 0x102dfe260)) (leaf 0x1f62ec5583b))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0xcf597242)) (leaf 0x17e27c4b88f)) (.fork (.fork (leaf 0xe619431843) (leaf 0x13666527e)) (leaf 0x3e86f0dc1b63486509a)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1ba36c6a8d3)) (leaf 0x13a2644a893)) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x11862926c)) (leaf 0x19e32c4784f))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xe75c7250)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0xe21b435865) (leaf 0x14ce9228a)) (leaf 0x114a27))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 19 7 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(prev h 4 5 (by decide))⟩,(up h 77 [78, 73, 109] (by decide))⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 106 [110, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 26 6 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(prev h 12 6 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 41 4 (by decide))⟩,(up h 114 [113, 82, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 23 5 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(inc h 8 7 (by decide))⟩,(up h 79 [75, 71, 95] (by decide))⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 38 3 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 74 [73, 76, 78] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 29 6 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(inc h 15 6 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(inc h 44 6 (by decide))⟩,(conC h 9 (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1f23d4728b5)) (.fork (leaf 0xda1ac3284d) (leaf 0x14d693524))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xe7dc838e)) (leaf 0x2f0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0xb0d5a2b2)) (leaf 0x16a2744a893)) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x1378be)) (leaf 0x3b86f0cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x13a2540e815)) (.fork (leaf 0xfa1ec3986b) (leaf 0x1508f0))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1035ff3fc)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xd0d9a244)) (leaf 0x1be2fc4f88f)) (.fork (.fork (leaf 0xd619c31843) (leaf 0x13766727e)) (leaf 0x1fa3746d8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x4e01c)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x9611c21803) (leaf 0xf7de825a)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x11e80c)) (leaf 0x1b62ec4e89b)) (.fork (.fork (leaf 0xf21642a849) (leaf 0x12964b276)) (leaf 0x3d06c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0xda1ac32863)) (.fork (leaf 0x15a2744680d) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x10e615428)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x12681c)) (leaf 0x16a2b4548a5)) (.fork (.fork (leaf 0xf21a433865) (leaf 0x141e7c4f6)) (leaf 0x1ca31452865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(prev h 15 7 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(prev h 0 2 (by decide))⟩,(up h 74 [73, 78, 90] (by decide))⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(pinD h 30 1 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(prev h 23 6 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(inc h 9 3 (by decide))⟩,(up h 79 [71, 95, 111] (by decide))⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 38 5 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(filled h 13 (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(inc h 20 4 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 77 [78, 93, 109] (by decide))⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 34 5 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 26 7 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(prev h 41 5 (by decide))⟩,(up h 114 [98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1111f7)) (.fork (leaf 0xde19c2782f) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x12b826)) (leaf 0x3d05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0xb8d6a236)) (leaf 0x1ae2dc4f897)) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x121e3c272)) (leaf 0x1ae35469893)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0xee1cc1b833)) (.fork (leaf 0x18628c41803) (leaf 0x1548f8))) (.fork (.fork (leaf 0xba1342580d) (leaf 0x109e0c264)) (leaf 0x17a2d44e83d))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0xd7da8248)) (leaf 0x1c22844e899)) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x13be704de)) (leaf 0x1be35c6789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0xf21dc39837) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xfe5f525e)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x120810)) (leaf 0x3705e0a013a2504601c)) (.fork (.fork (leaf 0x1021842f851) (leaf 0x13165b27a)) (leaf 0x1c23646a8c9)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1f636c5d89b)) (leaf 0x14224447889)) (.fork (.fork (leaf 0xe615c29843) (leaf 0x113e2043e)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xe35bf24e)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0x107169) (leaf 0x1448d8)) (leaf 0x1d239c728a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(bitC h 58 1 2 (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(pinD h 18 0 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(inc h 2 4 (by decide))⟩,(up h 75 [79, 91, 107] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 32 4 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 6] (by decide)),(inc h 25 5 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(inc h 11 3 (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 39 7 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(inc h 22 3 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(pinD h 7 0 (by decide))⟩,(low h 78 [80, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(inc h 36 7 (by decide))⟩,(up h 108 [106, 112, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,(up h 72 [71, 68, 80] (by decide))⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(prev h 28 4 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(inc h 14 5 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(bitC h 51 0 3 (by decide)),(pinD h 43 1 (by decide))⟩,(up h 116 [115, 114, 84] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0xfa1b42682d) (leaf 0x1478de))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x12a824)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0xb4d62234)) (leaf 0x13e2644b893)) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0x11de34270)) (leaf 0x1a233c64851)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1021f43a83d) (leaf 0x1528f4))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x106605262)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0xd45a1246)) (leaf 0x14227c4e899)) (.fork (.fork (leaf 0xea1a432825) (leaf 0x139e6c280)) (leaf 0x1c237c6d8d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x6a054)) (.fork (leaf 0xfa1d439855) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xfb5ef3dc)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x11f80e)) (leaf 0x17627c4d81b)) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x12d653278)) (leaf 0x1c23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1be33c4f88f)) (.fork (leaf 0x19e27c4788b) (leaf 0x63e))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x11161b268)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0xe05b9370)) (leaf 0x1ce2dc53827)) (.fork (.fork (leaf 0xe21a432849) (leaf 0x144e82502)) (leaf 0x3d8770e81ce31853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(inc h 1 3 (by decide))⟩,(up h 75 [76, 73, 79] (by decide))⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(inc h 31 3 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 24 5 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(inc h 10 3 (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(inc h 39 3 (by decide))⟩,(up h 111 [112, 109, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(prev h 21 4 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 77 [79, 93, 13] (by decide))⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 35 6 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(finish h)⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 27 6 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(prev h 13 6 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩,⟨⟨(up h 52 [50, 56, 36] (by decide)),(prev h 42 4 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x2023f46e8bd)) (.fork (leaf 0xf61d439833) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x12c8a8)) (leaf 0x17e2e45b837))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0xbdd742e6)) (leaf 0x13e2744d88b)) (.fork (.fork (leaf 0xc21642b819) (leaf 0x125643484)) (leaf 0x1ea3646a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0xa213c2684b)) (.fork (leaf 0x13623445883) (leaf 0x15687c))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x10c611266)) (leaf 0x37c3f8600bf16c2b84f03e))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0xdbdb024a)) (leaf 0x1c629451883)) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0x13f677282)) (leaf 0x1ce394718a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x15222414809)) (.fork (leaf 0x1ee1dc33857) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x105147) (leaf 0x130830)) (leaf 0x1f62fc5d8ab))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x121892)) (leaf 0x14227c4b88f)) (.fork (.fork (leaf 0xce19431823) (leaf 0x1346614c0)) (leaf 0x3e86e0db1a43284d05a)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x17e2ec5b8b3)) (leaf 0x12e25449883)) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1368bc)) (leaf 0x1a233c6388f))) (.fork (.fork (.fork (leaf 0x1760f41d833) (leaf 0xe5dc4250)) (leaf 0x15a2ac5282d)) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x149e8c516)) (leaf 0x1e23b4728ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 91 [92, 95, 27] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(prev h 3 7 (by decide))⟩,(up h 77 [78, 79, 69] (by decide))⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(prev h 33 4 (by decide))⟩,(up h 106 [105, 108, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(inc h 26 3 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(inc h 12 4 (by decide))⟩,(up h 81 [82, 65, 113] (by decide))⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(inc h 40 7 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(bitC h 34 0 2 (by decide)),(pinD h 23 0 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 79 [80, 75, 71] (by decide))⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(prev h 37 6 (by decide))⟩,(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 73 [74, 75, 65] (by decide))⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 93] (by decide)),(inc h 15 3 (by decide))⟩,(up h 86 [85, 82, 22] (by decide))⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(prev h 43 7 (by decide))⟩,(up h 118 [120, 114, 86] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1ea3946a8b5)) (.fork (leaf 0xda1ac2682d) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0xe9dcc252)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0xb2d5e2ba)) (leaf 0x1aa2d44c895)) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x11be3026e)) (leaf 0x378680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x4207c0e81b)) (.fork (leaf 0xf61cc3583b) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1318b2)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0xd259d338)) (leaf 0x3785f0a013e2584701e)) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x13866927e)) (leaf 0x1c23746a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x5a034)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xca12422843) (leaf 0x12e82c)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0xc357f2fc)) (leaf 0x1b627c4d893)) (.fork (.fork (leaf 0xc21742681d) (leaf 0x13c8c8)) (leaf 0x1b235c4b857)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x2023e440879)) (.fork (leaf 0x10f18d) (leaf 0x2b9))) (.fork (.fork (leaf 0xc214426811) (leaf 0x110619268)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0xdf5b736c)) (leaf 0x1ca2d452825)) (.fork (.fork (leaf 0xe21a433849) (leaf 0x142e7e4fa)) (leaf 0x1ee39c71867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(inc h 16 4 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(prev h 0 6 (by decide))⟩,(up h 74 [76, 90, 106] (by decide))⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(inc h 30 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(pinD h 24 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(prev h 9 6 (by decide))⟩,(low h 79 [80, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 38 7 (by decide))⟩,(up h 110 [112, 106, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(filled h 25 (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(pinD h 21 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(prev h 5 4 (by decide))⟩,(up h 77 [79, 73, 109] (by decide))⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 107 [108, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 27 4 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(prev h 13 4 (by decide))⟩,(up h 82 [90, 114, 18] (by decide))⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(prev h 41 7 (by decide))⟩,(up h 115 [113, 123, 51] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1021c436831) (leaf 0x1498e2))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0xf15db256)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0xbbd702de)) (leaf 0x1722644a889)) (.fork (.fork (leaf 0xf21642b855) (leaf 0x13a844)) (leaf 0x1b635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0xba15426845)) (.fork (leaf 0x15226444809) (leaf 0x1558fa))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x10ae0e264)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0xd9dac248)) (leaf 0x14227448821)) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x13de74282)) (leaf 0x2023846e8d1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x14620c11803)) (.fork (leaf 0xee1cc33837) (leaf 0x168eca592))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xff5f73ec)) (leaf 0x1f62f45d8ab))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0xcad8e240)) (leaf 0x3705009d1342504601c)) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x13365f4bc)) (leaf 0x1ba36c698cb)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1ee39c5b8a7)) (leaf 0x16224446889)) (.fork (.fork (leaf 0xb215422815) (leaf 0x114e22442)) (leaf 0x1b633c6584b))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0xe45c124e)) (leaf 0x1161ab)) (.fork (.fork (leaf 0xde1ac3184b) (leaf 0x148e8a512)) (leaf 0x1f23a4738c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(inc h 18 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(prev h 3 3 (by decide))⟩,(up h 76 [74, 68, 92] (by decide))⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 25 7 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(inc h 11 7 (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 40 4 (by decide))⟩,(up h 112 [110, 104, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(prev h 22 5 (by decide))⟩,(up h 93 [94, 85, 125] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(inc h 7 5 (by decide))⟩,(low h 78 [77, 80, 74, 70, 110, 14] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 37 4 (by decide))⟩,(up h 109 [110, 105, 101] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 72 [70, 68, 88] (by decide))⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(prev h 28 6 (by decide))⟩,(up h 101 [103, 109, 37] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(inc h 14 7 (by decide))⟩,(bitC h 20 1 4 (by decide))⟩,⟨⟨(up h 53 [55, 49, 37] (by decide)),(prev h 43 5 (by decide))⟩,(up h 116 [115, 124, 100] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1de1bc35867) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xeddd4254)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0xb6d66234)) (leaf 0x1ae2dc4c897)) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x11fe38270)) (leaf 0x1e234467851)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x15a29416825)) (.fork (leaf 0x12622c41803) (leaf 0x1538f6))) (.fork (.fork (leaf 0xba1442684b) (leaf 0x1328b4)) (leaf 0x1822f45a8ad))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0xd5da4346)) (leaf 0x14227c4e821)) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0x13ae6e4da)) (leaf 0x1be36c6b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x2102202402803004)) (.fork (leaf 0xfa1d432855) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x18a19426845) (leaf 0xfcdf225c)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0xc758723e)) (leaf 0x1b62ec4d81b)) (.fork (.fork (leaf 0x1be17c2b84f) (leaf 0x12f65727a)) (leaf 0x1b235c6a859)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x17e2dc4f897)) (leaf 0x11018f)) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x13583a)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x12789e)) (leaf 0x1722c454889)) (.fork (.fork (leaf 0x1d21e434865) (leaf 0x145e84506)) (leaf 0x3d8770e81ce38863066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(inc h 17 5 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(inc h 1 7 (by decide))⟩,(up h 75 [76, 91, 107] (by decide))⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 31 7 (by decide))⟩,(up h 104 [103, 120, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 46] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(prev h 10 6 (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(prev h 39 5 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(inc h 21 7 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(inc h 6 5 (by decide))⟩,(up h 77 [93, 109, 13] (by decide))⟩,⟨⟨(up h 47 [43, 39, 111] (by decide)),(inc h 36 3 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,(bitC h 6 1 1 (by decide))⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(prev h 42 6 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x5)) (.fork (leaf 0xf61cc31833) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x1021041c831) (leaf 0xf55e3258)) (leaf 0x17e2dc53897))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0xbfd782ee)) (leaf 0x1762744d893)) (.fork (.fork (leaf 0xf21642b819) (leaf 0x13b846)) (leaf 0x1ea3746a855)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0xb215c2a853)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x15787e))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x10d613424)) (leaf 0x2023045f8a1))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0xdcdb224a)) (leaf 0x16a2a4528a3)) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x140e7a284)) (leaf 0x1ea39471865))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x108115) (leaf 0x13a2340e80d)) (.fork (leaf 0x1021e43a869) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1025fd3f8)) (leaf 0x1f62ec5983b))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0xced96242)) (leaf 0x13e26c4b88f)) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x13f8ce)) (leaf 0x3e86f0dc1b63486505a)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1be36c678cb)) (leaf 0x3485909a12c25049812)) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x117e2826c)) (leaf 0x1de33c6588f))) (.fork (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0xe6dc638a)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x14c691520)) (leaf 0x1de39c6786f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(inc h 19 6 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(prev h 4 4 (by decide))⟩,(up h 77 [78, 73, 93] (by decide))⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 106 [110, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(prev h 26 5 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(inc h 12 6 (by decide))⟩,(up h 82 [81, 84, 90] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 41 3 (by decide))⟩,(up h 114 [113, 122, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 3 (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(prev h 23 4 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(inc h 8 6 (by decide))⟩,(up h 79 [77, 75, 71] (by decide))⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(pinD h 38 1 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(low h 73 [74, 75, 77, 89, 105, 9] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 29 5 (by decide))⟩,(up h 103 [101, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 29 [13, 61, 93] (by decide)),(prev h 15 5 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 44 5 (by decide))⟩,(up h 119 [115, 103, 55] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1da1b435865) (leaf 0x1468dc))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1298a2)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0xb1d5c2b6)) (leaf 0x16a2744c895)) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0x11ae2e26e)) (leaf 0x3b86f0d019e3284704e)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x13e25c0f817)) (.fork (leaf 0xfe1ec3986b) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xd216424809) (leaf 0x103e003fe)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0xd1d9c244)) (leaf 0x1be2fc4f81f)) (.fork (.fork (leaf 0xe619c31843) (leaf 0x137e6827e)) (leaf 0x1ba36c6a85d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x5602c)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xf8dea25a)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0xc2d7e23c)) (leaf 0x1b62744d81b)) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x12a64d276)) (leaf 0x3706c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0xf61cc35863)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x2b5))) (.fork (.fork (leaf 0xe214426849) (leaf 0x1348b8)) (leaf 0x1ca31461845))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0xdedb624c)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0xd219c32829) (leaf 0x14267d4f8)) (leaf 0x1ee3a4738c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(prev h 0 4 (by decide))⟩,(up h 74 [76, 78, 90] (by decide))⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(inc h 30 4 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(prev h 23 7 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(inc h 9 5 (by decide))⟩,(up h 79 [95, 111, 15] (by decide))⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 38 6 (by decide))⟩,(up h 110 [109, 106, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(filled h 21 (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 20 6 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(inc h 5 3 (by decide))⟩,(up h 77 [78, 109, 13] (by decide))⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(inc h 34 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(inc h 13 3 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(prev h 41 6 (by decide))⟩,(up h 115 [116, 123, 99] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1021c437869) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xf05d9256)) (leaf 0x3d05e0b816a2c852034))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0xb9d6c236)) (leaf 0x1722644b889)) (.fork (.fork (leaf 0xc21642b855) (leaf 0x122e3e272)) (leaf 0x1b635469893)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1722dc1c837)) (.fork (leaf 0x15224444809) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x10a60d264)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0xd8daa248)) (leaf 0x1822844e891)) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x1418d2)) (leaf 0x1be33c4f85f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x11620c05803)) (.fork (leaf 0xfe1dc39857) (leaf 0x14d8ea))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xfedf63ea)) (leaf 0x17e2f45d8ab))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0xc9d8c240)) (leaf 0x3705e0a013a2684601c)) (.fork (.fork (leaf 0x1021842e851) (leaf 0x132e5e27c)) (leaf 0x1b235464859)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1da394568a5)) (leaf 0x1a224447889)) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x114621440)) (leaf 0x1b633c658c3))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0xe3dc024e)) (leaf 0x10d1ab)) (.fork (.fork (leaf 0xf61b43584b) (leaf 0x148689510)) (leaf 0x1e23a4738c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(inc h 18 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(inc h 2 6 (by decide))⟩,(up h 76 [75, 68, 92] (by decide))⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 32 6 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 25 6 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(inc h 11 5 (by decide))⟩,(up h 80 [78, 72, 96] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 40 1 (by decide))⟩,(up h 111 [103, 79, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(prev h 22 4 (by decide))⟩,(up h 93 [94, 95, 85] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(inc h 7 3 (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(inc h 37 3 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 72 [71, 68, 104] (by decide))⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(prev h 28 5 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(inc h 14 6 (by decide))⟩,(bitC h 20 1 0 (by decide))⟩,⟨⟨(up h 53 [54, 61, 37] (by decide)),(prev h 43 4 (by decide))⟩,(up h 116 [115, 120, 100] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1fe3dc738b7)) (.fork (leaf 0xde1ac3384f) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0xecdd2254)) (leaf 0x1762d459833))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0xb5d64234)) (leaf 0x16e27c4c897)) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0x11ee36270)) (leaf 0x1c234467851)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x14227c1081f)) (.fork (leaf 0x1021fc3d86f) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0x107607262)) (leaf 0x17a2ec5a83d))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0xd55a3246)) (leaf 0x1822844f89d)) (.fork (.fork (leaf 0xea19422825) (leaf 0x13a66d4d8)) (leaf 0x1be36c6b8cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x73066)) (.fork (leaf 0x1ea1d439865) (leaf 0x14c868))) (.fork (.fork (leaf 0xca15424845) (leaf 0xfbdf03de)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0xc658523e)) (leaf 0x1b62ec4d893)) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0x13d84a)) (leaf 0x1f23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1ba3544e895)) (leaf 0x31c2b84f09011e2284300e)) (.fork (.fork (leaf 0x106151) (leaf 0x111e1c268)) (leaf 0x1ce33c63847))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0xe0dba372)) (leaf 0x1722a452889)) (.fork (.fork (leaf 0xf21a432849) (leaf 0x145683504)) (leaf 0x3b8740e71c431853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(inc h 17 3 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(inc h 1 5 (by decide))⟩,(up h 75 [76, 79, 91] (by decide))⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(inc h 31 5 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(inc h 24 7 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(inc h 10 5 (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩,⟨⟨(up h 50 [58, 34, 18] (by decide)),(prev h 39 4 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(prev h 21 5 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(inc h 6 3 (by decide))⟩,(up h 77 [73, 93, 109] (by decide))⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(low h 71 [72, 69, 67, 79, 87, 7] (by decide))⟩,⟨⟨(bitC h 39 0 2 (by decide)),(inc h 27 7 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(prev h 13 7 (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(prev h 42 5 (by decide))⟩,(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x2023fc6f8bf)) (.fork (leaf 0xf61dc39853) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x1021041e839) (leaf 0xf45e1258)) (leaf 0x1722dc4b837))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x11d88a)) (leaf 0x1b627c4e89b)) (.fork (.fork (leaf 0xf21642b849) (leaf 0x126645274)) (leaf 0x1aa34c4a855)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0xde1ac2784b)) (.fork (leaf 0x15623c45883) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x10ce12422)) (leaf 0x1161bf))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0xdc5b124a)) (leaf 0x1c62ac51883)) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x142854)) (leaf 0x1da394718a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x7a0b40e80d)) (.fork (leaf 0x106a0b) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xa212423809) (leaf 0x101dfc260)) (leaf 0x1762cc5589b))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0xcdd94242)) (leaf 0x17e2844f88f)) (.fork (.fork (leaf 0xd619431843) (leaf 0x134e624c2)) (leaf 0x3e86f0dc1b63484d05a)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1de39c678c7)) (leaf 0x16625c49883)) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x11762726c)) (leaf 0x19e32c6388f))) (.fork (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0xe65c5388)) (leaf 0x1da2b45582d)) (.fork (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x14be9028a)) (leaf 0x1e23bc738cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(inc h 19 4 (by decide))⟩,(up h 91 [92, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 77 [78, 79, 109] (by decide))⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 33 6 (by decide))⟩,(up h 106 [105, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(prev h 26 4 (by decide))⟩,(bitC h 30 1 4 (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(inc h 12 5 (by decide))⟩,(up h 81 [85, 65, 113] (by decide))⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 114 [113, 118, 82] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 23 3 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(inc h 8 4 (by decide))⟩,(up h 79 [80, 71, 95] (by decide))⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(prev h 37 7 (by decide))⟩,(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 73 [75, 65, 89] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 29 4 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 93] (by decide)),(prev h 15 4 (by decide))⟩,(up h 86 [85, 118, 22] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 44 4 (by decide))⟩,(up h 119 [120, 115, 103] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1f23dc738d7)) (.fork (leaf 0xfa1b43282d) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0xeadce252)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x11a804)) (leaf 0x16a2744a815)) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0x138840)) (leaf 0x1c2344678c9)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1f61ec3583b) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0xd613425843) (leaf 0x105e04262)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x123816)) (leaf 0x3785f0a013e2684b01e)) (.fork (.fork (leaf 0x1ca19431825) (leaf 0x140850)) (leaf 0x3b83f0700dd1a83304e05c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x5d03a)) (.fork (leaf 0xf21d439855) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xca13422843) (leaf 0xfadee25c)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0xc4581300)) (leaf 0x1b627c4d88b)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x12c651278)) (leaf 0x1ee35c4b857)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x2023fc4087f)) (.fork (leaf 0x19e2444788b) (leaf 0x2bd))) (.fork (.fork (leaf 0xe214426811) (leaf 0x110e1a268)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0x103133) (leaf 0xdfdb836e)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0xf21a433849) (leaf 0x144681286)) (leaf 0x1ce38c53867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(inc h 16 6 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 74 [78, 90, 10] (by decide))⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 24 4 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(pinD h 10 0 (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(pinD h 39 0 (by decide))⟩,(low h 110 [112, 106, 102, 126, 78, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(inc h 21 3 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(prev h 5 6 (by decide))⟩,(up h 77 [79, 69, 109] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 35 4 (by decide))⟩,(up h 107 [123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(inc h 27 5 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 1 (by decide)),(prev h 13 5 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(inc h 42 3 (by decide))⟩,(up h 115 [113, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x10ea1b)) (.fork (leaf 0xee1d439853) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xf25dd256)) (leaf 0x17e2e45b897))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0xbcd722e2)) (leaf 0x1b22844c889)) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x124e42274)) (leaf 0x3a43c86b0d41a630849052)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0xea1942a845)) (.fork (leaf 0x1922a444809) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x133836)) (leaf 0x17e2ec4f83f))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x12589a)) (leaf 0x1141a1)) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x13e675282)) (leaf 0x3846f0dc1b034050060))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x12222408809)) (.fork (leaf 0xfe1dc2b837) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0xffdf83ee)) (leaf 0x17e2ec5989b))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0xcbd9031e)) (leaf 0x3705e0a013a2684a08c)) (.fork (.fork (leaf 0xe619c32863) (leaf 0x133e604be)) (leaf 0x1f637c6d8d3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1722dc5a8b3)) (leaf 0x16228448889)) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x115623444)) (leaf 0x1de344678cb))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x128820)) (leaf 0x1622b45582d)) (.fork (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x14968b514)) (leaf 0x1d239c64869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 57 [58, 59, 41] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(inc h 18 7 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(prev h 3 5 (by decide))⟩,(up h 76 [80, 68, 108] (by decide))⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 33 3 (by decide))⟩,(low h 105 [106, 107, 97, 121, 73, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(pinD h 12 1 (by decide))⟩,(bitC h 15 1 3 (by decide))⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(inc h 40 5 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(prev h 22 6 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(prev h 7 7 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 110] (by decide))⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(prev h 37 5 (by decide))⟩,(up h 109 [111, 105, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 72 [68, 80, 88] (by decide))⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(prev h 28 7 (by decide))⟩,(up h 103 [104, 101, 119] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 86 [85, 88, 22] (by decide))⟩,⟨⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(prev h 43 6 (by decide))⟩,(up h 116 [115, 100, 52] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x3ec3f87c0f71e43585b076)) (.fork (leaf 0xde1ac2782f) (leaf 0x1488e0))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0xee5d53a8)) (leaf 0x3d05e0b816a2904a034))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0xb7d68236)) (leaf 0x1ae27c4b893)) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x1398c2)) (leaf 0x1b635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0xde19c17827)) (.fork (leaf 0x18622c41803) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xa21342580d) (leaf 0x10960b264)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x124818)) (leaf 0x14227c48821)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x13b66f4dc)) (leaf 0x1be36c6789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x2402803004003004)) (.fork (leaf 0xf21dc39867) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xce12423843) (leaf 0x12f82e)) (leaf 0x1822e45a839))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0xc7d8830e)) (leaf 0x1ba2844e81d)) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0x13065927a)) (leaf 0x1b235c64859)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1ba36c4e89b)) (leaf 0x11518f)) (.fork (.fork (leaf 0xe615429843) (leaf 0x11361f26a)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xe2dbe24e)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x146685508)) (leaf 0x1f23a4738e5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(low h 123 [124, 121, 127, 107, 91, 59] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(prev h 17 6 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(inc h 2 2 (by decide))⟩,(up h 75 [73, 79, 107] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 6] (by decide)),(inc h 25 4 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 80 [79, 72, 16] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 39 6 (by decide))⟩,(up h 111 [109, 103, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(prev h 6 6 (by decide))⟩,(up h 78 [80, 110, 14] (by decide))⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(inc h 36 5 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,(bitC h 6 1 4 (by decide))⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 28 3 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(inc h 14 4 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(prev h 42 7 (by decide))⟩,(up h 116 [115, 114, 124] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x7)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x12d82a)) (leaf 0x17e2dc4b837))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0xc0d7a2f2)) (leaf 0x1762744d88b)) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x128649276)) (leaf 0x3d06e0d81aa3104a054)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0xee1cc2b853)) (.fork (leaf 0x15a2744688b) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x10de14426)) (leaf 0x1a631c61883))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0xdd5b324a)) (leaf 0x1ca2b4528a3)) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x14167b4f4)) (leaf 0x1ea3a472865))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1021e434839) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xb212422809) (leaf 0x102dfe3fa)) (leaf 0x1f62ec4d83b))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x122814)) (leaf 0x13e25c4781f)) (.fork (.fork (leaf 0xe619431823) (leaf 0x136e6627e)) (leaf 0x1c23746d8d5)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1be36c6b8d3)) (leaf 0x16a2644a893)) (.fork (.fork (leaf 0x1ae1642b853) (leaf 0x118e2a26c)) (leaf 0x1be33c6388f))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xe75c738c)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0xe21b43582d) (leaf 0x14ce92522)) (leaf 0x2023c4778d1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(forced h 2 0 (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(prev h 4 6 (by decide))⟩,(up h 77 [78, 69, 93] (by decide))⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 34 3 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(prev h 26 6 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(inc h 12 7 (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 41 4 (by decide))⟩,(up h 114 [116, 122, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(prev h 23 5 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 79 [75, 71, 15] (by decide))⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 38 4 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 74 [73, 76, 90] (by decide))⟩,⟨⟨(up h 43 [44, 41, 107] (by decide)),(inc h 29 7 (by decide))⟩,(up h 103 [99, 111, 71] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(prev h 15 6 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(prev h 44 6 (by decide))⟩,(up h 120 [119, 128, 104] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x39245924e8d9c922c8a745ce491641386e70d8a3c9d13386c51d4e879c3628e2742ce1b146d3a0e70d8a349c4f389c5174e819c4e28b273fce27145539f67138a289cf7389c5134e199c32284273cce19141d39de70c8a0c9ceb38645054e739c322822738ce3d140139be71289a89cdb38944d34e6b9c4a2692734ce251345399e71889869c5738ac4bb4e659c5625d2716ce2d12d1388671689669c6f256471b8e211295398e71b89469cc3210426b4e5f907a131a72ec83d0989396e41f82709cb320ec03c4e578f0e215272ac8550ee623ec3bb4e538f2e1dc2728cdfd0a0a1c9c27d4e4f81fe2112726cb3b167a392e36b826d10a1392658e8e01163d391e50985c9142939160ca88489c8720fc71181569c83211407d8cf1020138fe038806a99f30a9c67c82ae9b2325fc4c08e1d8a1e212a70bc5250126213270cca051bfe281a713ca23144a388e424815302aa21342e988569c3f284c44d8a149c3728c47038a329c53151405e884e9c7727c44f789c3112a271271ac9d901ea276a71ece3d13d627644ed8e2f1c7a38cc71289eb1c6a26644d489bb1c7a389471889eb1c6a27b44e889d3138627144db89a71c76265a717c9ad112626ba71ac9db13b2263c44389909c7b38f471a8e25135638cc4ce8e2f131a38ac4be8e291c36387c7118e271c32385c6688ccf1219385e70b891a9c3338644944e279c4e24ca711ce231281387e70f89509c37386c4b04e299c5225ba71ace251c6638c47158e2d137e27044d689af135226644cd898f132226244bb89691c6a388470e89491296251449c8d91126d38d64ac895312aa03e471a4e3d9c4a38cc71889d513ae270c4e28e39137626a44cd8e3b930e25fc44189809c7327144e189ad111e26ba71bce37126a37ec49b4e379c3a24e271ac57b108938964cf8e05134138ce7188e2f131538c67188e331c4a388470e895b12ba25544a4894b128a24e46c789369c6738b44b54e319c5625e2717ce2f1c5a38a44b64e2f9c5625ea716c9631c062592715c9711bfa25ca714ce1b1c4a257a70dce1f1c36253a70fce231c3e24fa711ce271c4624c2713ce271c52333c666890a9c53385c48c4e279c32249a712ce1b1c42253270dce1f1c3624f270fce231c3e24ba711ce231c4a333466589089c4b385c48b4e239c322492710ce1b1c3a24ea70dce1f1c3624b270fce1f1c42332c66489069c43385c48a4e1f9c32248a70ece1b1256387470f8cc7198a240a70fce171221387670c891e9c37386c70e8cc9198e241270ece171225386e4908e19907e247270bc83b121d385600488cf0015384e00488cd0015384600488cb0015383e00488c90015383600488c10015382e00488a9001538260028875000d381e0028873000d38160028871000d380e002886f000d3806000886d000537fe000886b000537f60008869000537ee0008867000537e6420883d10c137de41f883b10bd37d641e884110b937ce41d883f10b537c641b800a9bdf20d40054ded9066002a6f5c7ff001537a63d6800a9bcf1eac0054de58dc6001a6f1c6e1000d378636f80069bbf1b740034ddd8db6001a6edc6d9000d376636080029baf1afc0014dd58d7a002a6e9c6bb0015374635c800a9b9f17740034dcd8bb6001a6e5c5d9000d37262eb80069b8f17540034dc58b6e000a6e1c5b5000537062d980029b7f16c40014dbd8a62001a6ddc52f000d36e629680069b6f14ac0034db58a52001a6d9c527000d36c627c80029b5f13dc0014dad89ea000a6d5c4f3000536a627880069b4f13bc0034da589da001a6d1c4eb000d368627480069b3f139c0034d9d89ca001a6cdc4e3000d366627080069b2f12e40014d95896e000a6c9c4b50005364625980029b1f12c40014d8d800e12bc0024d8b800e12b40024d89800e12ac0024d87800e12a40024d85800e129c0024d83800e12940024d818006128c0004d7f800612840004d7d8006127c0004d7b800612740004d798006126c0004d77892e00226bac493001135ce23f80089ae311f40044d6f88f600226b6c479001135ae21680089ad310ac0044d67885200226b2c4270011358e1b480089ac30d9c0044d5f86ca00226aec3630011356e1b080089ab30a1c0024d57850a00126aac2830009354e14080049aa309fc0024d4f84fa00126a6c27b0009352e13c80049a9309dc0024d4784ea00126a2c2450001350e12180009a8309040004d3f847e000269ec23b001134ee11c80089a7308dc0044d37846a002269ac169000934ce0b380049a6305940024d2f82c60012696c161000934ae0af80049a5305740024d2782b60012692c12f0001348e09680009a4304ac0004d1f8252000268ec0a70009346e05280049a33028c0024d178142001268ac09f0009344e04e80049a23026c0024d0f81320012686c0970009342e04a80049a1301a40004d0780ce0002682c0650001340e03180009a0301840004cff80ba001267ec05b000933ee02c800499f3015c0024cf780aa001267ac053000933ce028800499e3013c0024cef804e0002676c025000133ae0028023000d33a60028021000d339e002801f000d3396002801d000d338e002801b000d33860028019000d337e00080170005337600080150005336e00080130005336600080110005335e000800f00053356000800d0005) (ReplayFast.packedGroup 6 0x18a27ffcbe10eb62f8a7fece3706be161c07e4ffb854e353c1544ff99c1237da7fbcb031c6e2c027facad315aa2b145638ab9114e2ac27f9c64310993fc642180eb111603a27f7c5510d013fb67b087709fd7108442887fb0836215a7f4c15107753f9e157887905553f9612c82f29edb3db426a88449fc70e147f0c4191fad3f7e42a87950ee13f760cd88489fb738dc3548849108a108c0248e449fb305344244fd787ee22d41f74fd58eae1d4c4324eb99d7221627e9c25908aa0e827e8c4711f6d3f3e20f83fa9f9b20bc2644e379c6e3f3411988489f9b1abc4224e37909e0894116884d0d622112738c84f041a3cba71ac84f041a07fc71cc1cb039237ca712c5230b1138ce1a2875b10a538c61ba840307413e062118f809c7b37ec25d4e6d909618a447486249cdf17043104e19909a173c32886469c4f1c9c3928df49c9f211472788850209386e195832710c5387e42a877511fa1dc27e3cfc71c3e386c7138e79144238647378e6d1c7a38c47198e25140227bc50189ad1c7238d44d789ad13e227bc4bf8981017e15744214e35930e266c71a89af135a27c44f7898f132203cc2b888449c6b26a44cb89a7137a274471a89e69cdb39b44db8e711c762732737ce711c7639bc4e889e91c7a280a70fca3f14913f1e52e8a5b1f8e292c70f8a4c9f8f39e450e8e811d1238b651f8a469cf339e47168e2b13d23f1c73789d29c5b27fc71589e313b2276c4fe89f1112e27ba715cfc7139e273471c8fcb9cd626ca7e3ce6b1cda26e2735ce6b1f8e3f2c7158e2d1f9238da7e5cd9113093f1e7d689949f933f247e3884512a613544aa4fc990a221244aa804d12a53f1e4a98f6d12a93f165878e0b16213f0e5a48e0916953f0642a8b571ec22d627dfcfbf108a304c1af8c109f7f30447828c129f7b31c42038c729f77216464984571921399e6598e1319693ee665d8e15197939be73689bd1cde3eb471989989cdb39b47dc8d911ccd3ee67d689969b2325fc42589811b223b4c4214e4d967a393442b826f16753ede0ec884c9da30db47684fb58b8e18827d9c84908323ebc7628fb1828e06840cd4faf909206940208ec09f5b263c70b89909f5727bc4f885ab0b4a37e27d4cb89173a2e7c5c78b91170622e45bc4fa790a60b6412682fa9f4b12fc2b24fa39092065469481969f4337e47cfce051bed3e7622b84489f371c644324f9990a21c0c38684d11f2237e438888649f2f13446fc4f918e1e3e427cac62710953e4e62b83d518b13e4638a8df89f1f14cc25f84ba9f1b213442285170b1636e43244f8b8e7e214a7c4c61f10953e1e16982c91bed3e160f1884c9f07111442c4d4b8632352c18f4f8184d60ed27bfc5ff108d3df602382b89ef71ca442a4f798b2a37e27bbc2af19f20ea41d08d571a5e37da7bacd491bed3dce34986910d2e210c423803901d93dc62b588429edf053c0ec4f6d809621227b5c40506ee0e827b4c3c5078e37da6eacde91baa37b44324f67816602d46f94f65871a0e2c6f94f6387fe10244314f618dd60a5c4284f5f90a61d1447a87469d2b3a541544f5d8e82214a7adc45506ea112a7acc77710a93d5e2d385a910c93d563f187df0fba1f846fc85a11ea7168c4324f5198ae1f9462c4f4f8ece1da46fc4f4d90aa1de4471877a9dc304ec7704f4b87ee22dc1f84f49909e089c7644f4790ae098c1e28f45877a227c1db4efb85b63bea7a1c7950f3a21927a0cac503e22b1a79fcc9908ea326a79ac4171e693cf634c86829e771d843af8df89e731f9c3f588649e6f29e45474f3584d60af2799c10310893c061b78f009e630e0420c83ee9e5f07fc4274f2d87b6218a795c8491dda227c7604f298faa23dc3ec4f278b7e16e2792c3ef11860fca791cc811c1e320a790c37508913c7e5f0832f17c53c7662b8c590fde1fc46fc4f1b908a08bc0824f1985b6111270bc0911c2e211278bcbb317913c5660e8e0d183d3c2664e8f089e270e0421f4f11917a111a787c64d10993c361ba84409e171b346fc4ef39de6329a784cef319493be677c88529e0f1f7c3ee88649e0b1e9c1ad88509e0714dc2b34f0188aa112277fc7d710ad3b966ec8ee49dfb19443264efb88aa110a77cc2f7115e0be277bc849083e3b0277acc5707923162779cca11c22328a778c5d110ad3bbe42781c11db53bb60ce88489dd7215429b879f0ee93ba66dc8dc91bf1392e72588569dcf36ec6fc4ee59b8237d2771c6cf0e053b861d288af074d3b7e56281e9158d3b76100884e9db707f44274ed9877222c41dd4ed79c22120276ac44310b13b4e03b851110a53b461d083a91a5e0f146fb4ecf9092054420c8e449d5b0a447564ecd82a20ed2765c5d11be93b2610288a504013b1e0e3884c9d8b0cb41948df69d871fec760c19710913afe38388f70e153af62b488429d770e0475cc46b087d3ade3c9879910c93ad64158eb29d631d547584eb38f061dfc4324eb18eb237e2757c56d10853ab61478df29d5701cc3104ea9909a11ac04481d89d4f041c0848df69d4b20342234ea388da10fa750c43f1d3f0b941718df29d3b1c244284de190a61d046f087449d3711643104e9985c20b7c6f94e5390aa1c7c7294e978e3e1dda74ac2bf058237da67acdfd108a01ac0378df719ea33f40824e939986334a724ce4916513a467248b269d1f)) (q (ReplayFast.packedGroup 6 0x39d45ba4e4995da3922895caef1c9144a65618ad6a24f2b0456b512595862b62891ca9715553f1e7e38a86a2433f1c5424e6b93be3a0a73cce791cd626d273cc9b113953a4e6558e929cef32a47494e81995632ba744cca9195d447e88f8a6e9c5b447c5364fc7a23e3f1c5384e859d0a295288fd11f1c5a3a247408e771cf2287a88fce8514b144767428a569d2732b47494ef3993e3bca7ddcc8f1f75446e6468fbaa027322c8094f2398de3c8a88ccc6d1e45398e6358e629f7f31a47314e21981e3882732cc0d1cc93c566058f151f7e305a78acf151845445e5e791159776444e5d4911197263fde5be8e4d9f822d9a73acb391ce939f659b8e7c9cff2cd473f4fc396623a1a7e0ce8b1f823f0c5978e4d167d3f0e7e18b4c9f833f045ad4e4995fe3922748cafd1d213a3e57d8e8e9f8b2bdc7464e8ba21e3a2c7e28af51fee2c127e2cfc51625443e56f910d9592442e5599109953a441e546910594ee39ce5318e7b9f92293a741c9f51f593f267de8fc91d0639ec50b89f31ce53f2651f8a409f7b2774733c9b1138d39a64a28e689f73250c7344e939d263ee47338cb89f733ee46604e939d263ef47338cb69f7b3ee465f4f239e4631fc7de8c769e473c8c6434e639cc631f47de8c749cc73c8c6424e219c423efc60d4e219e2a309a732ce651f7e3062732cf15184936466c88fbf1829364678a8c209ceb39d46c88e4d168d36467e18b549ceb3f045b14e7d9cfa39d47268b449ceb3f0c5a94e7d9f822d8273fce7f1cfa39345a14e7d9f862d4273fcfc116bd3a1e7438e7f1c9a2d0273fcfc3169d3a1e7e08b5c9c9339247438ff716193a1e7e28b1a9d233a447438ff716153a1e7e28b189d1f3a3c7438ff716113a1e7e28b169d1b3a347438ff7160d3a1e7e28b149d0b3a147438e77143639fa742ca3f14893eb67d68e851cfa39d450c4fad947e290a734ce691f5a36447328e211cc63f22881c5cb10954406261803b108543fe63c8feb18f543f66038c0521fa30141a88c06a1fb395c4294f059e0a0d7c4224f9b8c9e214432986550ca23e643668df909a21c1c7c88f9a9eeb38041578cf91eea091a87dccf7021233f408b88430552395c2b44ea190b211a475050f990b211b475050f79bfe052c09850f59c021b9c36886c2a1e737f428084faa1e3215c318862d0fa143be6ff8373026e04c2876cdfd015602240354f2190b211547904efb90b20b6c22a8efb114a1122875cefb10b13e3e6fd8f8e9e4f37fc7934f559bfa02340354ee1878e3b827abc7dd0fbe3d5c7aa50e99c02093c1b882469c1b38343b287aea1cf37fc0a68130a1cb38dc3594ec790b2206c40c8ec7087d438e42c82e71d453aee75d8858a1c30c7c4588320a1bf155c30a8e50a1bb0c8c442831ca1b7210c2b388d71d5d4366425862911b2189a86bc8590892229422150d59c0a02a2869c44710b1434621f8858a19f112442c50cd876a215a865c64b10994326323884ca18f189442550c58c46212a861c62910954306324884ca17f191442650bd8c06211a85dc2f310a542e670086c29c1f383c40050b78fa6215a85ac7db10ad42ce3ea8856a163384441350af9c121b92856c7d110ad42ae3ec8856a1531c0c4284e139c261252853c0ef108542962b28842a147158c42150a18ace210a84fc687109d4276341884ea1371d1c42950998e86214a84bce01048d42563a28852a12738343d74ebf9d7e2142848c70d10a1423e3858850a11b1c14428508b8e0e2142844c77b10a9421e3b98854a10b1dd442a50839bfe04c2840c2f110a541fe17a8852a0fb0bdc429507b85f6214a83cce0d06d541de17c8852a0eb381c2ef50739bfa01aa838c0e9108541be0758842a0db03b4421506b81e2210a834cdfb0051419e0cc8848a0cb1de442a50639c120a22830c3bb10ad417e0c18846a0bb05f4423505b9c06017a82cc17f108d415e0c08846a0ab37fc2dc505383ba2132828c1df1099413e0ed884c9c17382c11e504d83c22132825c77110a9412615d8850a08f17ec42350458c02211a821c5fd108d410615c88509c2b385441c503f8d12213a81ec621109540ee07e8844a07303ec42250378882216281ac203109d3b26764884ea067163c42250319bfa13ea817c589108940b62c88844a0571a2c42750278b1a21127e5c685109d40a6340884ea0230f2c1e788629cef39dc80889f913f627c44f78e3b205240444fc8e3b13de27c44fd859b108a276c4ef89c91f9626b471489aea053210c087884513b2277c4e48fcb1c5f26b44d78e2b8aaa2152808d0111c56276c4ec8e2f1c5627648149011204e3f2c4e589b11cd23eb46c88e651c423f24731894310f62512814ce2b13b2404442189c51392409c7e54e2f938627247178fcaa04f26b405889ae9e772f8479d8be2a04b05ec423502390aa1e142a18e54a0430a4c14a8df29f03215c238885702a23e0280fc8430d26143475e4fed90aa0fdc1fa882d1fd94076424814503423bb280dc845045e011407d501986f237ca80bce150912126280ac10110893f267e489569c5738ac4f14fbb9f76325a809cfbb1929404671589e49b2336444c14fad9f5a264a807c1a91091403601b8cff0551402e426808f045e3eda804c84b0a16401e42586530c4940165c782c31721400e5628657158d400642586510b86) (ReplayFast.packedGroup 6 0x4a26308884aa51f1a4442551219cd244849478a5f1f724a247e3528f9c5a3f1a7dcd2351495391e614837b185539a65098a151cd2391c4254e69827a211a946d28d1cd244047dc528d908e3ee401e8e68a51732c474952899d0a447a943c54b0a3a40c2765c85704d6105c8664f0190b211a47804d5b86920d4c4315199834246626afcd5f1ab60c7a7c6c845109a145c7c68ff309a63b2a8fdc84f015e47ea77ccef9238a37da942ce170a460c72941cf050f360c8a940c2630652437293fc9f1021e27ba6eecddd215549f62a5854f1be94306860884ca4f7011c93cc02d20d149de8198d9b205d49d62868f5ca4e749b446a91aea4e300ac01f9068a4df10641fd51af909619448d7526d909619442e28f949b9340f46e490c6a4d7099c84b526986a21e3442950a3806241a26d4cda91b4a428a933cf691db14996040920c9bbb37748565263880a0fc2930c2271089497e866906104c634cc6fb5205975e2f1c5ec9204a4bb01fc906525b87fa218a92cc84f04423b6a92bcc51229e47fc92acc5f18c23bd46228c4aa4a70b4c15252519896316a927ca73036a29d2926c857028e0f1c76c524b9c46432a924cac50cb62b1a923ca612225491642586530a163eb2921c84b0d36193c86c524188b6384a91fcbc117aa2fa27d6c84b218a23948634e3b8a3a3fca73cce791c763eb291ec39520c148ee03a9182a4732db45c1523794e6181c53a4f8f89a63e3a77cc85300ea0cb477c523594e606a453a523397c20cfc5f15231908e37dc8c1922f8066417a916c845011e40e2915ca9b154548a608488449b6f2b1432e8ac69e9f2f847a78be29b7b36f46db9094a44f09a4866522581064352911c5bd1be948867008df2a3fb0f0c8fe521f8422082c431521d9d4e41b2902d14122e2450c5fe91451cca4812908c64f2421472642686512391486e769850d20dd48664f889ef023e048c6fb4dcb9b963e52909d2131089485e6fc8eb1242b1b2c3a85213844e40e2908c65510c9483e5ec8beca41b01b4839520b9656096c5965209909e089c76d4eef84463bba6b2cd6510c5481e36590909b47410c6d19044a40b452461891ff240730f4900cc4f18bd38ce7198df6a3ff44647df8ef320263a247848e76a3f747ec42751fd8782218a8fdc20d1e9147e63298df8a3ef088c42251f595462ae28f9c41907dd4306329851b218147c628190309b8f373c6e390caa3df10147a551ed908a164c28c9032a3d7147c81851e99086143434f90a4a3cf141486251e5909a11c40a8900aa3c7203422e8852a3c336a46d290a0a3bf40f46db8f94a3bb1c6c38b8864a35746ac42651db83a6075c72251d9a1a211b442651d78d2246ec34651d59fd60fca8e9c7810f123c1a8e8cfeb083e42a28e7cd191a2a41aa87ac6c721e947362058039054d472e829889d20a147262e790caa38f06847d0505f908e417444c905ea38b214c12b832920f5470e1bd83f0a383049c0928862a37f40a4476909e9e533ca442b51bd9e6221228ddc5e30bc237d28dcc37306e237ca8dbc14d210546d615488ad055946ce6d98db920653c9e2f08f26a363210c28485931d793bf642685cf1df946be2e290c4a35b1ec43d98df4a357145c32991a99e1e23ac860519f8f62467a8d3c1ab03623b128d2c1bf21ed468e3f087e31bf143ce28990f29c3b387442151a19c6e088484f4f85909a41344448f84a33f1b1487a501986ee40628cec21b0462218a8cdc24d212d3c067808858a33304ec82b5197a13a1a340e086a91099465642c846d21a2464e0e381c51be546460189180a31f1a9c347909ea31b06840d28ec4a317083410b909ea313093c6f9813706fe07148c3c14b210546161c483871be5460e0d081a51bed460612c8411054d45fe110820d040d3d167a28856a2fb211c01b81a520b145ee0179068a2f3152481851778d9e42e28bac78706a2214a8b9c7870f0a210c20580390551375e6ec8dd7215945c65f68bef1e3e2f545db8bc0a2df100c14683f4a2db30dc626516b986e31226c8cc2d181236428b4cbe517ed44468888bd6a2cf2ef45eb5165977a2f428b1cb9517553f067e08b7ea2c32da45bf4fc396d22e127e2cfc51f85457e5658ae0a2bb2b2c5735107a20a2ad2887ca9f15693a2e54f8aba9ce739cc5474fc99f9229aa743ca5114d53a367e48a64a22729445325117a22a445c5f35115a22244545e95111a222444c5df51119fee44445d64ff79c9a3fdc5cb4e4d9f8239345c04fc19f823a347438e8b16653f067e08b6a9d1b4434746910f15f14436885910d15c5442e884910b159944268829109156d44168829107154144167399105152139ce73d8e7314f539ee7e48e7b14cd38fe6fe8cdb1d3238fa7e4ce831f92294a7d0c2d30e261c741648fa0a2b71ea426651598f52137a8abc7fd09b945564128822a2a720c441051519062136a7ddc82f0f21399e21283e29f7b11dc1394e6b8922056273cce791cd53eb673c89df1f5a3ef44fb4e839cf23a0c73389e09e473c8c7dd511b9e46446a88cd1192235453e62a8c64a29b314c632514b98aa318a8a4cc5318c5451e6198c42a28b30cc6205143980238828a0cbdf17e544fe5ee8bf2a27b2f7c5f8513b97ba2fc289ccbb3179544de5da8bc8a26b2e2c5d05133971a2e82898cb8b174544be5c68ba2a25b))) (q (q (ReplayFast.packedGroup 6 0x213a8cfc725233d39667698e589d0f447474353b190aa1e1429b8f58a723183c9c84f579e0e3d5c34e8ebca5234a4442653af9ace218a9d6c383070a37ca9d5c8591eca40da9d4c859091640da9d3cf65212d4e962de903ca7470e0442b4edd90aa41947a68edd0a8e02dc42153a19d5a4e7e20183f0a73b2ff4732539b8826384a9ccd101097e41aa9cbc5c120a94e562dd865121854e4e1be837f1be54d76425935d20794e462828fda9d2f21543c28e969c5302e405d8df29c5738ac7148842a71f46ec92b538d908a405443f8f32a717450c8a25279815a49e29c4d37126e6218a9c3ce7b1ce63cdc91a8a5e9edb3db442453858f0a3d629c1cbe927034b0c5fc8f14a6ff1a649bb5319a63221529bec1130b3621128e5d1cb10994dee4218ebd11a23dc29bccce919ce27c44f792190226210c9558844a6cf21549b490870f0a4d9a9bbcfcb11e642729bacef51e3a215a9b9cb8f05a22e429b8cb91059a2e3a9b7cb8f11722e428b4d1691b214db661d9294a6d31ca49b4536b9c3e4da616d8852a6cf0b6c429536590b240dc45f90d2a40f21443cb9206a6c71234427882d10a940be422879f205d4d8608785a51085478e8f1884aa59f4b3c2a389af1cf2276c4ec92ab015e270c74152cf9086271471589af259d4d7e29e85030c1e3f6a853d0a710854d764778f88a6b7215416d88530e52408a9accd551bed4d5e4268aaf20064d5655c8acea6a7210c4e292cea6a33efc901d2c124054a5e7d492969f633ec4424534da69a21529a7c79f10894d3684488df209549d693a8852a6973d0476f8862a44b3a9c9125061a19a3534830534990961a7c80053478e561cb46fa4fdb8e5a14848184fd99fb23f6a935c2df049a0a2c935534599aa0a440179068a68700bc1535011821604348088ea6a4b7100492d4ff595aa3fd45578ab89eb70b6c2368f5aa68340d44468edaa0d337cc7b390689b6f12fc71e5249a49236dc6fc533f8f0a421a796cc5718b23e4c796533d958a4adc563533b908e083482e5339855622ac1544fe5a2ea1e147f28852a66f06ec0de8862a66b04f42e48846a0e7022c8395333815602b46f952ff87920f7442b8df70fde4bfa998c34b10c540367fd900d1bed4cbe5f68c5f17fa313c732932da58230f2995c8ab20f94ca620f916ea64f215c20c90cca64b215c20c9060a64715642ab8df4a64340e4445903aa63f213c2ac9308a63b212c09b8139108e1a4481e531b9c96437298cc6e725954c5e429907b110241fa79ec84f23763cf298acd4921b94c266be8d792612213a989c6a91fe54c46422930f811e0c7a986c5c31bf14c2e04788449c3b1a4c28690a49da73b4c70e5305908e102c98253098d2246ec84e52efa5de2122983ce03067237da982c03920493a561468e94a60705348665301808237da97fce031bf14bf612c8f76a5f71b4c85c52f9883e2142914c5430ab648a497952f79092419c43f8fdca5eb0d3c8e652f3908600d41a7906aa5e30d3c96c52ef80824bb61178e44a5d7154442252298a8615449148842a5d3211c09e9058a5cf1a4434b905c9c83023c81d52dfa5be39046a58df69c5702c47158844a5cb2de45cd8b6522c14b8e6f18df8a5c3152c8f55289a512070c42652df908a041c04290149a2741bc689906c9d4721640e08ea2a5bb0d6496dc08f06313de62c98f78a5b3096420182a6a5af4094696905ca04f211481388db20594b56085810d10c54b4e0a19082a5a30b64134919a9ab335646fb4f0d90b211547864f6d809a3db442852cf9cf23a0c93f89d8a59b0a9445a82aca103214c84088bb21754b2e3cf855120954b268ba8f052111481642481470342419a723ce071bf1495e81f902b11c6215287fd0ff24ad43f687f90fd1c8e2e7c5d88b9924093a167348a611092211c52692351d0a29a453e51ffa1fe47fa8a1d0fd2285364672390fd1b213c5687e8f14a23b39a488e4fc5a4163f1273fd20b1cfd442e734928d22162b9a73ed20b1cf944b6905912c9c5b39a471652c79cd23a127e4d28d1cd23f2288fce69223d3936734920b251a39327e0d28d1cd2482c7e051079cd24a3488351099cd24a348845115a51a482c73491149fef4a34734920b1fee2eaa746d28d1cd23a32886ce69251a4432962d28d1cd2442c5704e739cd24a347394e7b9cd24a3473d4e839cd24a347414e799cd24a3473c51059cd24a348828abaa247448489151119cd2482c9469110a23343fc88c4f23a1fe3c8a88dd0ff2235398e87f8e629f7f43fc7df51479c8e451a8a2ce472289399687e8e649c4343f46018e20a587391c61752c19c8e30c295fc53b0a7e37d295ec26906314aee0a8904ca5733fd454c8aa2a56f198c3308df8a56b212c30586531cd94ace42b8df923461b3477f4e4b84de392a853d06b10ee429a958c419029a39127bfd2ad1aa237da85ec847217a239c7bf52af971e3e845c852758f0a49d2956c3330676218a769ced310954aae4f8859b13dd4aa64298bb91e3e48fa953c84d08e2054482752a5909e088481a52a3908e12fc34f9042a5434a347348a611ce54a7e3c28541210d4a768ba9064a537102c1fa529982a23f7294bc851200a2e7294ad0ff18a249548a7911b1f7e4a4e77990131e124a2a948d0bf11de3fca71dc6a90c3638ea7e3c8571e521b5478387f92159) (ReplayFast.packedGroup 6 0xe946b28d6f874235bc1d24d6d90b211348678d6d07513fdea4a93f31c5e39348b1949d1fed4a4e79f911b25254ff623893fca95352547178e8d1e6e3ee473954a7a21e45768ae8e8ea94b211c01c94a3908e04dc67dc411204933c66788cfb1e55528668d8cfd26b1527e20882a4a93b2de49b78b7a9e7f3cfca4e88571932207464d4f3f9e7e2132a4ecc9908e6326a9e3cabf1fe9469e8d393c71c35372e22a88589b9f373c6e5549b8cae07bc4264ee98c3a407c8528da11dd1488e25f9222a93340f477490c6a92f04dc8c3549595124a24545549388160fc295cc84d15622af495c546590b251948685491822e40eaa47ccfb1bed51065f49440a91b4cb4627548b8dce1ba46fa548990b20dd442c846d21d54d0e1a79342a90f09647185485a2c2520e8af8fc4a8ff0964a3f5101a20200f44235481868e41e2a3fc455075151f612c82aea8f71b3474e54799b1e3a72a3bcec505b60bf2a3acac503d62b1aa39c84300ea0d3c853547184460834057848b040d51be8c1946d82764162a35ce2f108a276c93f8e7aa7cb10341f9504190a20d640249040a8bb150ca2e4e2b9bea4d1c85c535388da402a820c851083e0a348204e839c5e3a0c9a94e2f935a26bc7178e2b108950365528ab928194a2694493e5109d3c662368f18a8d34b0c5c3546788aa0dd478688a3219d4d469ce9350a8cb23147c154638c2618546fa546190a63e2c47e9098a8bf122c9814e839d0639e495589daa8bb1a647e5545b8a461d42981c40b07e5461642b918504d64c0a873d18521cd4dee77f88f9215533de67b8cfd05553dc67b88ebd26f600f49de9024a88f0214a235459908e00b48124e4786721d9c72352db88e24b6a96ec26b08e24b72a2bc32d010a4382a2ad33526b9514e99a90c2a8a32e3c7c38b909f532e747d48b8f1722503c5b68713267a513e7478acf15c951365c7944ba7662e42a24d3bf22ea3952a23c33f21c1511632c90749a6334c46fb544385b650eaa20d381187150fe18c88bb063550f69549380a8773b14940831f010a37da9e9d3352049401e80393d2a87304dc1d04d17a176345c83d4e91829e43ba747d3f51d1d39269fa9129157e3924569912d15d244d47488f17258644ec5c3938b173a45245d893db23fd3f169fa8fc4a86f4fd4748512ba7ea44aaa1ad3f51c9139369fa8e4c9f834fd47e04ff7a7ea3fda90ec84325ae4872a19c8531bee3b1412990769c8f391c6fb543184ba425aa17c34f10a550b66948d2720ad50ae62288571cea313c87f914f187247fc61a8f5118bd48ee83d907d04a648eaa14c44f08a64f82a13c4531c254a96427848b2549509684194239d3e3b52a10c2dd0e52214aa0fc38107e950761b6941b880a0fd2901c3231a220c62792c41f1e4944de5b68b89252e44bc5d89137178a44ec5ec938b17da45249ce920323fd4a5e5c49296a83316f497454178a6a1a4c346528b97822f6c8a0938b22924464779928b1e12404c7df8c5f189e4cb49ce941597da45c47ff8bcca4572b4c7fa900324553bc623684691de22132a09d2b71095496620583f0a54b213c952888d24b15046539860914e9503e5c7871d172150365688a99221d502e42b90ad120242da8b5cc5b18ba3d4461a916aa7e3315c62c87f127e150261d09335a66a212aa03d175239950167048df8a807036406d82a6a80338c42018d2f9a5e0ea29ffd3bd20794ff642b8151264d4fee66f8cd91d3d4fe64288423009241028fbd1f71db546c62088846a793210c9e488d1236149d642c93651096478c22a92749c1b168c70653f78b42169c78e53f595e64ef4578511fa23e298453453f3974e2e9416e8f7b10a54fc662b92ff18b14fbe29e8e50a7db16742cf8df8a7d7097c84b53e98806093c1534ecd90ae11ac76653e790860d3c01c8ff09c7f4ccc71f53e58c2e212a9f1c5490a9a37d29f0c1a70346218a9efc8650caa201486353dd9c724e4c84153db978a317c5ec8c4f17da4e7499653d9949a3a1c4238a7d14fe48d452f9112a67f2154713933ea7af215416d9369267e214a9eac8171c293bbe777884ea7a737246fc53d1903a11a485653cfa7024f365f48beb1ffe2f348b253cb908e13046ce90bca793210c28485931ee14f1e0d681b31d894f164278f2f112240d2892c6a9205144a68949125158a2b1c55e8ab1114e2aba8a3c48b1eca43426dad0a11b6a429273fcfcb26c62162960d3bb2139471e42289d91c5e39e2881c5c7108e440c2e291c720b1450e8a192c09c43388496051459c424512747ce8f1cfd38b67168a80a23f447c54152c1a582451a73ad2c1187d3c5678a8be517f539f673e920b1cea2dda9e1ce7d16e54b0e73e8b709e2b3c549614e6597fe39929e0ce2b0a7221129dfce2b0aaa21129ded3bd10961a8c10b8842a77b211c350884aa77738ac2a98844a4bf497c42b522599d248929dcc84302124ccc83552e18e3e14149705395a72a212a92bd257109d4b2e9658854a3334664423527b815a49ea94fd29f10a949ce939884aa1eb1ec487a51d990b2185c30591d8a31f463c42751798c2a14148bc517b852245ea7f4c85708d63fa271fccd51c7d49e60229278a4d70e1c93553b7851e0e0c96853b58e5a4b829d9c7131f0e1c7472352ff87be4bfa9a0d341109d46de1c291b69c7738ec42651bfa37e)) (q (ReplayFast.packedGroup 6 0x4f8a6b2c10b021a359475353e3a7c64492ad4d47700ea37daad3cea7202956964f795278232549aad1d1e308aa52daad0d1f90c6218b46ee559fa35647246fc53dfa7be212aaced003156156365c18bed17324e74ac64f9f98ae316478e83df07ba3e7aacdc84f26823b2405a8e38ab3302e405d8e29026e4f727a4c84f1e924f140e48e28ab2f3aac7aa5321a6422112a84d509108953f636694fcab2b2b1456394d983d65362ac9c22f207156460c8904ea2bf3f149a5915eaa5f39d48a4952ea643023c1179320ab1f36346c38d8b25655636710923fa856530c91f9380ab172b14563933d03de07ac7fc552d989e4a548a78c39186a3d44a965589a73a4cb494a4fef8d523fbaa8dc1a32a35561e73a8c4eab0b062c1035583a2024292730cf6d1cc156067cd90c6aaff2e3c38b8b90aafb4a2c5e0917118ae31645ea939d07be1fc4996930728824a52abdd3bd26b954663069518aaf30e94462839eaaef315c62c87f107be4aba734cb8f1722503c73455759b264292a70d4e12149359609d8d64a5ff1fc497f52e59092298491a9108a38f471c74191fb1385556e52688471092298491a955a99f7211c1068cfa9ce3213c7b38e70a6df530c9b792e4aae72e0cab1557193e2049c4f754eda9da2112ab7d435225a43f2ab6cbe117c655ae19a833d10c533ee423803919f555a65749436aacf182c349909ea57b11a46f98e9f2579480e9018cff26b1559653e94beaaab0b94aaa52878a0a4a1aab1cb992985558601c933aaabf21149188ea72a2d557615982b51fcd556e8898f369ec33d8442a555990aa14f499f52878c1e4a1aaabc60f1ca14cde5f08be329ae0cf419a9336aaab022c18c55538296402aa90d52118b155469ce954997d2552283ac5cf0fc617143289074aa9f211c5c792af053a0a7c0d09058a65f2f349579307173a44eca5e938b178a45245ec932eaa9b3cdc5524e5b9c96396aaa5ce212a934e04a1555479e6e443aaa2d38117d2391e5f08be32466391aa42d48522c5550e8af8fc522c251348b14e478ed2391aaa0d10f290554fe5f48b832a7b2f54a9dcb9929862f02a9cd4a1063543f65e68abd24562ba4a1b92c315722b3c8998b8715ca2e7474794bd16da44e45c190fca65f4cbc8ff55379c123eaaa9ad32d191254baa99cbd5270554c65728e8eaa5f313ca96cc5f2a573efc949552997b24e048a09171273a3884a1555278236218aa92c2af10fa0ab2886d10d1f89548e8a4932d240348048ff552187ba0f7c6fb551f90a21c4c90353af97862f549e693af17d15476423844d270e4f84a8dc21320b954662e89396aa2f02149c65515808a02b48bd4f8da7c637d42698e3ca1e7211442686a921e63e32a62d0c7218a4ef4a6250f38a9243caa89c1c5292d54468a884caaa1f215c2e787f1216d54362e190d8aa17022c6f95509811e4c82a83c69110955416404880510c9540e6fa91798a3e45e2a80d16122c553fe99a90d8a9fb1c4c88b54fb8d921f12a7cd321108953de06280c1054d3ed6425880b1f6953d6562949b158d53ce9fa9115179a3ffc8b451dd971e47745c850db8982165486d54ad87520e948f194aca9e3203c43254ef9c6e4d02a74d4e9109553b696a8e4ea9d7107c42454e99016539e2e3935ca9cb4a240e0909c9ddf150c29b8eef1089534e47594d2a9c71e7c83254e19b423af2a6fc50d1cdf202c73754dd9c724342a6dc785214945de3629176a9b3526c6fb54d1819e5342a6bd2331bee53565f0833917c538563d28e14a9a7361c6c594cea9a3032c812530797c22f8c91993071e9d42e636286d12171533e42b91a3216a3ca436685cf1bf153367028df8a96352c475e54cb9bc236f46fc5035a06a213a7e0cfc122c553265f0833517c5531e3f487ed10c9531699a9056a22f214474e88d3212140d61048219206939a63898df8a51b215438f879720c9482e4258b8f17224abc8ee8651100a43129d7cf1f176d3c26329865124221c446fc516b90ae3114625916aa027404c7844d61854e0aac6b093aea26f1e1438f91369b232164226846321a54e1e226845110c538be8f1880b074144de29b879b20c93cfe38f879b2761403e8078e0ea7e74fcc79f9136a5173cfc945542b9e7e50aaa4ad4951c5e4e1a9b6cf3f26d94fd69f98e2f292a4fd46c8920b251a39a488b8bf69c934fcc79f8e48a1ff3cfc87f52959e7e4a5287ed3f31e7e43f2950d4951c5e4a828ffcf3f23fd458e9f99162a21738bca4a910aa2734fcc89c4f17a7e63c5a7e4ce2f1f91393671794951c993f0671794951f81441e7179495220d44267179495221144569f994951c5e4fd488a4e8d9c5e3a32886ce2f292a4432962ce2f292a4b12739ce2f292a39ca73dce2f1cf539e67178e789e6f525479b5105a92a38bc8825123a92a448a890d49522422a5c5565111a7e6525471793f522213bce79f8ef29e133cfc78454c3a7e62ebaa60d495152952fea4a8a92a97b4fcc5d854b38a1a1a4ca598da1214952ce349901f2966436aa5dc8510f46426e26990a8a81339b4a044ddf90b2113423090ce9b5336a47588df91bbe426aa5cc859219e228c81b54b79bc252628fcc65123f152d6041903aa9674404a58d269054d52be09b9082a813431c86c91e3281152b699a903ca95705048414ee98d261e142a18ee89acb) (ReplayFast.packedGroup 6 0x4fb64f893ed13dd537e42586130d26537aad5c20d2b55570673c9112a8972e1ca06cb9d298154fea9f93809acf47e486251c193e247044f754eb9096184c73754178c16505aafbd5632986503c8b0933d290555064258a9920065502a97cc8916ca122c56d952f15622934963911f108e0f94afb8a99154e2af46bb848307da53ac7f38d67109a47341a5934b15a655a496192f5176e2154a03912122523a044258c35109e319c5fa9363281a107c424540d90a22de48118e55170e27142a8912f1d0651ac42289db1e2e3a1ca5f927f292a2a8ca06910f1d1654c4a418fa916da45847e194c129862f045ed91412716512c4ed8a4d108e459c424923514c25702a25cbef273a4cb494a8c3927022fa49e68be117c648cc8b18769289553ae245936329d6210aafbd5f710ae54bc558884d09162b6c4278c6717ea215424183e507da35dc9b18a4d258e447c890884716ca57f4a0391cd1fce4bd401c834b1ace2edc9a591271d02212caff90232aba467c72a9449138a2de499185511d0637fc30985c1108a276ca35884914c2556c743927f297e48d41179515281a441c55492b92a62520cab493c316da45847e18b87252e530c89794bd29822f045ed91412c02211c91a88571ea231145268fff17da4e748a191492bba313cae093cf1ce958062368e9f011e52849de8213280643646b08e4f03e25642affc851083e21229e7d167279d57f6245884f26c6210c8118851083e2122afdcbe9189e4e0473a528b85b6386c18f55f788322122a97c48b15b62934963911f108e54bc54c8aa726c6212c42794eb138a3a0c7438849246a55945518abf1fea55a4421885507da501c20f88511caa1544422927f13b65254745959d2a624f0c890912922562de45c3912f1aee120c8018c352bee31146448c6717ea2d948e692f500722db47d4834b176e2e0ca5e94c114c24424a41916129864a2c79681a30426417a799c08b1e654c56423905d25ae33fc99b8bed273a4cb494a8c4f1872453c9c0911917d23bcc5ea8e931782404cab18fbf281e3e7c62f552fabee311442b8c8909162b6c4278c6717ea21547f583ed26c6211c7a8884b0c1653ac42189c5280e212420f8851233e39542a893232a32174453086692bf22f3452692c7223e3a0c7438847246a5594554884524fe276ca4a8aa5157e3fd4ab491052b3a54c49e19121225244ac20f8b79170e44bc428900310162d9497a8b6d1f522edc5c194bd29822f648a08a99201249b48848e692906558c8b0917122c64e749d791432a5d5286422884720ba4b5c9f0818b031a11847278ea729424c52afcc85710321b54a0554eb909e408ca758850abef106442455f597b62fb2af9c08f271954be9c0952eabe345a478a8e8eabdb071caf655efa6464e42af6c84d045e3aa289cd161298539f673a8c4f1dea54ae62f914f2a5548ee429834f2475461666d8cd723094f7666f8cdb27b9439e0e48cdb21cd38fe66d8cdd1c7d55666bc9558a68b336466b9344a25744ac73e5435a86a39f2896d12b22593a06a1a912c9de73bcc7404e899de63a22a5ed4bd227157aea5e8bc6a98352f45e24e2d9c5a530288fd11f298150de5759436a97f29fca5f55e988e6215c40e847510995476228951c9b5336a44295425a84a21627a9cf5318ad4f8e9f1884ea98b3eb4a624ee99dd2210a8a3d14710b1465e9449196aacf559c42754fda9fa21427f7cfef109d436e86d8842a1731ec485c51778e4245da777d3bf1ddd4d4e9a9884ca8e30704a3853fda7fa215aa33d46710b13c6678c8858a44b339c91255e7a5120732ae3d5c7109d4a1e3939286aa270dfca8955198f66546289bd13710a93cfe79f8854a6f74dec42b4e0d8f16383276cced910ad4ac69588848abcb18643d985d11e4d4ebe9d792a89f8b00cc08481a50082416aae4d5c91f89540e1eb83d91d4d55465e08bdb17da459caa854bba976540a6b2c10b021a4b546b2938707ae56c2989c5d12625531ea638c58a62721342919312abc7215c3f185cd26f557869de820d213939be737884aaa9f211c957813b2a9d494e01b9252a58b4b147e255df87b20f5c6fb54f3a9e64db2a90d52118ad52d6422937d296957767a895db98be3224a9555d995b654c2826cfb71a1e4132aebcacf22b9575662b8c590fda3d4e62c8f1d27ee1fa47a9559dab3a5032747ce7526d94f6e8a48b9d23fe52f49ed510ba2163a3a70ece1d1085574e90890d8aba3134485455cf8a7a15046fa55cd9b2a37d2ae5c45526c955265e0939d17aa3884aa45201a292480279bcf371d15572654c92c49eaf3d5c421554ba73a552a82bd05710ee4162742ce85297d4f669ec94bea9872e6ca614f979f2e422aae3c5350d52559aae2ce37207d570e3178e6cab6f47f4adb55c19532212c8b18ff7171e2e44a078713267956fe423820d294956f65b69572ab3b567456755bb9092298491a8ff6a407480c19155b984c64372adbd3872b6156d64f8811713dd56ce1ac9554aab335fcaac557ba0ba4ba4abd55b1875222641d155af90aa1dfc3ca9088a47f44d478b8aaf157a21348018ad3186a311442b8bcd15464d5c575943725862e1c5ce94bd178a2f648a0938b21fa2b9462b8c591d1e1fc41ef8b6d260e2e0c5f68b99273a48faad6c451224956ae1138206a24b085470953e38c16)))) (q (q (q (ReplayFast.packedGroup 6 0x4abc8cc93649e93213c7a48e39277a48249e08e772b32429409b818922024162773c28f083e214420e8415108e10141ba8f050f3e3b9c422933301164e34ad68d649adf211c52692c7223e448454c8aa722522a8c55f8ff5225a212c09b95bf294a35bc7e98adb042608545db9389191248faa50cf6d23a153f671c95aaaad755ac423559b908e04ec1d28d3320b153460e381c5274143ce73c8e8313b62714813c78529c5552e9c4923e9c6b213c4238e352b7e3d9a6e4cdc910953a460e28e90a677072c99d551f8a1a1a4ca045199a1fa38e456d522f908e535c99b922eaad72f845f1923329aa55ac109919924615696ad289f0a0372fa473255ab815e56aa677ccef203551569e18b86a173071c8764dc98a1a1a4c6e4500f9d3e41ca99dc1c91d594f5641587a127a93c3e46e8f0ea61f11b498754e38a6e538a73bd3bf1c524d3c83255ff9fd654bc4238b650816319caff8e77267600e442a884b1016403c1f5828d10a2212420c8415083a215c85c94550536547c5e6954b1bfe409c428880b21e6211c01c846d045e023c0e2814b21ee3edc0f293350c16195c7ca90c529a2566a879cc89108e00e42058a991bfe214420c8857217248d45bc880b17ea21547f58a4d109a2abc305900329a22714a018eef1d063a1cab28aa326ae43cc4ed94fd250e1aa46fa91ab09a652846fc5027908a1e7c9658f4d105620a481381c5292d409e42294fd10a21e7c991880b109a182c94386a91f3637d42698ebf204e1c74881871b2b3e3e544088dd4aa973fac5b283eb0832105420e951f179a0a6c146885110ae211c14782911016215401c840b1d5a3a7c8ec954b1d3e476420c8847246a21444058bf510aa102c7f59333011652ec42a87850a1a1a4c7a6903d1e0a1e7c99a938d01ba4c12a5dca99149a27147418e872aca2a8c93f91d910ae2de4428880b108e00e46449195109a2abc80194031dde4d5ca5d89db29fa1aa48d58df909a25282aa5c8450f3e4b2ca7e8f4d105620a43c29195109a1aa47cd91ab2a964ef486c926d22063e5aaa5c8470072409499a90c51da6486c8388d091ac654749b254558832107420a8847246a0a345bc885107d62fd442a803918ce102c5b2952f149a4b1c88f9121171e0a941a78e57176e3d3478287970f3e2f3442289db24fe39e47439565155244a47738a9915462afc7fa8c89225a44d478b8a612ab63a2cace943725862e1c5ce94c117b24504a2a81c5292d51565268e791d0e559454c8aa31d1656744268aaf20065154887915d138a2db48868b8322c2558c8b191712a9543ce93f94baaa5357ac9d79528a9a3211c01c840b10aa1e1428686931e9a40f43cf933525d24c14a68818d0316037472754a18e3a1e7c75f54bb949a4b1c88f9121154e44a455e8ad3225a44d4a1b92c3170e2e74a5e8847292a443c8ae8b6d1706558caf58bd9228245c49ce8e2128564e049d7916322c229848864ec79c720834103551f85360a3442888572172211c42a803908161e5c36a951f1e9a42a484887851b3e440c7638dff29762114aa9880b0c1652849de8f2e9d8f0a34428879710ae1b5484882cd0592211c2058039220642a46cf951f053642e414782911d5a37f47638847266648749de8213042a218c797884d045e02240e3846320a235c48694ec7908a134ca5d9463235a578c74f8df91d8e46548795553909a11b40e295529e5f182c8fc90d8aa974ebcaa54ee7908a0d541478291108e00e42058ead1d3e4ccc045938d01b6042408392d525ae37dc2308d4a9f131434349935c9ebf3a2cace4eefa4da46bcacdd3bd1da63fc2a01cb9129424ef4804926d1cd1528696b8ff11f423b4c8d7545581ce1434349945520493aee0e28ebaa68b071c75d500f908e4cec42a80391cee57fc20591cd1fce501c1a583551e9a3c1480787970f3e21149a2838b071a4ccc424841d2a2a3d9474f808b2942500c9c65345908e54bca494f33908a02ac799500f90a2107c4245479a5ae37da97dc5590aae4c8c8d686c525f54cee99d88549eaf182c8fc862aa6770dd442187851cee150caff884708163faca97933b051a3d3484388510f3e1e743ca8829108a212c405850d0d26407c70e91011b423d5c20c88489eaf215c85c8f5728f2403c426846d038a554c42454799b421a4c286880b051a214414782911d5a3a7c6fe919523b22134a6f94991cda37d43668f0928f14cee423952f2925403e423860b200e4d7473694d325d23c2490887b7201d39de423840b2a5e213c73b803926764d14acd4e7790aa39dc42595ff2a5e0dd4423925910861e14423884f0a1a0a3c1488e391016102c77790650f3e21149e293bd1d7a42948808da11ebe3e2499a92e9210606244244f89a6ba3e244269195044611b404782db20a23784a094f5f851e0a4471c936510163ab487c8e9f1c5241cc42682ef26ba37847af5345a68a2122acdc84f041a4964147959b031621226e6cdcd1d613d7e7af85c51dcd3bbe3c2850d1016213c9df85411dde14f4797884d277a4d742e08df50d8a467c7ae88571d420b6c2348cdb228d39de428841f10913a267448e76abff0dd4aff5601a5d240f2a69c85729a6563a9a2c84f071a0e2c423840b00723d9c71a933b031a4d12aaec5d1291557fe7b088472a5e524aaf7c6e72bde522aafed3572a61) (ReplayFast.packedGroup 6 0x4b1c88f8aa9157a48acab492c3224244a48958b79170e44bc78b80390832311442b841510a255ac89d884b15322a8c55c93571f5254c4a608b6d17b22e0c5f6939d1c424c5461a8f512292556c88c95411de6458480994c32bf54c564239315265a084c6278f2d2a5557ee7df8bc118be2f54afd55dfa6f2577cad25297a16a23ac77f554fab3654bc42c5313909a2064989544ba586512aa88d5111cc13d5e6c285c51ead3ba608b8df6a35346a4426559b908e102c425959b101621641ba8feb206a21343058849083e214420c88551dd221641ba8847109243cc7bd88550e3e377ca498291051e3d846338bcd17ea212cacd880b109a400c5578a4d258e447c54c8aa7157a2b4c890912716ca44b46448feb206a182c20f8b7910a2106442b841d082a48d401c8a6114d255945519357286e4b0c5c3912f2a9e1aa42a893d50f3e387c4148f9b2a3e2714741955b221e45745b68b83252e52f472695bf2b0a4e82726cadb2a824584a618e4d108e00e4ab891c12a3a0d548924e4dabd639345ec89d9228245c49ce8e2128564e049d79163171e0a6ca01554f96ca21344259003155e2934963911f15322a9c55e8ad3108e48d45308a692aca2a8c9ab943725864484893912d170e44bc55c860b108a276c93f94fd1cf22b6caad95311f5255045b694bd22c22e0ca618e4d2bd627145ec8dc9228245c4aa7939d22c638847494ee990861a4c286951f26ba1ef4a698ee8aa3f547c4254e939d2650aaacdc85921e6215447e871f17ea30d41ba884d1096400c5578a4d258e447c54c8aa7157a2b4c890912716ca44b464490350c163dec424841f16f2214420c8c4510ae211c91a8c6729260a3c148959b10b20dd4423884929260a3c7b08c6721e6215438f8bcd17ea21344259003155e2934963911f15322a9c55e8ad32242449c5b2912d19123fac81a860b083e2de4428841910ae107491a932f0d5215449ea879f1c3e20a45308f9b14d255945518d6f15724d5c9d0943725862e1c897958515b654c47d48b6d297a2e0c8ff91612a82556c741951f13894cbe423837529260a441478c67109a212c8018aaf149a4b1c88f8a99154e2af45699121224e2d94896841f16f2214420c9235108a276ca7e8e7915b63a1cab4956525862a8c5c38ab926ae44bc7d49531297a2db45c191ff22c2556caa0559b9086270c349850d0a863a0ca048e1d203e3a1c329865122023684ab2954f2b363c74551913521fa4d5c56d94371c724b0c7868b87176e3c5c9975585908e0834ab081cb1ece561281ac849083240d2a35c843138a51aa81ac859109e122c81a549599c6525281ac85510b243cc7bd88490e3e40d2a4acce119ca48c281ac3751bbe2f34427884724c6322456e9235149a471c7439565109a2abc963911f15522af4915956910962a6455193572a624f0c89091292256107c5bc8b87225e107420a8c6705220a3c5fa8e39206a3c3481b8bb708a24e1c78b938929922e7489d94c117b22fb49ce8e2128564e045f48bd51782558c5c18b6f2ab655027facb9d297954a6a419003109539367fb8e4d298654a27d0c84b220e3e82747ce211d1d543e73c8e8313b63bac4e24fa1a006520a8ffcc35188a215ca6195eb17b245048b891feaac3558442353ffa0be4ba49ff557591fa55d47134ee78916216271ac375274136ce7f98db321953d2642781cb01723b6a6eec48b06ea51940e481cb274136ce6d98ddcaaef1c3c7844dc795464d5aab9c85116f64014ab94ddda15637746e38df8a3ff4e2c9ce932d2856313c9c0914f275e47fc8b1957718bd5506557954110993a4e9d793809de73bcc74950f3aa5e211c1ba840510920fc414890f32a26534487c50f3908e212491a8a4d2bfe106442a952f080a0dd41f88f61083e21448798e872aca0a3c1488b6518ce31145bc884b109a2abc7a4884d2bfe212420c88552a5e211c202837507e20a3c1488f6110ae107c428841d082a3fac01c8e352b363b9c36a8797103242447a69175054a3e84166950f2a3a56c2773d52f2bfe211c2028375109210641f8828f052238d491a8a4d10aa3d8420f885121e63a1cab28bf516ca319c5bc841d1ade4e847738f4d0f0a2714a9788472bfe10141ba884908320fc4148841d083e2de46338b6517ea48d452688551ec221448798e872aca35bc74f93a1179a212c426828f1c6a00e4963911f15322a9c5518abf1fea4d5ca1b92c3224244a48968b87225e2abc55c9003082a3fac61a9175054a525442a878322ea211c425884d0c1600e491a8a4d10a243cc743956517ea215c5bc86a925961e7c9ea8f9b191235b49058ed30e7a2edc90d884700722934963911f22422a64553912915462afc7fa912d10964cd497483a119f6068c2288adb2a95486e86c93bd25ce486c83881a31a12358c9c39364a417212c426860b2b362934963911f22422a64553912915462afc7fa912d28124ef4347866d204a2b6c99a920b218a48fc39d8bb6a92b21144ed927f29fa525456d910f14c254c47d494831fee39345b694bd1f86530caf593af17b24e048a0917127164e74644942a9e93210c286878529c621147a4885510861e14425850d20062934963911f22422a64553912915462afc7fa912d17ea30d430586930a863af48529409251a44046d08db90ca23224acd95a326ea)) (q (ReplayFast.packedGroup 6 0x4c9e9938856a83b1064a0e516b99ae45aa712ce251089553eaa7884ea9c7538c42a5345a68a216275dcebb10b1505e3549416a7bb335c9ee4f1190b23c448685661acc2213ab2bc2e12cad396668180c31cb14836055920cac1701d4b055241842a4902787c84d1e1e432a7cbce371f2d4dde9bb884ea5834bd49605035a06a213a8bcc72322f1439e66b90e69c6738cc5f04ce599ca338492750cd99d6339c9274d459a86351486655f3abe62112975c22f25d64682b3fc46d10b159f6421810700da429a8a3c4fd228d52dea7094b69f3b57a47ce567b880633e2b35d66b10a559e6421869929c14c5698a884e9a633f746798d30acef3d8420183f0aceb3d84a495673909e59c68dd9314ab9b370cae6566f8daa474268acd151a16413a688cd1d1a22413aad8c2572b6138ce5f192331c6540b64228f791bf21464816566d9da601d47b494acacd7093485d506f82e605bc83756698c5a430ab33c84f0d26518c81a56659a3a34440f24cf39fba33cc722566390aa15443cf8e1eacc33f2c47890289d27566c749565f865a41f2874c26921d141264288423009241249fc5561908e102cab0565dab5a467c4284e29909e38e47149208acb70e347eb565988060dd41f853a7a74e37cab2bc07121714f5635487f927a959564228359207551f6201947caca74bd4427565190aa3d8414694e310a1593e42692110c1646a2b26cbdb22824e2c8a491191de6404c7df8c5f189e4cb49ce964b9e3e2fb291fd23f1095336666f8cd91d3e11b418c54b9a3c652e2b24cf052109591e72586d506395916422810d06ae4052b21ced320f94fae12493eaac83210c01a810920d958feace9530ac7b3c143cb831eac77093c718532590ae37dc7b493249dc71e5c771528f9da64a3c81e52f39086093412993331bee3a9c979563984b25002696cd271a5a3bb2b1bc84908324a047d796359092460c6fb814725ed58ce0a8822f03c950b6a168ec4ac1b3454b065631908606848c18ea72c5f01d4853562da31a48ea93dd02124f558ae20f828d253558a668e8df6a41b01f49065439880a50e2b13c1371c61589668b8f76ac4738dc3548fb31089588620f941aa44b48940f381ed10c5587e427868f0d4a427ab0ec84d0d524a42b0dc4192535373e422884d011e08bc80592dea3bf477c6e78df89acb359442c561990b24d8ca5c53e7a77a1a4434993e7108d585ea4d9224a09322cc824524186a6490292cc48b24b158564218075069204748384ec9a77a08348524f67909e3d9c7644d1b9a36343418f532b90a64cac83f560d90a63474995960ca2c744744248a6114d2458ab09caa325722afc9154ec9909e0834764561199ce33840428ec5063d539e425869f29cd583e421850d0f0a3af2b06cd1d1a2a41fab05c32d010a041c86a560984b20bf28ffd1ff10a94386422808521c2346c81d559d9d0644745349565154a4414ace884aaa37546c42353fd90ae09a41c193fca5b709a496d560798be4a4e7df9292a0631854818560590923f748309182aa2f21140839516ac072ac496254c7a98e315aac9c8450112564a82bd057108d4f3e42289db24fe3a32aeec36d08320fda949d11b2526404c97a8e88a28f1454818520b90961414a74532787024c9a927ca7314ea2124927920a9f2f385c2c09038a97734d4695904ea01721340a2900a9bab349c69692f6a8db211c762918d28d9440e42886d50f4642a2920c40f2481422672a9089292f1b9c9914e7d988e39f442b4d6588d63b52ad6d5ad10b13f4642681511fa156b61ba9328ab3334ac69395789a5f34bc1d055c5a4265712749ce371d2557c68b295f0a133426442a4e7790aa1c7c8114e15902a38528ccd183033d49ee93d8df2a47f14147da4d638a1618aaaa5c40d07f1486e2e18f2e9dd314347da54b5908a52d4774520b835e37da6b6c11d024237daae2d5c5207145ae09a813f27b945b68b2938122d230e48b68c5124aa453c9498e6322d63bd462d51ff8f3e522c70f4d6fa9f2210a6e6c22f1d9d4e462ab9390a08b43648228da31b994266a458e52a4a3215c6238ef524a13ac67588ed321314e9630993a4a65f34ac69992f69d27388c72252578d22495aa01c84d045e55028b1d247224b3ee4ab2551d908a01241179508ab0b1a9481f4e4d98ce3efa992c147264942fe85f90c911e62132a95c46710c53b2e42b84691d9557ee75a9064aa83213423581511f6d4aee426846b25754c56348946321393ea655194b3a6aa54c2923ce87248e52fa712c6a91c49508e2369422a30b215c2349184aa1321141ac95089ebf2a645518f5f10954bd64168854a06b4274470903ea58307ec960554f8d26150c84e4f899f12212aacdd59b109549265bc8851226a44c45c78b91281e2e1c38992c32492543e5679436ab372fd442a959b10b24d8ca878f612a9e3fac81a8849109a106420f8ee7118e0f942418c672ad64bd4a59550f9092107ca8755df93e227bc08b95deaad739e474189db2b8e2712a87c8512b3621649b1954f1fd640d4424884d18ce106477388c707ca0fb4241885517ea23f4a8792f52967210c2a188fd1096182c349850d2ace52cca8f909d2b423714aba52f5ab36553c7738adb108e21245b2871f179a32241f683e51aee473497a8fe706962edc4239235149a3a1cab2884d155e) (ReplayFast.packedGroup 6 0x71c9abd3572bb13d7e4258a991ebe54c4a5381c115b53c3e4298e1b262d469673c8e8313b614dc4e251b3851e425a969c37325a54d0e14893429e071aac908525f99e6497c7ee5247a48e2db2a6dd4db10853de64218f791e055b7e1bd8ea2a45f211cab68213245d461642b842323093f0e7e196de9a3b1e1494655f7957a2b4ab6fd6df2bed3c0642c82db1e01343e6878d1d063d5336a0894cca2d709348e64f998f0a3f8e286856ea607107c1469302a16b0dec7f583af2169508642a942105b63f8a8d8d1a3252d3f8e9d888529e273c4c42c4f1190b23a8c45f8f10a04b4cd481255418d32212ca3185c70a0640f28c3c14b230e05ac7ee52bb909a054467992bb2a82343cb5e56f3806e069482e4d9f9b3e424281bc6932d5147868e991e0a67b421447f9086a5f33d84a4592f928bd39ce739837510b13fe6a3a8ff926793b764298ec5265539ce0fd81f9277607d47398edd108a02bc05c884310aa40dc33d93a1116a37fcae588530f0a4d9442591e30a1a3874a5b931d2de6389a81bc1f5277607e40fd8e731ec23b7442280af109640dc7f18852a06f210c34988550f0a556428690871c3a3dec3929101206e478c8ec91b09fc707ec0fc95caadfb21247628cf3008210748d38eec9dbb2d947398f6103f607e40fb93bb03ea21549678edd1086271405780b32dfa0a3473956fda74252949b28851274221547eb879f2dfa21247f18c4510ae20ac414866d0cea19ec6338bf5191221648f1845508a211344298bb71f3210bc88e911f22422a64553912910963fac42889d922d6105420e91c122c62a8cb09912d236643647d691a5266a170c2e3850b2106461c9838c351c464d5c7878a61286e2f34a5492c32d724fcc62c8f1d0f8e57427ccc8591096478c42a88510f3e5bf441588290cda19d433d8fd71fd64344af48ea31e26213442b88491f3646928d9c85123663e6c426814b1f0a3edc33086650cbe385c7cc92771e153b76146885510b23d84428879f1fae5bf47f5867b0cda20a441595cb10a61e1476e942126ca3a8c789884b23c6213442b850d2b015bfe7f583f6a92321140209490ab97572c42c56fd90b24dac70f8f0d10a54b4e09a92d2aa6f4de491b9537249d5bee201926e9a5734ac1d55071823e01d483856f9869e00e48c056f78806107c1fd54b1ad0652c2739c1fb273d4ed628193b4a36340f499a9223236240929d2d3a51c4d457640594b6a48f4a8454c910f1d06491c7af884b22ba39cca7a933d1c12493a9d2d3a510955bd61259430ade712fc8809024a95704d4a5556f188aa3f4c12c87e507555bbe4258691247d39f69ce93811c4239f2808d011079a0f4496a56ed9af235ecb75d48b0f2e42a2b74c8531df3115477c565f90a601d4b2f51a59f2a4cd48d2924b210558b6b16905ca44f489c42b56e78b8e5a22b72c227015e084410356e39baa3ebc762550b9c6e21240208cf12562542c7fe56e1909a052c9a956dfa93a558ab6cc28d2db22142b6ecb832d2f558cb4b8b909e4b0a3479256db9532212c55c8e8b156255acaad56c9a9ea5b22b6ccf6125955b5e94d8846ac0f313c8a59606adab39e474189d92a2a270a6f5d0a91bd6423ab69d17521115b4642480451b995b3e2459363109e46fc2a88854ad9b4eec8254ee38dce3b8ab65c8450f463892789c4691e25428e14890a2ad93400c99e884d1c0651d46fb54efac3a53bc948548f9a66523ab63c51b0eb21d4281ac85710321b5485b52578c16495aa83c84f2512541c81a56c5908a148c3cd86a90aa240ca686cd0d1a32413aa66d237299a493a94bd29710ad540ea8192d4ad8707046e3c84b1532371a771cee310a15b06421810728e53cee79d8e031c6535d628690c69a7334e46b88d7510c55afe131832906395af669881471bed5aee2068feb07ed5ae64258a99294f21345579003294d5ade16d90dcad6b11a416d92809ed3216471c8f0c9dc33b847b456b390ae0db420c924d108a3d1c9928ea72d63010472756afa936582a80bc35d202d5ab620295dcad57105420e8862ad53212c28392b49f9f40847e756a7ad0e0fdc7f590acad4b21542a88543108a210ca8a88590916102c2a888450a86210cad581c903963d9475683f0a95f37cc80c94ae9ed709447b556a39ec2102c01c8ffaa96b27c4a5a89eea7f321441ac826b27f15a86424822f008a4072933c85706da499ab4fc85908aa0dbc6b2569d897a133c71e569ba19a4abab4ccd0d23955a5eab195f70e262e3ab4ad3812d273c7c5f455b184d60d641924f699bee3da4ad856918182032485d568f9d5a5962b46c84508da023c1178d4b2076346c6fb568babd211a4a055689908e46ec821568788320e041fb5685870a0fbaa5bc8531086150c3c286930a1a52dc80f52059eda4812b17c8431d4e58bc6fb52999092106494c5683a2023aba8c8c291232154ae230952aad03211c09d81a120ad46860e281c72041432e84f88491c6e012472253ed9b16362493f93ed108938b67168a73223e4b1c5268a4b114229d2aced5e9103d442e4298843069e1e3a777c85305ba1cba72ed1011cb9397e421803b1cbd52d62cd94b4a4e749cc77752fb8e3e4bea739ce73221552c6a5888429ce739ccace563f9ce658fa844d08910a9508ea1188589eaf36347ab4f2f9e5e212a6e6cdcd1091))) (q (q (ReplayFast.packedGroup 6 0x44baa1bcad1286d54c656895309c5b38b4553522b9c5a2aa2890ce2d2241447e88f8aa6a75b447c5544e8ba23e4482950d2a11d15443e950910e9d0f4a845524e839d063a1a88ece83223939e673c8e86a30f461c4244cdd99ba4eb295dd2bb10915af6b5e88489ac30f946bb83ed1ac13ae675c88589e17360478555419af25502b7bc28d2ded5bee1b696faa4af495c42754b7a96e212ab69d2f52da537766ee8858aad755ac4274ee99dd2212aaadd55b1099347668e88549c87390c42756edadda214280bc22b202d541e0e095069f07216423681c705ca3e0a765cecb1091458e7c18858a84f0d34a13533da67a2152a09cd852825441642289db24fe4412a1acb651e2155ae29f9308adcf211c34896e6aa532b6c5308e2d109a2abca94956b286a458c9155355a2524d52b80d56928694d569aa9434a45748acab44f119e2244b4b808a4d258e447c54c8aa71d0a584a788d701149a4b1c88f912122522a645535701ae0229847165701ae02448454c8aa722523a0489696131e22215456e8adb1096505c97a867d2e0621640e0884914c2458cb6a8e79259e276c4ec917f14964b1c53495651ff22b4c55e8ab12e0a1ba47c74f11938a3a0c8b1570595ba4bd456d885903825c146ff837521f15c1642a885903825c1442996571eca3c42a0bd70310b2070442a884914c2458c73c89db13b2505c2f085e309165b54a388a4b258e29a4ab28ff915a62af4558970510a6595c7b28f10a82f39e44ec9703282e2ac455e8ad31ff2559453492c728e2292ab84cead27d15c1e73c911ca82f39e474189db282e2712b82d2870f0a389ca4594e2ae07213455790032bed3fe6a7a8ce528223fe2b80c8492b5a2142915caa9157a48aa8d2c84513b649fc7e45529955e213489091272252400c54d8aa6a66f4cdc0db81b92ad9346e42280851a3640ea76cc1871db1530eab194c3255e4334ae450ef829a43ba884d1092a51422e5bc8b832ae558c6424962f2c6208bc0208f2a9aa7354c1d35603851a5bdaa29ced328a554a6a9496029d6f21547598eb71e994cc6b408ea69e8b459c9e64d439c6e08848df4d359a6a0eaa76fcf6120c9556e42482210382556a7a0cbcd255151e64238253081651e281fd03f11c640aaa6ed4dd10b15a4e5dc885322ce5a4a6cfcd9f215146ae426860b0d5246aa9b7d235109155ceab9936f2ac54fee42280851a364e32b35c84927c24bda9b4d36910b145869df85431db5530eab194c3293a45829cdc355042a4e6aa17d42f2cd54bb6424804908464bb2a2dc81928b55ade1a1834127c1440e14696f69d9733ac6738ce3083258d29bfc84f0a864dfa9d1d3a31d95387642185431c3949e622a88589f47595c7b2555b9092213442b84192ab5371e744848f1de54d864f889ef26f24d84a2654139b1a504a70ac7f90d5a20ac70a5607a65a581a7b7c84d08d63dba7aec85321e6096c7ae5355ac2655a29c2d38510a9536e421854329b546c68d88856a3cf212c40591e6ad734d8c7ac54a7909a215c1c0955aa6af08bc11393569f073e0c4638ed49a4b4c0c463962a9d73464c75c4f5f9e0a1e7ca7c53ad88324eb413483beade75bcc42351e7909618548f3555b9092215c7f48ecd1a9a4aea9ecc8511b1e5bb2a13c20f090a104ca1351339e0a2154964934d214d44be8979133293a2e1aa21c4692885471e8e389d91cf24f64aad8f5ea50b0b6c1949284a38f471c4ed8e7927b2556c7af56c39532584a8e3d1c7138a3a0c9ec955b1ebd471e8e38e852d861aa429a95e71a4a211c4258a991546529cb5c4f0b90a21e7c368948b21515ae675696b8a38f471c426884b1d0a3ea4a3a94f5109a070456d9531109e14d44258693153207140e388a31e16215c42388491d0a556c1178fa915463a0c9aa89c31b8e07040e381c510922a64551822f0092107c7d14dc790a2371c93c80451ec23e8c7768feb034a3fe42ca84d1220621543cf8ebf215236947258f9910a64634b5b4dc790aa3a146e393fb108e21344248e851f523d0476f8d251a863db40208df71cd63d1420a93309a8721443cf88471e16215c42681c11146071c0e2884b10922b6ca988a991d0a2a8c9aa8fa91e823b7c117884f0a6a1a4c7d18eed1fd606940d391831ff2165426893311ec2350c845910321ba369476291a4a38f3a147af4cd986b2023c1328cd8a34b3e6442953319fd621344518f0b10ae3494423841d1aa2440cb3a96a309064cc26a8c25d2862354486e51139d06444a785c84b1e163494423961b10913c2e785884d038a071c7564f0b9e163a0c4e28e7913b6211c42a91a51092471c34986a927e6560620596869eaf1a4c286880b1ead3c2e9ec955b1ebd574606f8e4ea7e74a249b188a5213d5ae6205925907e24d8cab34e6b851e0a446e355e799ae337c6e34e438a86559aaecc40b07e93d1620583f4a0233a9c80882631e894bb6424815125d9349669295d91d0a3d7caad8e7913b23a0c72189c2a6274c4c9a34e43908e212493c8cd51d5957fe71395fe9f53213455881c115322b6c7d455d987163a146e356c3909e2b74b6195309b8f38e46e395d89a8f351c6a883229b8f464c6e351db94d255927d1ce4515b654c49aa8fa31c8a476c72195e71cd6073a9aac84d156207449aa54a9aad250dcb618adaa6ab2b149aa54a78396) (ReplayFast.packedGroup 6 0x36bc3d887b310aa2164245884f26464d8c7be8417232e385cb5f8e370cce2124865804902a20ecc1d88147109a14841ac8f352a725952b5fd6651b5e1ec43d9885510b2122c427932326c6105c1bd91bf2536211a7bec417232e599442c87b30f620dec2c08f7d051a5afc9f191ad1b5e5b3cb6b56bf851a105c1bd83eea32f465cad688489c773cc442c51978f961f3c4228f7d109e465c8d68e3b2cca0decb5f884510aa21443cf9665232e46b46d88dfd0f621ecc93e88591ec2412c9b188490832596c75656bf9092215442c84690a3a147c6d58daf109e385cb5f961b2dde211ab5fc85305b65afc4258151083211a4427961b108e3cc4348936325d639b4827949b1a61465e42288550f9a1ecc3e49197108a3df47898fa50f621eccb32837b27c5465e428879f21354f8e42a828d10b24d8c6bc884f24fa385caec884723762124427884b2cc21a449f18e37232e3f4284dcd7910a2522c84d4f1386f63e947eb4f7d86f63e9442c848b1fad3e9620c8848a57f4afc34c8fa499b3214466c826b06b23df2b32d66510a256b4424561d9d3e4b727c7d3ad25713df642890211efa37caaa5c21d03ce020c828566590b2599442a954b0916213c3d887b3108a49f43cf93630f9a1f3c3e587c91f1e3d8470f908510965874789884f1092211493e879f1c6e40bc819966109a637a4a318d4325d6179434a86930bce3eec8854f139d9e3db415b90a89f1f0dec7c7840307e959967c7837b07de3e3c42c966505ca596c75656659ec221643e587cd2a962114b3287b10f66215493e879f1f1e1f3c3e4837b1e264a244258e51235a588c269884f21524684b0e56659f1e5994aa5885910a60b6c42588450f9e1f2cb0e8849268a3aec7568f30accb599442752a39096171c3d892a32a8246b2aa5c8552a96213c7c7966590b2122c1bd8fd6aaaf2164427848b1fad588e42c848b1fad3fce8899546a523389c811554b86f63e3caa58f6108060fd2aa5c8490f9e1f2caa58e37045e4a4442553d9a3764dfaaa5c7b32a964f647f9885306f63e3c3d893232c461e5caab88471fae212c42c936309161ec43d993230c16437c98491acaaaf21641bd87cb0f9e3e3caa58ff31fae21243d887b32646214cb118f0508d22edc9ec8c6716ca586cb15828f05225554a12955716f22f3442c848b15b62fd49b1879f13b65c1c424923514c229a4ab293ad1f5e3b2ca6b8f051912478c2189665155e42fc425860b0ca25c0c9849569149a51a496286531cd1555e8d6955710955096148885922c6509409b8e9ea58b212c8018a99281a2f6496287bd1f114b165bc91212e0e29a4ab293ad22523a0489a8f1722762a8c55c944f16da210c4e2927f258a3f049fa911521162f0c8b393af1e2a2fbc7328e8eaaab05341d995551be55af642492f72cd60cc41999182accb11a44248151011e4c3c0f28d4b2cca5af2b11c8591fae43269b18e1ea7b347944244ff3aa9621641bd846921d5552e3d887b326463e3c42c87cd0f9e1f2c3e4837b2512552c4268ff327b246b4a4590c910960b6c2348dfb1c6e212494493b71fae38e49b18433263e211c7658faf2c4658ac95e8d071a0a58f470f8edca57b37cc9588f6d2dda42a47829442a7f73c143cb9442aaef55dc8fc50c99f1e0dec7eb885908d22edc42987b327b2522c8d687cb25121f3caa58ff3109a1aa44ed8e3721922abc53088490f624c8c7c78c6719120dec2459363087a2fd484c8adb1c3e2f34782884b153238648018653261254a47168e69108e29348e38e852e063b2c91a8faf2b8252a4a6b95472786520c78b8b6f2276505ca068bd917da4e7471093fb257a3f645bc908b17822d945ea9501279a57c295ec4691bf637cc95e8269010a37dc6a391b2a7f721246838d091a964fecb1a53d9a7b2212ab42d1a71fba3b040a380411d894f6642c87cb08d24a243e7954b1fe638dc864884d10921ec43d993231f1e1f343e4837b1c32195c329955710a60b6c9ec814d25623f6497b8cf31eda5a147b08e9d21523c143cb961128863f5c9d9932f035606b4241848708664a2c8d380f71dae520443156859eda21647ec885305b6195c23492890f621ecc99187cd0f920decb4283f50906121c2198d69234e590c86e83ad1dae5c3c78288fb2c7a510c74e80f70356218c1a396e6ae1f194c355908d1f22576499588471da6171c348903d100e3c2478153d990b2214c16d84691bfa38dc42492890f621ecc99193b71be601147228f2b07660a447988483090e10cc8d3964321b95b9e16690789e131c6478456438f2e1cb47ed96d32c85552e42492891f1e21640e381c1038a5b4442591931d5a552c86f93b710a5552e1bd961b108e21643e687b30f921ec48d6948b263e4d8caa596e72b5a363c9ec90a91e0a3a7c96d570d90aa1e5c396904aae1714148d64f8f88322122a73c84b0a1a202ca7357059ec20a3442887971b3d51163f18605288935661d388ad074534bea3f8d2f1ab152ce55c950ea19b2d94a0694c1255e2e0c866947516da5534a5952cf86ea4e7ca6890e32ca139e673c94bf14c257029b7ce872a9a4dbc5255355a2464d52b80ce8b275a44a4b819700adab3a2c9d6912925725c027e4d7071f9153065cf94c0abd72e7caf554bd973e52f2897cb9d2bd54f0e9e1912ea82f4f0c5c452c3a586)) (q (ReplayFast.packedGroup 6 0x3a9c6fb906b1c063ac266bccd7232643da69ed4831ff257228adce5d0bca456c2f556fb85225bea7eecf7b21a13d167a296929a4f2f0c5b295009a5334a46939058acc34bd48254dcd87ea231c1f9501788de405ab5fd27f1f925994ab4950f29522b6c55c95ab14963a1a8c3cbcd275d4016734900510a13f7e7fa949d297950e6a0694c1293b52745c15583976e1cec5dc5309a612122c42c5339880651f499c91752b0540666f9901928714c2679288489a630704a4454bfa66a171c22a9486ad63211408496b09d073a0ca5f8a6122254fae32b8e6c9c772a64425944f2a62400c5589546ac034b9cb0053ff908e10449ff5197ad6e460a6d7d6c92a8540969de90249b5b4adc32f86650e1e21926d5c84b0c16495c3198faca9f737e48d194fa9e6321144ec92ab1d195996ab28fb91cf154b673a952ca7f3551c7dc910e9c8321141178e40a043214481093f8a3e721441359040ab73460cadc918306620cdc9f04d6f9ade21641bd884923e62124b328f311b5636b46d78d6f232e385c42c837b1c7621246b7837b0d22586c4234e3bac36211c71d848b26c6427c71b93eb0c5e39b29f5c419109a500c23581512da210f42199193209e4facb77960d1a6147ce427848b23e545768ae88529efb2a648844f31909235bc79884191efa21348d687b310aa35bc42c87b106f6122c9b1884f2646182c98495d9108d3cc679888589efb21647be82e31ade21641bd8fdf091647cc4244fdfacca465c8d68dfb1efa21648c98d6f1c2e1ecc3d8837b1fbe37ec42a88491e624d8c8c38e9e9fbf58744244f7d90b211ac8d68dfb1ade3df48cb88552cca385c3e687b30f921ec41bd8fdf0f6621543e487cd235a3df48cb885129165afc6e696ecad7f4b6c7828dcd21513f7e75c91930916120c9b1848722c6213c9918fdf0c16212431f9187261210640a8822f2c665afcb30909f1fba37cc42383f51a7a35c44218d95277a069c0b890ed1a063d8c96a96ed1abe41b27efd1ad232e599470b8fdea30f213c991860b10924c2420c822f108e461c1fa4dcd9eda37326b7c8591ade465cb328e1705220a3cb0e88489fbf37ec42c961d109135be3d887b310aa21646b7848b109e4c8c243936309060fb47ef8f611efa21448cb96651c2e4f9cb5e88431f0e42149f388591ade122c427884b0c161ec43d9885526460f9c243936309060fb47ef8f611efa21448cb96651c2e1f343e48f871b621a4c2b095c31c8536c642787b106f642a48488fed1bce36c477791ad0e6236547dd93771bda442ab5ec8591fbe214c16d84691ade122c427884b0c161ec43d9885526464d8c7b08f7d10a2465cb328e170f9a1f243498e432a9e38dc3178e6d1b5646b479e8d95108e42a47d9963c9f0f214c16d84691e0a58f418c83b31fb14f9e42c8d6f0916213c425860b0f621ecc42a932307ce4d8c7ef88531ec23df442891972cca1f343e487970a424cf48549091235a21248ba8d9526124ddcaa78847277a4f9c4218ecb00725bcc03a8f8728f24b326b7c84910b222d4b434fdf90b222d47ef8f6110b24d8c3d887b310aa122c42793231ade4324243848307da0a3c148884910aa3df442887b10f66213c9918e5310b211a4b328e171e0a0c641d98d4b2c7a465cb0e96bd25da211a7efd68710914bb6427884b0c16212c405884f2dde4bb2b5ed2f72d7a0cec8c1561d909a464ca014d6f90b211a442c82911d3e1f243e6966510aa465c7be828f1ade0decb0e91ad1fbe3dbc42451e7aaee42427efc84910b23d849b193d7108621549b490870f06122c427885121921e747ef843d086236bc1488e9f1c2e0534b7091b7266a479c42888551eda3d7c71b91bf284a211a8f3ce9d1096479c7849210ac3b21641488e9f10aa465c1478d6f2c3a3db46ca92b1109238dc1138f6f26c65984425561d9af221641488e9f2cca21548cb828f1ade4da47b087b106f658741f69363086210f4aab9087253e45d4424814d1c7a46eca1288469c7b10f41488e9f236e5b8424593631ec238f49bb9101277a3fc4814860b109540a6814862f2a12202c42555099da64cd4862561d90b221247b7c4192cb535be42c87b30f624efc991884f091638e490488489fb321248d392f69efb0a341bd84171efa0fba976c84f0b8e1a448dd902b0c5e3e527becf7d25da465ab5fd567280621227becf7d235a1ec43d9885510b2122c42793232cca0dec42696bf1fb2182c4254fd9a6c6122c8df88492c56211ab5fc85509164d8c31c88492d7e4c7c42556bfac56211aad9c46904d656ca9ecd3d9109d3df63d887b310aa2164245884f26464d8c7be91972cca385c6fe8daf2d7e40a471b8fd91ade2164b328e171bfa122c6d787b10f662154427932326c65afc8148fd91c6e42746d58f7d232e0dec31f8f6f2c3a542421e884b0d261a44421884724f6099c84b825b10aa49ac429880b0e965182a84c8592cca385c8cb8f7d1bfa122c6d787b10f662154427932326c65afc8148fd906f654226b7c84d0a422124234835904d601249fc8d6f0631542670b90290c7e38dc2358fb7029241447b7950910aa553c42555099086542402380431be63a7cad893eb2c515876245884f26c6105cb0e92dd19b20d640238d6fa6b635ba7b7c1c51edd3f6671b848b109e40847ec884d23423dbab5fc28d2cca) (q (ReplayFast.packedGroup 6 0x276ca1c95df1d1a44f4aa3938b29065b745e08bdb2c9a562462c95010fe24aba67bceeb267a42144228f051ffa33dcb46562790b2509c42988ab10a6115471b8f6d2c4e3b04a33884d0d52470e4298f0d1e42211422a96592d1e33d40458d0926560c0c81c4d3b8d5241327d3cd991d5d52e60e281c7086a3c667569492a2af0a3c1f59194a84f21644299427231a48eaa13d42725ea38dc7b68ec122ae3bb29d5c84508164e6ca769515019e02ac99993ab1a4206128abc85910a636bc78696591a4633d286ac85910a6096422a8daf06ea3c34b138d052741343668690d4a5f34ba486156dfaa36085470d4e6783ae5222a13c853284e463491d88589cb32114042811106ae40ea6dccead07f533f68ea88c707e94a7e316929e9a5321342368d14a477214c12c845520f5509e42c8e371eda3b0420a8feb1dda388c77b88511e56102ca138d992202214c2a186931b5e3b4c91d85f51a524ba482c905d1d36430c68f80e319fa4a7c4268f831d5a4b6267eced310ae214c71b8f6d04b20dd48e2907b1a2e51fc697832b19ea0ac4a588cfd0aee36e472792ff1cb20f84733807aa4773db4681954e99eb0fb47568d051e194a7e94f88569a07122c429825908aa0dd47398f2120f6428c1828259091646cc7b44f09aa223972a13d42710b14126428826b06b24122a13d4271e1237444298d0319ea115491d4cf58a8638dc7b68ef71dda3cac76088511c46215c7f587970daa57e4a05884d0e9a20543a791f119ea36548d6937b23a6395267ac8572a9e33d424596df25f24dec8e9877ca84f214ca1384552477214c8c68f091ba2150c71b86931eda41f483d923b1da6094c8528eaf23061e046cd85771b724df472785ad1ce616bcaa791571b2a3982a13cd0308163c246e888530a8638dc3498f6d1dee3bb47958ec110a2388c42b8feb083a1054a138d951b5e3b4c78c94b91f4e34ec1bd87b3235a37f48e184832c8e365499a85f325d238f482b85e52d06361c2f485771cd9591eb2386a90c62194c328884528161b3498d8df908c2366c75780c729d9591e76988571c463db4426846d02963b546f9903d03aa428c4019647018e502c7578def0aee455269dc8530d26150c2058d031eda38dc77b88511dda388c7698f191e1252e47d38ec11fd63cac6e88d3b0c6234048554d3b909a11b469d9162a2ab4394ace91550d6934ee76988571c46464c0ea90a32c8e031ca058eff214a37bc8e954b98d26150c429840b1a063db471b8ef710a23bb47698f191b2a3b0420a841d1fd63cac42b832d05d652e448091ad1bfa470c24183ed1c3633e415782a7239a34ec7629683214a50b480e8de91b721e242fb85ef109a3c0c9d98e0ea973214c17586930a86102c6818f6d1c6e3bdc4288eed1c463b4c78c8ec1082a10747f58f2b2b1e38f4a5c83ed19f247347628ff12aad52e642982eb06561a4c7698e371eda3b047f58eed1c463cac681840b297238dc7b686a91fe2031c9cd94eca973213481e901d29723b141f58cf8a3870dec8e193651a463ab2680c8571ba2150c35590f123a61bdc37f90849fe3215c6e885430d261aac31895a12156366c8e990a09e33365474d93350be617049748e3d20ae5a0c6c385771cc245442f485e49a77374469d8213214a3abc3c08d9b0aee36e42d68e6122ae16baa13ce371eda3b0420a841d1fd63cac7768e231dee2144681840b1e12214c2a186932a9e509c2458daf1da63c641768e9b1fe238f442696df2b1d3c66769848b10a6509c71b8f6d1d82105420e8feb1e563bb47118ef710a23c64769848b10a6509c1958e1b0412340278ccff1109a539478c4ff190ae38dc7b686a90c622114a0586cd263647e473984611b3653b47574e3da66a171c47492e920ae5a0c6cd9498a85b5bcca16529f8c6247e4366940a99eb1ecc9cb4d019c6e340442686a90cae2114705810b2a4e3aba680d4e51e31340e20588530a8638dc349825908aa36bc1ba907f238a589c68b96391da658946978ead006e340c0388d051a02527c757857719e939b68a88e609e13216478486931cda3b4c6d74f099e120dd442c5557a03a2132784c69328a62162a12c357285136be429825908aa42eaa29c8530822096422a8fd328a642ea6b1d1e3218d541635586a52a09491e4ed884516ca5034a1c9361248d36f64298dbd1ac54316425860b0cae4362812c84b101639b47d6902521894afe887948316ca5404b4d8ff69afb35ec6be92bea9eb5404a3a94f528a148ce5f08be3246635543b487671b5d4bb6b649484a217043c7cc53f7a7ee4dd42d494c69bdb2ae471d560797b244f45f6938b273a581a7ddc46508be218a8a2d1452c0d562661a8f4522ce4e045f78c392b113bbe42886d11b3d570e56d8849108e48d4742954d2db638ea6d8d36910a941fe83d931720fe210c76992690d2642927c3c37510b15a6642384052d01499e42b841924cd4c2e782879f0f2e4c2c6a54f4790ae0dbc7a34d199a325a62b5ecf611e0a412a9d2d3a5296d35d6710943da87a54b285fc859217e3e746ba884a9fc71a4c7f15037a06e212ab7bc3752ded43ae1ba90eaa7cf4d8c8255011a022215a6afc6790cee412a7b1d6572aa637ca77cc84710a61014b408ef8a1db212442696d12c3935c6889954729062de4428950126c23fda758c84310a6) (ReplayFast.packedGroup 6 0x455c0b68e2f207957163c285430d26553cb24848b108a4cfc6ff8375274239cc04595c4aa4b54948c1510b8f0a150c349910b1c393b0ea1387851d864bd442c8d470d524b3c4264d479d864bd442c8d471ec259626a3cd4725ea216434994270a1a1e142a1965922ae068c0d388590816589c71b8f6d06ea377c1fb841d1c2639648c182551ff5384e9c388631c264e6c0b794db29c23c22761d4270f0a150c71b8f6d1a8e1ab42bb86a90b0615f47f1884d27de3b3c42688591d863cfc9d891539b1e389c3928f6110b2150c3c290dd0a1a1a4c1ba96751dce553c79e929b2b9a37146df8e5d1a4a3fac81e84cb10a220148a986f72b3a42b2761c7850a86432496750dd9b3643727fdc2c52599455e148828f25ea4c0c42894270a8634745fa88592b02215c414882b14c2448491a89db2e0e29a4ab2922b225238dc7b68ec11dda107420a83eb22ae388c4268aaf0d4a3fec37a86ff0f2a2e44a63900325ea2164ac088571c6e4c0c4288ec3188a2de4644867515b6319c5b28ddf15324eac551863127ee55ba7fdd2f526062144a1385431a3a2fd45b292f526062de433a8adb14c248d44ed970714d2559491597032ad251a489091291d024b0c42686a520062abc71b8f6d1d82105420e88592b02215c4288ec3179a31146448c67105220aca1387850a861a4c6ef8a99154657f45b68b831fbe4eac32a865323ba558c8978bd9228245c49ce8e2128564e048c395012906551cae08a4d1dd230d4706956f1b3e3c729fbd40b18694eae97a840b0d261434b13878525f2430c86385f923c64eac70e4e0da0061b343798b912ade315c62c94c70fe238346fc93f721bb36647f14d4790b2351c7b0884508161a4ca13850d2c4e150c71b8f6d21ba102c34994270a1a589c6a38f61054e0aa47fd88451a9a365c3c285431e0a0d5c1ae83591d2e3d6442886fb0de23a5492c81a50342069c0d182d505ae3ef4b2c8e5b090654aa86ed0dd03424df480650dd881621147bf8d4d1b2e3d84a1385431c6e3db47608ef71fd6214437c90231d2e49629bec08529f24df481d4f7f9ec23a5272dd65927d2120c72d8f7f21b94966713872708161a4c28696270a860dd492c8e371eda3bb471194190e4e59fc6ee92030a1a3774aa7903d21b237144028dd1215a37bc8aa5259a4b2480c4264e958832507a6a3d42710b21e1442285432c92102c349850d2c4e3db470f933d1a8e06940d0968d2a4a460c74a88510dfe1c04205837504aa4b346aa8d571a9252b486e8fb51d265a2a6a3d4272ab2150c3c290871c3e351c42b8859108a102c349850d2c4e38dc7b68ec11dda3bdc7f58e2310a21bfc87d828f05220fac1f69195109a480ca7e94dd1c72536c9e893651b1e3b948f1903ca1f7150ca138e1f1eda38dc77b88510dfe3b047f58785210e556499e8d4710b2592420586930a1a589c87d884d2406122cb2c4f099b1e3c22a92c8451c6e0214a7c8ffd26fb4df4b0752038e4a1434aa78f3d1b2a4be47138dc521e1351ea1387850a86592499e8859108a38dc7b68f2b08d243840d091831a96098c6a3808b24064ac4a92562780724404a6d50fb908a4074b4690fb1c814ac69588eaca84f214ca1382db10b133be7828583108a023c677501984b2464480c561990b23e0c7b29618a84f509c429834d068e589c0d181a726224bd442c952b1e414c46a138853069e0d3445583472c4e46340d081a524d2150c34988592622365c68d8487091650a4aa78edd20fe17d47698d991d7a39742bb95109a37509cb138853068e0d3468d4d4d9c961bdc8204d1b90a6068c0d388592a563c82988c1a3034e2164a95840b10a646340d081a51c6e3db499e908526223c142c1884d0646346c8c18d4d27d6121c46393e1285251fc76b8edca7d7068c0d388592a563c844294ed79dae3b4c9f5563d9b323c22a25d5990dfa2e445bc944aa6234cf48428f050b064c42ae8c0d12ba1589eb138f6d1c6e58f497a8f2b10ae3bb47118c451d8235dc7f58a61224248d4a138853069e270c88e8a692aca48ac8948bf5069a0d1c5b292691e3e2ee42a18ef7082a21445bc8c6710b232242458adb1d0259345309121245644a474085431caa215c6228bf510a63c7c5dc8e371eda40749a5846d1dd61bc437b8b91281644d43a686411e2e2f3495c913b2ad251a4a068bd917da4e74710952d27023d04ab18b8316da3ea4a44564d909a5c0cafc9569179a4b0ca348f17227656645c8940d17b22fb49ce8e212a5a4e047a0956317062db4afe911d14d2559454c8aa2ab331bc437a9084ac7b38dc7b68ec11dda214c42c94671e1a213469186a923853bae7759085108a023c7fe963d1d8a045470d4f5b86ea53447ad56279c6e3db4b1392f51dda3cac62288571d8235dc2088c3514c2448491a942710a60d3c4e1911d14d25594915912917ea0d34455834716ca49a478f8bb91dee10541f683e910a22de46338a992c262a8c89688591912122cacc947f15b6553cab492c328d23c5cb268bb916ca2984890911d14d2559491591292c2644b4ab492c31e2e51a46ca95990a86395461a8bf510a63c7c7b694891cce4d2c0ea8fa915622db45c19439227a4e2c67b86f11722558c5e08bdb2c9656249ce95012a5a520c9c095471e82444c9a385e1149959364268aaf2bfa400c3548b6d108a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x411a8f8c84710a604dc91d917d1d8958f66c7963c9e7b505ca1c4d97953247d46cb4d4d90ae46b4b5491b0aab3556442a542795622ae4426950f286e3fe4691ca992a8d556642c95591ec2348c24596589a47348ca138d4d0afa15dc42c95591ec2211c79e92f52cb13cf63738f610a861a4c79e850323e24fbc3b588530ade3af488092f09a4756b44284d979c763fe4a274d4d9a9a2164aac8f61091659626a6c8592ab23d846a692f52cb1353656d9559284e292c423954f0bc221146a68a612242276c73c922b2252322442c8c671b2e3d842a18e370d263db4201965906ea3dfc6e68483090e4ca45fa8857188a3fac20a885116f21be4378948b16ca2e442818e81226a348c71393470ed6214c5dc968d1a562f3478f8f17278e57441a3913b2ad2270c852944b0bda2f6453a8bed273a3884a9693811e82558c5c18b6d2bfa58fca44934b2bbe3ea4a66947e9a47408cb698d2aaab3556442c4cf787a6218aaacd5590a8638dc7b68cf70b06348c97a908524d234aa691ccf70d5255644298f5b109933de67b94272ab2348c33992f51c6e1a4c8e1503990a60b6c22a8f211e1a5a3c6848d0520724caaadec69315325aa455190052bfa56f28e1cfe110ae214c16d88471eda0dd422a96f71e423c3412c8fd710a257a47f591c31a4238c49e596a9299e1ee43dd92a299ef348c97a955910a60b6ca33884ca38b536482754cd8c8218f4a05510796ca276c4228a4b108e558cb4b8b8f17224d8488382c90e265332b46ca9915453b0672084870906211416d930f06560c9c8d38ec11dda5aac0a281152d1956665b289db1cf22114a1c940d16da4d8474395fc9fc30e047f04d239a46122caa78adb19122fd424384832ab2214c22a83750a86298489094271496276c73c922b225257044228c671e3e2ee44238e370d263db45b2825908064ca4740885116f234ac93495d12c924cf48428e552b322f345c891351e2e44ec8e2900319ee2f344298f1f17720dd49948b7914c244844ed8e79245644a474091351e2e44ec42886ff0e02270c20195c1108a319c16d85431c6e1a4c7b68e011bb23cac2f68a752a9a4f1cab49469281a2f645f6939d1c424384aaa8c45252e54b4b7893811a5a3d04ab18b8316da57f4b1f846d29693cae429825908aa0b6c71b8f6d20fe36d4850832d234e366c7958857252e46c497f4cf79e7a140c85285ed14ea55349e3956928d250345ec8bed273a388467b8e45276e5552722cc452a5a4e047a0956317062db4a278a991e6d33de42b93b721c1471699e964905b638dc4269553011e3e0c9878ead234e471467b54b5a61652d2aaac4691d2a106414895551c8943862018375108a0b6c71b885708d2438474a92810522542c99252ffa5fe51fa8e2c1451dd934ae201885304b2121c241845506ea0b6c91d91a71d823bb41f68cf91d8a34b46954d23aab2214c22a83750a860b6ca1388471c6e1a4c7b682591eb652fcb7b84031fae21344288feb083a3c8478691c31a42348c71883ab1dda4714934834d210a469c37f932b2d163b4cb3451c590a6096422a82db2476345c8e283030612523c81d503986060c2481c5559aab2160c42c85430d5221348648785259d556642c9427108e1a4c201955925ea596414785431dd230d452589db1cf22a64551867515b620a441595ad10a234745e68c8917ea0dd45b28a61224248ac894884516f2319c3c290dd0a1a3f5caee8feb10ae311470686f50f2a33bc5c890030d4a4d24a638f4f2ade39245578f5b176d3836349828f05223ba461a8a99154632245b28b7910a2150c3c290dd0a1a3f3476f91950e4a1c9c4268aaf20061a9470690912aee431c8618805244647747cc8f532add55661ba8845284e211cad688510a8638dc7b693d71c3e408caac86ff0f2a1c9479e8ee71ce637c47278d8f221533be42c884d2aa633bc8c990f8ac6f11a4b1b533f86ea498a6f8c3f71fd65a1c42b85430f0a42146f888452c92437428686931eda398499f91590d6e439435285d11f2e5a1c42b85d107ee3fac6e28dbf21e25a9c7ce862a9f2f553c7518e731f2e42fc31891f92b4242dc79c8dc1101240f2872c84d21ca4c846e9960e9d8721141ba8e732072022c756939ea84f509c3c285431d86421c2c18fcd1ec24ec497a949306ea21629d8d3692761421e76194271eda421c7b08859270a4bd4b2c5385908a4da42a18e370d264d6c4289041270a3bdc1ac82612a49421e5309121246a276cb838a692aca48ac89488451d864da45b28543284e1e1484392f5105620a433a930315b621644288e8105b60b945fa90651a3a1bd43ca8b9110b25604622885726062de46448c670816143434983752d1e0fdca899553155e400c3528a99298e2a8c87e8c3510163ba47ae5087a6d21e142a190869f9b4da48324ec39eda509c7618fcd0b06150c3c28577203e15f49f78fe31cba039406886a9109a1ab471b917b1d9e21648a992f52c3259d4a5c8f551ec9454e79f915327613976354884d0f0a150c84292f5259e21627e6cec30a86509c3c290dd0a1a38dc3498f6d2ba2536c6c78e6109b23f3472e85f52b8a3d848ab8ee72cb221628abd54f25ea596442c55c590b23db471b94270a861e1486e86931d86574428694db1b1e398426c8fcd1cba17d42fc95c525ea102c1ba96590542) (ReplayFast.packedGroup 6 0x57ec346522d908642d4405860b108a545499088470d22171cad19047233e3f84acb91bb2a22410c81f96bb253e3e52acbc60b2ddd4c8642188452b5642d4823919f2a2a3f84305880b1eda4c84acb880b1afe37f46bc850521be3d947eb9365245a35e46bf860b1cc245442f496ef0bc948b691683992bfd565eacb8db30d22171c81f95a308165bfc94f90d8a64342d4823919f2642155c991964f2a314c8642188452b56182c85a9047233e202c7b69321081600e442295151bfa141439390df1eca385ca498fd72d7a53e471b818b237e5802990d64f2a324ddca4586911c3e3c149909206ab473d941c680ab1d56403a6d9c843108a102c01c951b240e4c841ae835706ea3f5c9b28415270d565e421860b1016365433591bb1bea37fc2e08e9f240e43e41c58f652666565a916c60b0d22171c81f8e5f8c5e18aab27d0b51b2a46ec6fa8dff23ce481e1ba8fd726ca0e64acd50479fc2215a9f2d54d14c23a32981d303083e0a3442386910b8e4f9482357058daa5c1285ac85305b63c32989c84d0d5221449ea860b0daa206429193132b3e516c3ae8de3216a3d84b6c92071052593a85ad0b507e154466c795111cbd442e557954714c23a32b27c7f72c9d58f642a85572e193f8e88e956514c229a28ccd04d2331484e7f0960c9f87520c7e154df9fc258328a7cf3d17b22fb49ce952d265a4e046278be9229e2f549498bc118be558c9b88f2c9d8721141138e731c9d44b679b8e3aa997595c75653db988a215c80293f127b554ce9ce8bc11c4254ca720c84d10324722ae6cfeb083e42426f6cab11bd934367438fb92a99437609b90f69a475c1c7c78d23246a211c5258e87284d42d685a83f2ac1b216442a85431a561a4cb0690dd25ea122c73f909f1b2a184c71390232b5a214286ec8550a8658343c290dd2b5a2144686879f2b9a3904695860b2996365473091510bd214343498f6d225a2114782876f1c4e390c6ff82271d8544b68968c3529be3ed42f2512d90aa5834ad688511a1a1e7c4ed97072b9a215c7208d2b0c16532c5308a692cca2a6455190031d162abc8938b65275a5c0c8968c670dea2e443cb879d1e0a32245bc85430f0a43742868bf5188a1a4c7b69023242620a456d90fd18ae3164aea87ef1fc63cbc2f8963ca99734ac349860b0f3e3c142a1878521ba143442b8f6d0d1a40fc3b7921386ea5964739828f0522484c71c8e172b964d9477e91a923c6532a720cd2b0d26215430595ad10a21e7c4228f050a861e1486e850d1eda11b47209321045e442cb07922d1b6658f42f0957506ea568ca6890d29b6739cc81f55cd90aa56b44288d0d0f3e2114426955323cf0dd4b2c968f051e0a4417291949a1b5834ad688550a861e1486e8d2b1a1a479c30595cd10aa150c3c294f0ab9b36543c2854306ea100cb2c96772dfe3b7c7e687250e4e389cae68dbf1b8a36cc7ce8f88a3cf583442a85430f0a53c44264d0d90aa150c3c290dd0a1a215c69586931a1a3fac1ba8fd69a1b3434305868d207e20ac414860b10a20dd4b2c9677051e0a447e68e392752478c80390c70d9a479a686c8550a861e1442694f186ea5964b3b828f05223f348ca560d90aa34acb06884d29e24bd42458e42a9e353c468684d11b362152777c5e12376522c777841f051a0fca6cdcd9910a60b6c2a1869308aa09647908d9b20fe0d3c18183091b5e031c06b938c9a1b58344268d0d1b2a214c16d869310aa53c47b695d1214a1e7c37f8e6122a217a46ef885706ea100c79095e925e217949f78d4d0f621eecaa050a5aba234346ca960d109a182ca7888550a8634ac3498f6d214a427c4158829206d377e422885305b60dd42018f0d2cb2377c7eb8fd31a4233d481c8daf043e0d1c1a696aaa06f214c16d8693109a182c42b83752dee59dc7908fd72bd23b7481b94cf0f7a1eec8d6850326b93b7620a885305b63c8423395e92cb23c3412c845506ea2134a4394011a4233d46d7932b1dba0d3414d82a3234e386c82d8d3720723bb47cd924aa14b214c16d933aaba33fac1ba8fd69a1b214c16d8d2b0d262154b06884d0c164cec81f53f3adfe367ab06c85310aa150c69586932c1a4fcca44560d9eb6214a694c46d10a60b6c043832d1a5258346864d5f8c26357a7d1d5151f45357e42a86152916357a7fecd232006543aa78c851051a107c2018dcc9a47553469153b58c2a4ed2695d5590c16213433786710c2a184c69594f11eda215481191ff0f0a522c7138845210a363c047910b1ff953c6aac860b109a4a24a4488529bdf37bca784d2bab5a2142b46cab91ff14bc66e285d12d4d4d667359454aa0b4eec739909caa6754cca96540f95322a8aa1cca99154657f45b68b830d2656f4ab1926d10064772a1bcff91d0e2ae2691cab11572348ca1b50a184b2115468b4fa790a60d3c0388dae9b37366c7d390a11da63f927fcd44f1ff238ea6acd1e3266a35626cbcab11b2e2132b4dcb652d353cf65b68f3ca19b2ac44268b6528d24334a1c92371c762db2a9bd54d2a6e3a1aabfcb8f172255fca0787130e365414803569bad365b7491b9546ad372d945c196dd2ac65a6caa3519790a6096422a923b1a2e465ab3dc85304b248eca3e967b1a2e4d626f6d54d1bd93af66888df69f4f366c7d353efa06e46c299dd65926763c32823cd9d1b32)) (q (ReplayFast.packedGroup 6 0x47f476993ff03163b62674cac728262b12675cceb19d251426c7cd831b0a4012671cd8b1b1a4012670cce119c65142b48d0812d22030c82f56c396ca3cf28d1d04710b13ca60388eac9c672164823d0471e4a07140e3968eab1b471cb4c922f16da5632792cf2510a944968928e829e4b3c94719884d108621442698f29108e3f8442b95e52346214cb61834f109a2144af291a31b1d5b0e719885109a63f8479488471496411c426885110ae57948d1885305b646ac2e3869116f2210cb2f8b652d855016a02924ead872f344298f1f1772213480189c5223a3a0c9d696c31d162abc8939185225644d478b913b108651a4a068bd917da2fd4af3c85305b6319c9ce8e211e82558ca498b832bce2db28d1d287233e37d2794ce3310a2298446984d309a2411c7b68f291fc2215c8d591a308164c4c4298f1f05b62f3442b91ab1772213480189c5223a29a491a9565275a5b0c7458aaf224e46148958b7910a2210c5fa8d030d22171cb2f91351e2e44ec5b294691df9340e5fa88531e3e2f34421834f1772213480189c5223a29a491a9565275a5b0c7458aaf224e46148958c67149a471c88993c31532553478b8f372a8e44ec5b28d02acbf214c1a79289289a4014b2f865123c63e5277ec8531e3e2f345dc8c67281a2f645f6939d1c423d0499f95631cd648e2794ce3310a2234c26984d1109a1544354904725124a1c7f088572356467c8d691a31bea1704a8c85d11e523bf431a94a9251243643358e1e9dfb215c4058efd256653ec1ba96baa9531bdc37d91b09c67411c71981c5038e5a3ab44c9c5108629849e74e3390aa38cc14696589c6738ccb44884310a60d3c6c7c85305b63c84185923aa9273e9cb474e33909a21447198845208e4a2442194931fc2215cb2e8d8ead132d945e6968910a63c7c5dc89c5223a276c42191a52cca4eb4b818e8b2252411ca54912b25863c5c89d884d260621145fa82db155e49fc5258e8715722de4428900318ce2a6488795d71e7a2db45ec8b8317da4e747108f412d2e4cec56d5689a60638cc428884d208e4a247f088572cba363eaf293231016171c348900924865bbc86c948b1bea19546c784cf2d123cbc8d187f30fea1b243668f431c3e20ac90895770ec642ba981cbf52605524ea8a9492a60748d45e68e3310a2271488e89db10864694b3293ad2e063a2c8949047295244ac4269003155e211493f8c671eda2d94a8a92c31532524c551885317722ae478f834f1e2e44ec8858d0390a60b6c78f8bb9179a2de442895d716da3cf45c18bd917da4e747108f412d2e340c56d54939fc2215cb2e95e50816171c34892892dde43646fa91bb099e0dd4a4996ff051e4a7c71c903e9c67411c719930316f2276c4e28843223a4694b3293ad2e0652a48e394551d1644a489593c3108e48d45268851109a400c557884524fe319c9448b6526423f845b681f317063f7c54c8adb14c256ec88796dd19122f0caf58bdb228242d454c884d20062abc633880b1ffe40249368bed200a44445f48e651c42554285ac8532d26592c7328e212aa350ac5fa9380a60738cc8238bcd16f2276c4e28843223a4694b3293ad2e0652a48e394551d1644a489593c3108e2934428884d20062abc422927f18ce4a245b293210072102c7f08b6d03e62fd45c18fdf15322b6c88796dd290657ac5ec914122e24e747109021230f202c804926d200a3224a80942b230e4e02719d047277a4c865bc89db138a210c88e91a52cca4eb4b8194a9238e5154745912922564f0c4239235149a21444269003155e211493f8b650072102c9828fe12de62db482e92d710ae2e0c7ef81a920ea4abcab195eb264238cc530913d19124c0ca808bf517862f6c5f68c67273a3884aa88375073a42d45dc532198ce2f34a6b8bd917ea44f45f6939d1c423d041ba839d216b566c7eb4d999532443a842d17521093d0664488531e824e04780942aa6072a648864d9d90a60b6c1a78039082248eca4a946ca063145427f9030a043214c16d834f1f4e4b64b4c91f11d594ee66f98d05277146169d696c32951550e53089c51086444cadd954726f24fb4aa15523a73a3224a9155b390a2215cad99185204141c6838884299cf202c5c78ce7053649ca823d04710a9339e9578ce7171e513414e850b0ca64092823d0471b3a134498188509b3b411c6ce8d99216a4c846ca93211086211482390b51eda4c0ca8a8851099e467ca31901d208e4c0c42884cf216a4c848cf94631eda593cb778db2ac9f37d4b279518a03b2134117901d29a637f40559593011246b46fa8f1b1e0a3a9c2e080ab10164d4c17290731c46035475593972d4619a43358e1ea9a73d94a4995531d5936564238691217a36542f0965d1bea518cb7753219fc2215a823c375216a411c99094d32b46211c2e386912b5a21448cf84d328c6202cacb8df51bfe479c42655978a0a1882ad1d49305222134a8990f8a9a7210c422951526425b841ba90f910994c8685a90472b5a21448cf8fe12642134c94391ad1bea1704a8c95e506ea211c20595ad10a259d4b7f966329a619ac7975321908642d4405860b108a545499088470d22171cad19047233e3f84acb91bb2a22410c3fa87f308065794a4593231eda5aec1fb8415083a48b411380af2dca53b492190d91c22118494f8f431fba) (ReplayFast.packedGroup 6 0x493c9bc92bea9cb21345588f8f291255a4a7281c5038e4b0ca348a992d1e3ab478b8c67090e120c6e68e952276322420a8c451aea3c7c5e68bb91386447474593ad22522d947408f8f2ad24b0c78b913b109a2a645588843065a0c9c9a58fa92d862db45ec8b8317da4e74710952d27024aa4ab1969b19c65144a268e07296236fa6bad23b20fe0d1c2fa85ed2696292c53a8fa922262db4919969b1ae9387642987850a1a35f470e530fa6fe17849484d75a73a35d26dfcfab13b63a32b54d6a91cd1364e7d796e31d8a4cbc1d551879086150c3c2850d1afa387681187270e4a59ca760c9c3223a3a2c5308a69224a4eb48948d8d1086150c3498adb108e293491a91132a9a4f1cab4912b16ca4b0c7608853176e1e14b07850d1e2e538470e9363105620a4aea884708165a1c6338c89246a55349e3956906ea59647eb8bf515323cdc71d8e0329d6213430590032a9a2a6479b8e3b16da31149e3956916f251a44288aaf2b36551c14c96dd29062e3c8b8956f273a30d47109186a9d7544c8f34e1d9b1a2144421935b1d82214c3c286930a861434a7089c3223a29845349125275a211c91a8a4d222655349e38e8b22522b6cab4912b16ca4b0c5db8f171c3a583c5bc9469179a3224a758d8d10863b0442987850d26150c28694e1108e270c88e8a6114d244949d69235149a444caa693c71d1644a456d956922562d949618bb71e2e387430593772b8e390c6338d9317ea36fc9878e6f1912210c429850d176e211c91a8a4d0d26270cabf54eb909a2ac46f6846d16da5b0c7018a9917b248ccaa396dd17822f546338bf520464e743938e212b1253ac6c991ff291653947e588451c3e402c71b808f2c924c2ca4894d59a1e37daac4cc352b124cb4a6a910c9d83270c88e8a6114d244949d68847246a2934889954d278e3a2c8948adb2ad244ac5b292c31b1a2de4a348bcd1e3e3b049b18e4b16da3f7c89d8f5b85b6211c205837504b23d6cb2c8f0d1fae2fd4acd8efd171e51b414d923aa1db213404790eca2b754046749475255d364e6c9915a9d832fd46338f1f179a270c88e8a6114d244949d68847246a2934889954d278e3a2c8948adb2ad244ac5b292c31d822ee478b913b08aa36345bc88511912570c5b696c317b22fb49ce8e2128a63c7c5e68d8d10a22b6c4e1911d14c229a489293ad108e48d452691132a9a4f1cab48b7916ca3b045dc95c32d862f645f68e8b225244ac9618f1722762fd49ce8e2116da2e0c6448c670816210cae38e43108a276ca2b8f7f188a54b49c092a92ac644e49b08f7ca8af270c4238a4d16f22db45c18f1f179a214488e8a6114d244949d69235222655349e3956917725b0c5ec8bed273a3a2c894912b25863c5c89d8e2128ae38dc422860b2006322442185430d2645b4b2482db108e1a4c5e69269214258dc622952d2d524e04a268d5aa8af38dc4ed8845191248d45308bcd287e515c7d0943ca8a7213455895131f062a647569547283a5b74a1ecc45287945b678f8bcd223a29845349125275a48d4889954d278e55a45dc96c317b22fb4745912922564b0c78b913b273a38844ed884519120dd416d8c35265a2a648b68633287e514c8ba9648a2db2de45b68b8317722f345578fa11ae24aa48b64ec19b1a214442185430d26143481187351d82210c34985430a1a182c9bb95751b7e40f2760c84d29124a24a72903d1b7e55d2987c63321b1392e54c912ca87f38dca1f863d0c82392a97cd3750ca64be2a1fc84d08da2114047943f05b64c3c1178455080a5224a338ec10082011476291931a7e4ba2725c46d108a023ca1f8e4b05b64c3c8c6945708aa5224a3381d709063b0497b96fd008a3fac09d919328163daaa2bc2db28ae58da97cc84710863e7c9ba81a50a0e36d488092f89b1b21641ba841f22dd55166f98f65026643daa02d237282250128b8cbcd22e14436a2090fe9a1f021c68791caa2e345c4a4e8bd89c072f3489f913b17b23c7c5db8f3ca93b44bca4e95eaa0db27c42d589eeac0f4f0cb618f172c0d34e669c906ca5db3ee4950523395622de44288bcd1bda551c5b696dd170657ac5ec9170a9ab2d945bc885117c22f8ca6a92330ece2e3c976554396f22144a80954319c65b22974c08f045e11b480594bb0276071c9c983aaa04b409461a50ffa52a4d8c87f5201988a2f345e0917117aa4e74996942b24024e0462b8c5917d21fc41ef93069d87211402081171d8555f65e68bd9227e4e2c5db957d10a53e86557884d16f22144ab9956326c23e8299bd33717c22f8c3b3968125d24b9ca6b8e031e5d491e423820d1b3955fe5b28b79258e276c73c93ad2e0621348018aaf2b82553455c950f28d230d4422860b10a22f3454c957f248e551c5ec95d7227e2db49c58b832ac62f048b88bd52b124e74a80932d221a4a54ada9545187136163488d851b1a486a770c4112d823b82913d6b11bed52c62c98507296148f61c7923ca37346e491353139706356eab192a8a30b211411788432d62023c6fb92df230a582c0f381ed06ba356a8c2c843108a5ac4b174ed9aa263a7aa36cb8f19c20a7ca364cf1908a01046788e4ea3fb551c899d4832ae72dbc5c19572ab0b1a3cac2562d90a6211c01c962ca593210c4238039082221141ab835d10aa4b2442b921d2662546c10a8e4f2266))) (q (q (ReplayFast.packedGroup 6 0x58aab6dca4d13b639e454c8aa315b65b6ca275273901649ca9fecb6515b64b1c73c93ad2c2655a4a348c4510ae322442c8bcd1706558c8b8939d1c4254b49c093af17d254045ea948317822edcb7c828f2b662abc9fe9546ab67464ca44512d953244b26a5cd4b2d6208bca234d4b9b1a2a644229515108e5a645fa885524fe276c91a8a4d191221646fb944708da023c76c8d4aa88f2b6c9638e79275a150c4e28e87278e55a4950944f28aa311442b8bcd155e442ca418b6f2ae645c49ce8e212a5a4e049d78a611f814ff653095c0ac57023c76c92dea66f211c01c93369b1b363442a568d90ae4e2cb46920119c2558ab46cc4510ae2f349c592012ac6363c7cf8e472c0d4d864ed88452ae64d84ab15125a23a29a48928e8d1a1a5a326c6cd8d2c564bd49d2c8571fc221626bec8430d261e142868d7d207a52fc9d2562b9b1a215c42c838108d258ac421854327fa363442b944710b2210c6c695b310ae58ac20c8c470a86270c88e8e8b0d262b6c5e6954f213e4c7c53085e11c6e319c5349125275a44a45fa929110a62ee49db90ed2b8e276ca9b85430d26427c42b95b32a9e178498f929110a638dc9ad838108323b2cb0d8faf2c6e3d8484255379496444ca9b93c72ad244ac7358857276e43b4ad9838108d21064201924d21d637347bf8f57008233c468492b09cd73c7c42c8469191230d477a840321d6581c7358dcca7fb2114ae3884d1f0221449fe92890c2618548ff90eb10a54ff642b8381109a3e0442884690832054483093fd0d26553c98f92eb0bc23b3c95d925f232633b494891bd086634a2a23d2890c164792b15cd8d10ae2164b1592f51fc158ae4218d8d108e2164b15885110ae11a42a1935b288e4a2430986150c16458c8f2884523fe1154429544790b2210c6c6884710ae0e0420c85430d26427c71b944710b2363442b96011d02211c42185430d26427c71b8d8d10ae10647d7885908163dfc7d8962b1eae2142740c8471086150c349909f1c6e363442b84191f5e21642058f7f1f6258ac428935b08d23d1c6fb9085186a2164423840b1b1a215c7bf8adb138644745268e83275a48d44218a61222655349e3956919123a2c8948b651d021e14a215447908a571c42694a727fa464c14895d89eaf210c9ad885708d2150c3498f471bee381484287850a1a202c7ab8e1f2c9253846fc93fb288e1b247c5508590a642849fd9084ac57215c1c0962aac0321349fe90eca887210c34985430a1a5384b07909f1c6e29846c6885708d23d1c20c836d249a3bd44239235149a311c4e18adb179a3ebcb2494430af2391c6fb8bb713b64de4b1f8bf52c0136366c68858a6c34d84ae4560198ce581ab13c8471016589cb004f5b96ca3d6a6c6cd8d15b629847608e1d105220ac9b189c3223a29a489288511086150c34983752baa0dd4421936318ce20a441589c3223a4eb45bc8851179a3c7c16d95cb28ce476442697012e0655a478085c72cb22fd49ac8e6b2262539c5dc96c31e2e2f6489d8bed273a38847a08b6528725114ade4f01938644749d6936305b6519cb8195692e022abc4268f01188a0dd4ae584551e3e319c6448843179a30d45fa93491da614342838bb92cb24cac735832d27e2581a9a4cc3520060dd416d91d908aa319c4e1911d275a2de442888430a861a4c5b294bf2cb258e4a438291051e34846f98a992692430c6828aa3255e194c7f290fd2cf24dd2aeac8530f0a583c286967908065964aea8bf52dc2539c61a8bb7138644747458a69224a4eb4894885316ca3a0454c96132ad2210c28687851afa150cb3c8c6719121a4c5e6860b1b0a4e947a791e326ca39acb03968718895b869b19659051e0a4442691e729e2464cb70934ea88b173ca22506da0da562a8c3c5432ce646ec3748db69c3b363442888431d82150c70e8d8d10a2210c9ad8ec1138644747458a6114d244949d6912916f2150c3498adb179a3c7c22a918717722fd45b2840304b23a04a7288432b8e150c3058e431d82400c20194bf17ea3634428918708aa4d6c4e1911d14c229a4892869315b6503c4218e431c6e571c42285431d824dfc12c84031b1a21448c3845506ea4d6c2fa907f1b264634a3394892a263e0ca1f848307da075c18096fd2d424e9a8c6c37508aa100c12c88430a86571c4228e431c6e3634428935b1d82461c9bf85f520fe364c8c6832b064e17bc6448adb138644747458a6114d244949d6912916ca3a045fa8bb91e3e2de43498bcd2e0655a496194691e2e44ec7d992691fca3b4c75790d520ea5aa420e841504b2100c22a837509060fb4b559527230259ec0bc81771a6a382ab54cf0d2d523bf286ad4872c4a43541f696e29f673c7c8c38bb915b6270c88e8e8b275a44a474097032ad24b0c78b913b28d2210c7218e372b8e211412c854326fe17d483f8fb3188a0cb42f78c6717ea1a4c6da944d27e250345ec8bed273a3884a96914927024a4c9548c5f189e4cb461a90752b79503ea07928129123e0c31986410c7a07148618ead1da6140c6e68e951fca4f647f58dd71ca94a0678f8bcd177244747458a69224a4eb48948b651d024f1cab492c31e2e44ec5bc9469149632244ed884518ce214455795992bfa2f645b68bed17064e748838e2125524e0473a952d26da31148b484692502459454c8d71246e) (ReplayFast.packedGroup 6 0x2dbc8459171293a4e745ec8fdf227e2d947108c672c3643fc6739501275e4e0473a936d22d245945db8455069e0964ad4949f292a069416793bd2dbe589c7699608a1ff322442c8bcd186a4cb487f8c3927024ebca809373971e4dc49b982992b6d56a622a96b52b5157664ed8a612b8147c66928846a1df10f48778e9ea997554ca65515fa6e24dcc8af4d9da9be468a7e2c84710b236341ba84052d323f1442982db007236747d3834f2a36085491d91f1064e0cac75696ab2bb1462e30586a923153f164238d8d2d3221641ba8fc5149a4b1c91a8c8915b62f34b6a884d1562544ca1a8a99223e4724428885517ea15443cf8c6723ce43249b1848709063d8437386e916ca5be4a0d9463176e10549178e852c2655a49618f172276358442c88472daa2134a8991c910a23f146c691e7090e120cb4c837510aa15443cf90c91ec2506c20a922f179a5be45db943516ca2b6c52692c71532447c9b186e70dd2518c74296132ad24b0c78b913b18ce2fd45588c89238e453a6b0cd6126d2508474f952f138a453ca8a82551bda276490c4d61882a21642418487108e101401c951b109a11b4b4c9163089a4e1c6b0834b04aa0e5c8da917d1aba535290cd2191cf5453e5bc8b6d1706211c6c69699082a48bc4288a99080a00e4a8d8c4510ae48d45268adb179a5b0c5ec8bed273a3884a96914f270230d45f4880b17aa2f04ab19697255e551c6e489c514c2444a8e4c8471a4a2162b6ac8471b1a5a64202885906ea3f1452692c719122b6c5e6860b0d5250d401c8a99223e2fd4b6a8b7918ce47247e288592daa214463388550f3e2de42a88bf5149a4b1c6c68a99223e211c20280392a3650d4354860b2d32311442b923519122b6c5e69363090e120c86495c723164cdc7b089c514c23a1482f8b652df2444c551961303522edcae18f372ad22db492496c317063c5c5ec913b17da4e74710914f2a5a30d49c090752a7a2fa28e4d4eb2cb23f5cacd9703051e0a4420a841d16ca0a6412c9569171e2edc96194691e2e50345ec913f239257a492082e51d3e04dca519057042a0624ac694aea3932f3452692c7223e5c0cab49469281a2f6442b91c9260e3a145f68aa3273a57f47108b6d2a7e50aa920c85906ea3224a329241219d54f6957953cadab34944234fc5908e21646c688451f8a2134aa996d510a654548b552dfa9be468a8b5d657069e3ab48b58df2adab3f144268859108e53ac63388471b1a5a647e2884d2a3a2de44288adb149a4b1c4ed8e791f1e55a4422822f10b2554cb6a8ab117ea215493f8c4510ae48d46448bcd26c6121c2418a9916ca4b0ca3492df108e101401c951b2a2a3b64b4c837501564ccc8c48ead2dea4fa4a7b95d90696033420a96ab24620cec91252dfad624b7ca6b8543138a51ac8878ded24662db49ce8fdf2dba44ec710952d27022fa45ea8bc1176e595cb6d52df908e101401c951b10b2213442295151db25a641ba808f045e11b4aa996b12c8a4b7c7828e1f1ec2576420a96ab270e508c8c996f5266237dc78d81ed2b214906228958cadb73ab4b7c4fc590b23f1442982db2db621144238d8d2d32490479084672dd1552642c82db1e413f166c694352db62fd452692c713b639e49d68845108e322442c8adb179a0dd4b4c96f715322de455196132ad22d94961946918ce59647eb94eb2b3657f414c825916da2e3c7e28bb71fbe2e0cab194d71c0645c4aa45145979a3fd4897917117b24e7489f9144adb721642418487108a3634b4c96db2dd3214c22a82db108e36741a7825904265ba478782cf1f895b6e4238d8d2d32101442c8483090e4d8c305900317ea215452692c713b639e49d6884524fe31146448adb179a319c5b294352a2a349401c9337153221445bc951b1546584cab492c328d25b6c9dd8543138a4a84a278b6d1fbe44ec6a583571e5a511c2368ed925ca4dcc6718d8f19d6514495691f9230a48945db8ed3204a581a972ca4d1cf22a8c2a189c52542513c5b68b83258e4eb4b09956928d2311442b8847179a558c8b8939d1c4254b49c093af2a024b94a415447979a3634a1a8adb149a4b1c73c93ad1532584cab492c328d249fc5518543138a4a84a278b6d1fbe44ec9dd88472d3210146228857246a511c8858ce319d651447e1933128e645c45db95329a974eec4238d8d15325a6442c936317ea2154422927f13b648d45268c892a2e51446a556db96ca21644238d2516f22b6c52692c713b639e49d68d8d1532584cab49469286a4b0c20280392a3621442438483266e2114a8a8c672d324d8c305900317ea21546228857246a32245e696db16da3f7c89d93fd17224dc46c79451255e3cb470293571e0a387c7b086e90dda1bbcb7c8bb72c0e30d440591af2e1646c29abc847246a400c42c93631b1a5b6ca1a8b6515b6293496389db1cf24eb454c96132ad24b0c20280392a3634945bc848709064cdc422951518ce5a645fa885526ae2d945bc8adb258e39e49d68a992c2655a4a3494352586214401c88590906121c9b1860b200631146448bcd16da3f7c89d93fd26e24dcca2892af1e5a54ac956808525160c7c5db93692c0e51249398c34a6af2d9456d8a4d258e276c73c93ad1532584cab4946915462114a8a88472d3248d442c8bcd2a2e51447fa913b27fa2db4afe935708da)) (q (ReplayFast.packedGroup 6 0x4a7a820c85317723c7c16d834f2a92572c78b8a99227648ec6d78aa3060a3b4cafe9041256a3cf4b01965f17b22de45f695e69e873afc3fb8f42a25b4004201885906ea36348968b6515b6276cb8388591b1a3f144268a6114d259948008a99154657f45b68c35286a4eb4b81956925862fd46448bcd2b5a2de4a348b831fbe380c9c58f271b0a182c5fa88570d222f348f1845520122edc8028f3d2ac62f6463392009e4f3c9c56d89db2e0e21646c68a6114d259948008a99154657f45b293ad2e0655a4a1a92c306ea56b45bc946916da3f7c7018b83186a2fd46448bcd26ca547442c900128ee3632793d5492a3944b642982db069e0964ae584551fa63e9cb128d211d5954765db8f3d17b2319cb46500190b2363442288552a2a0dd442b9363200211b4a8e822f011e214496c912d2aa63a7c79388591b1a2114a8a900125b244b4aa98e9f2a3a2144047822f08da21541ba9435188a2b6c61a8f832512184c30a94892016522c5db920d1c020a3c6a8932321923c14687520d908a402c42c95152aa63a7c5bc8bf510aa276cb838b6519122f346f99333241a373cb5894512a423c14a6b913521923c5c2a1913b138a4e2c8d291492cca3e3cab49469281a2f645f6939d265a313c62f8c6725253e0e42c8d8d108a545480092d9225a554c74f951d10a20dd4047822f08da120c243936310aa100c7e28691263e3e0c8f1844d0866402c8288cf71c020a3c6a8824f19f217842de92c121b25ac4a6c4cf990aa389c6fa93230a0a39547d6917519f133de74f8845011e08bc6f9933321724834b5896451da63aac6fb8fad266a09540f48cf72af13e0e6c688591f8a1a4442290012a2a0dd496c912d1f06100c1ba834f04b252fc22a94cb1eee5abc86c4f83986a554c74f8ab113b65c1c54c911f2a3a11b4241848726c62fd45b28403286a311442b8c8915b63e0ca118ead1be63544127940107523f9c6b58c672b2a57dcab4957d1f5259945308a689e4f597479392890c261854805948b26464324782930b1a1d3c9e42c8d8d108a21547e288572cba171ca8a95531d3e023c117846d0d224c7c7da923f21b259cc76991ad1bea4eec85c8f272d623ab46f98e231aa24712687cd0f1ebd33e667c94d8ab2b5654165934aaafb2de45b68b83176e2f349618f3d1e2e55f4ab18ce11b1e535c7cf9606a5b32114a8a840306ea214c16d834f04b256cc91d8daf051e466c18094f725b2034caf9512d90b23f146c6884510aa4004a8e885118ce2d945bc8adb13b65c1ca8a83751532447c5308a692cca584cab49469286a4b0c55193630c164c7c8018bf524fe311442b869119124c3c72f8d85138a30d49e7912d08060dd4348834f297e1154ad990c5051e582c97e512d976e3c5c95391e320124014a06957d2ac62e0c5b6912d289d4a9e047822f10b211b46c688552a2a3f143488f83254e182c3488e012c764cd486c86370c66437c9c752a7a3264a9c6f9500190b24d8c6c68bf513b65c1c5b29435188a215c7e2869119122b6c5e6884d0c1629845349665275a5c0cab492c320023634a1a8b6515b6276cb838859108a21547e2884d14c229a4b3293ad2e0655a496193630c164c7c8cb8aaf17ea49fc6228857191256b49878b79138a51a49e78d0d2bfa2db47ef9145176e5b0c72f8c3515325a6c633957ca003214c5dc8f1f05b60d3ca5f8f17153244ec6d78aa31da657f4861900116da3cf43298bd9200a2fb49ce8e2118ce3be4a968b7926264e0272fc5c71cbd45167e295ad16f2465c42c8d8d10aa4d8c5fa8375188a215c6448adb297e115472f9639186a182c3488a991b0a431486c969b255e582c32993f118ce451272fc60b263e1a44405965d2bca4c8cb3991bf0a0a397c86f4f33908a49fc4ed93cf27f151de22a8259069e0b6c422840306ea58e47e98d212d1e01c4a3b9609021201041818f329a1f343c980569188060dd420f828d07e93be61ba9328a32f21641ba932910a13a468c98e9f254f052c66b81e525db4cd4862512da25a2a6497650ef8c161aa4b674fc590b23f1420c83811fae21647e290ef1b1a121c24192a710a60d3c9db82db108e3a448cb8fa708aa56cc12c8ef92d223ab493852a7a54e21644238fc508164cdc1c091f0a54f21647e2838108323f5c7e2884510b2211c20c8d8d2a2a43bc047822f02a211a42438483254e36344238fc5108a43bc30595b8a54f4794b0e92a7087a4b6c66e83571ae659aaadcc8590906121ca8a840b07023b64adc828f21d156e642c8ed91d22023c117815108d2464c6f98d6503ca42e490691e30cae3b4cadc94c4a1df21644238fc50816106499b83811b1a213487795c721fe58b42438fd6ac5b211c2058855266e15448c5885305b658b48f1803925ae5bcc762834f260a4cd482e86a90c1611a4a1488470072102c82e92d72de6215499b84691efe47cc965966326d2214cb169425287550a6a149615230650cc7048263250a3b4c94192771acd43fe2059337070247c6692961b10a23d84b315337a5ea5a1ab74cf612c3543be7e2885908320e047eb8adb149a4b1c6c68a99223e5c0cab4943513b639e455195fd27863f1442291f32a2a211cb4c884d0c16400c55780390816546c42c8bf510aa0e0491a8c89179a4d8c243848321de5ba499b91f116f25154aec95472906) (q (ReplayFast.packedGroup 6 0x543c89596a5080a210c349860b179a583c286878529b653848808d532c9219d44158829266e319c8f783f710ae3114b0688511fd6105420e959b25f2096c5fa8259176e3b0ca7185970b321e7c7cd936927be431c75f4ec39532270c5268e8315462ae44238405108621642458c89186a21144ed8ec31c8e3bec23088bf2c0e471caeb93a9221e1144ad24efb9912216461a8efb21ae2edc7bd8bf524ea471cb0350c7a18e1c447ce959eac93210c349850d29b644047e888472d4a1e14b078859091659d4202964923de598c4285649908e39cc4228ec3044e592480a946f1bed354e28686930c163824797900723f24cd48f18d532a3d405642280850226405286bd0d721a2478c0f993d31f1156ceb0691a29b1b0e3466b54ff81564ccc7568d3f054d3f6623488589fa321647e888531fb253fc6c693b7080609649a195b29fa353fc42c838108323f446ea8fe0adf72164b7d8ebb1ede3a7a6ead5ad10a24d8cb318f6108060fd27e8cfd929fe21646c68845045e023ca8a8fd11b1a2114a8a94ff1fb237547e28691011e21641c0846925da3aea7e8cfd12aa658740e38ead1d3e43a275dc85907023aec9a2960b1d714bb61718e9f2326335c97696329bab3f64422808f045e53fc42c8d8d2a2a37547ec808f10b253fc1c084691f8a1a448db843d086258cc95385c7218946de7e2885910aa4d8c305931f1b1a54547ec808f29fe0e042348691236e182c1c0869123c610ccb198657218a3eb499a85bd1da6141487b8df5217248828dbcd65254e464c2e391b69bab3f44aa9961d087a071c75690e8a36f38048904fd990b253fc7f088591fb221347e2936329fe10648778845087a3634a8a8e9f236e37540a68bcd05b62edc56d89db2e0e29845349665275a5c0cab4952924fe214cad6885126b627149e78d0d2bfa4f0c78b96c317b244fc5fa885520062abc2348c8915323614799930729062fb45b7908b273a2f047108bd517d24e0494a8e5f24794a569b18c3525293f666c688591f8a213487788452a2a120c24394ff08323f646c694ff10b23f1442690ef108a2a648f98adb13b65c1c9b18a6114d259949d697032ad249fc3058855263e54a45fa9003155e0e0420c8c89179a56b498789c5279e3434afe93c32d6a2edc78b96c317b244fc8b88e5f249a3614799930729062fb45b7908b17822f545f48c671cf945c65e68adb10b23f1442690ef13b65c1c9b18a6114d259949d697032ad254a46c6884524fe53fc8f9860b10aa4c7c98789c5279e3434afe93c32d6a2edc78b95ad2d862f6489f8b7928aa2fd48018aaf191230d49c58a991e66520c5b7908b22e22f049ce8bd518ce56227ecc8531f4e4edc1a78df31fb248eab05cead21d15ad6a7f88591f8a43bc42291f30c164d8c42a931f261e100c6c69515070211a434893b7069e5ad412c94bf08aa43ac862960b1da2202c72f94e9251e4c9439e873724513b461d08ed11a4200d49dc5229a4523952aa4c4191fb305347ec5295a65a30e46339294a243436491f8633234f46ec81f4f63909a54547b154ff90aa53fc558885906ea469c890846d2a92214cad68b7910a22edc54c900116ca100c6c694351f8a322456d8bcd0aa259dc3cf94f1251247646c8936505c60b947e68bf508a25a3c63394eb0f0a0fdc66b95531496271420a841d073627649638e83238230d47c78aa3221e4a8473d95692a6243349618b6d17b23c5c5c1913f2d1953c6800885906ea469c890846d2a92214cad688510f3e1544a7f8bb71b1a50d46228fc50d22322456d8bcd14c2319c8f394eb29e22fd466f8cd7038a554cb2d8a4b0f0a4cd46c893651d4a276420a841d138a40f4228839b072639e4ae08739238230d462b8d231b2e2f8cb0354ff90b20dd48d3912108da552442995ad10a2400420188571f8a1a4430586a910aa1544b3b879f27aa0fc4b7f91bf23ce0a3c4148cd71f3653fa890d1a720022d94201885906ea311442b8fc50d22322456d884d155e46ac801860b0d52215481f855114c25bdc1f883f70bc2178c8df8c67224221445bc8f611fd620ac4148bf5224e1e7c7cd8a99235238b428e8df51dde3c2c9ba8f6d29be38cc2bf8573138a30d476e89d913e23f247468d852cca3434802956ea34f4004201885906ea3f143488d8d26c6121c24190ef10aa21348d38d8d10b23f149b1900121de2134b488b7910a21a4442a8a610aa22ac45fa8b65286a311442b8c8915b6598c37386e918ce518cb3996cf231e35fc282872721be1ab49488e550aea16044e2877f0f0627c44ec8fc9224a3a34a63966516da348ca0b8b83258652f4701912d22e24e7471091492526317c627932d1f6a30d28d3c85305b60d3c12c94bf29123e9c91d90a11b5e4d0c94481c523263ab41958327234e3dd476992eb21864fa46e696ab03d603840698e0aa25b2ac454c969aa00321644229001225a41046c68859225a4b64422808f045e0dd423690012a2a3f143488e91225a400442c8cdf23cd3a467489194a083554c8f3512da00221646c6884517ea276cb838b6506ea50d47e2869115b62f344268a6114d259949d697032ad24b0c89685c720823f1442b884d225a57942e3860b2002216442a83750d2256b472f965d10a220ac41488e32cee482c774924321b237d48dd8f250caa5a7481f95771e86) (ReplayFast.packedGroup 6 0x1a444268ab11ffe31146448e7b1d0e2ae47fc8b6d17063f7c8cd8bb7219a44f46de923f23753666429834f1b325794a4594971fb63b4c16d8dae9b33214442a86e725b3215442c884d2b664b64734c48b26c64c7c75185512ce61cb48f58ed310a60d3c16d8daea98750c4a6c50dd838a43726decbb710a2408c4e2880b10aa1b9c56d8c670b8e1a445bc8b6517ea4274991876d0f6641542e68a611b7a530c7348bc117b62fb49ce91432a5a4e047a295011b3234f28cdcea310aa2164ad9848b10a25b2c9b186e725c2213442295151016171c348834f2cae4a3c8cd923f2375466e42a8ea310b24d8c42886e71ec2122c463909d264637fc3d990551d3237cc711824d23364d4c183843305f94b8698f855125c259caad9c8591fc256ca6b8cd71246e4afa712c8450aa23892ad9c8512b663a8c36a88550f2e45743098615291621648e8965b0c16479c426515da2ba5454ad9885110aa3a8c36a879710b23b9c6bd8d790ab21ba4b7691d1211e37ac3fc965b251a215475188510f2e3b9c36a95b30dd2474442c965b23cd4a36426928d10a63a64a49528d8b8e1a4442a9099251a20a46f3921121b13b9e8ae95b310a2215475186d50f2e216477388591ec25962773d1d11dce2164b2d91e69dcf2134af28ee710a6596ca8a8e9929253b9e8cf93911be95b2eaf295eea2bb457442888551d4621643cb86d52b663d848e8965b108a1544b6591e710994576b2c8858acdf3a8c42b960d2cdd52ce4268aaf200652caaddca612b7657245628ac719d254043319004a2b72de442889db108a456c6b854b7a3ca10ec9689192a68709649a14ea390b20dd47514e9da14653f2846c851211a23ec74e50a3808a428a751cea310ae1064a5b8fd69d473a8c8ae8ee710a639cca5b91d7109a56b44288fd10cfa5464336867f0cf621646ce8855080656fcb3b919f105620a4b7f85c72dde37d486c969d2aee51ec7974ea39fa252dc73988591d460704172936521ee4e828ebd4b723ae59dc7e8930910a23b9c4299663202d475ea5b8ee710a645747398fd1109a182c42c88550806440cb3b8851233e5bfcadf86910b8e5794b7791bb21b24c8c6fa91d72d0e5a7494f55bf880656fc67d839b073a4d94acd81cb1b7152de7e8848b10b143de1cd90f69dcf3b9c7e888592b9607240e593a09a630ff420a83f69dcf3f442458858a2bb39cc7e8885522ba3b9c7e8915d1a622162773c85310163b9cb3b88591d463deca5b515d908621542a186931ce63f44426860b22ba100c8bf8fcd07e14576429880b0a1a583c3c294e122ba122c42c515dacee2164909915d1f6a3e24a4c87c31c123e2cb2491031bb6378c3b7908e9f9b3f448bf88592b9607240e58eaca2ff3f442458858a247178c6db4e739fa239cc61a8bcd10b232242458a99224608840e093091a6211b4751820726ca438c6c8885116f2214c5db885517ea3a9417182e5277a1144b3b94b722fe082c4238a4b258e447c80b85510f3e598c7e68c670cf620ac4148b650f0a50d4b7d8fd7274a38d44e28feb082a10740a58cd7263a3a0cab691c127124cd42859613154644d486c8f171f3644ecaa9904d1f0a4e2c4ec941327b639eca139468a247448c42a50179fa221640e0848b1ce634c475190e310aa214c2368ea52cee52dc110820704164d942288d91108a023cb2296ab202e496c1fb54b7908652dc2a1867b27ad448e8918fd110b2122c937884d248e5b9463386a90aa21a447e88859091659dc891860b20062abc54c8c891ce630d45e695ad1b0a4a1c4288b790f3e100caee83f107ee215c7f58415083a46ac9ea900516ca50d41478291226a2fd470f8e390cfa20a4ae593651f362edc8f1844d08a243647d691a91e2e47042de8ed30a1a271488e911f2e06543c428822725aa15fc1038f0b243e37d47c6834b2731543e4ec8fc92cca2a8c55c950f28d250345ec913f27164804ab18b8316da575c9fc8a611d1949be42995cb05b60724a4956e59fa22114113912310b2122c73984032a2a5b9420c846924de0a3c71c94dd26ca3a84969814d21ce0e4c1df826306220c34ad356e5a2462114a8a9435080621345fa8fd11532276cb83911f2e0639cc11396b120062abc42c848b191230d45e68c4518ce0fc41fb828f082a107471c94fd2dca572c9b2820714962edc226820b243e39e4b5294ed2ada0d5c551818d2a2e2ae453995212a1e551caeb9606ad4b276c53095c0a48f448c7e88859248e3f4442384052246083442c848b2cee21343058e732d4a19b44158829266e498c8f783f710ae21447f5959b1a823d2c3cf8f9b21b24cd482b94591d8d3d2e42c848b108e498c6a088452a2a53f2b52cfd1108e101442c848b2cee5a94b318f4b10a15a967e888472d4a448c106969910b2122cb3b8e73108a56ac0e481cb1c3e3c14aaf95151d5a38e474f96f49d8f062c763512390aa448c426860b1fa22164245912b1fa221642458d7d2cb2478c1478291224d44ae42995cb0392072c9d051279c724d92891c8551fa22a644e1911d223e5c0c891884d20062abc8938a4d1d062a8c55c950f2256211c202885909162f34b3a885317723c7cae581c90396471c7e793c316f23c5ca2a913b1eb559d67e888590916211cb3a8a991386447488f9703224621348018aaf224e29347418aa31572))))) (q (q (q (ReplayFast.packedGroup 6 0x43648228f2f0c5e18c490a51e5ab66215c20c838108d605448308fe91cfe3b3442385c70d22545442a8fe10916479430592ef1f2a10f421991931c0234fc89093171a2e214c174942e9f2b020c305885708d6211c2e386912c66195c8628f9510a6478c16d8d64a3cb215c1c084191fd211ac0a890611fc208bc42385c70d2254548f29289087a10cc8c992ef1a2a3444b0b90d9285d4bbe977932f1bed47968f288569cff216473f8d252b66215c1c08e7f108e484c7c0884c9cff21644288855108a1544751879b2b66215c20c83811cfe00e420591dd266e4dac99e9663209645d44298e251d46215442285510f362144ad98857070239fc8ee840b266e598c429936b08320544235961b1a8a0a448c9969e9c4b213471296c52426462c90284d30abe5bcc82e9071268e468c8c1900d28f237fc24384832d6e3ca483b4e7f908e484c42695b310ae0e0442284191cfe214c6ea8fe09cff56cc42b84190702054423590611fd2211c909885110aa21142a88ea30f360d3c73f85e10bc64d1c7f096611abe4d8c6ea948b1a8647ac95d929919e63b4c219843d1a663af483e4e7f908e1a4442a88450aa2215c20c8fe126c6122c73f9507294d484e7518855108a1e6c71290ef2426411aa53ce37294d56cead9841f10b2467c463916ea33f56cc146965910b156cead9919f20432164423840b007240828eecf612c353846b7f90a8a7134e2470891dca33f56cc423840b1d462154428879710b21c7c8cf8d9908320e0475488511d4621543cb95b3108e102c38f8d99083221641c092fb108a545493f89db149a4b1c99b9023138a3a0c9d68d6f1ffe00e491a86d516f232245b28f1117ea37fc30985c114c2444caa693c7220a3ff49619469283e400c40c85d12a325a9c94d8c671fda122c7b0866915b63d34b1f8b6d153239bc67390d917063f7c884873d0e725404ab18d27176e1d448b38f452bd62f6c31b8bef2702399489e8aaf1cea450ca794ea9a6463fb2a0fc419109a0544117941f051e3ab48c98ea8a5f721542a88fec9b333a8c42a871f2b66211c20588510f2e21646cc860b27224becad98ea310a2366442a884708161b543cb885925ea4b7caf78ea310aa1e5c42392f511c62064305871f08161b543d985d12a321704afc90b30cd61fdc8ea87df1dbe3ad432790d8abdf57bc85483752dfd4bee97d85d12a321704afc8feb0fee1fe467e8f611ca656bc7a686690f06574a6ccc85110aa467c751871f101656cc4238797109a36647d18e51109a36647d18bb716ca3c44ad98a4d258e214475188550e3e408c4e28e83275a4ae4423885922f251c456d956925863c5c93f8ab1188a3ffc91a8b7919122fd453091131bda2db479e8b83227a4d843d98dff2b6636648bc9515108e2134751885510b23e8c428871f2046202c01c87970aa25b647ac940722e645d412d8d4f1f0e5a64a0d93e923123fac99995e32cfa3ac29b0c9db26c22f045ed8bed273a450cadd938118ce54b2728d2fb21124c8c30a85052e1a39447b0940704b61d2ca3055bb956248d47a28a992b7545e675188550e3e211c20588510daa1e5c42c88450aa238548bc96d923fe3d64a0386130f661dfc3c190dd118e122c7f6918f1fd63c1c77f8dc3073a578498250ddacb221627d1cea310aa1c7cad9884710b23e8c42296d92df13e8ea8a8fa321ba45aa6ccd5b3108e3a8c42a885925ea4b7c20588510daa1e5c6cc92f510b23d84b2c4d99a1520dd4b7f55b39d46214442c95b326c63664309861525f6182c94488532912213297dc85529164bec84c4d999d46215442c95b30916231c9b188510b8e1a4436a931f1b3235bc20c8e5f10a60d3c82795e521de4d1c4229515292e58f47158df504b638044298483090e0b6caa4808b1c7d55266f99549262e41dc7698e9a9c7f214c0388e3f05c210cc85d54979d461e5ca4b84031fd9413e72f88531b32215475188592b66122c9b1931f118e21448278e5f1b322164ad988511cd2214c42695151ec252da734c85510b21b9c7348844a09f58f48278845109a595ca8a8f631bfe37cc75692d09ec737d47008f629cbf36646b788551d462164ad9848b26c64c7c46385c70d2221448cf8e5f25c2213497590550d2248fa82acdf52ce646ec82a93bb1c45366642a8ea310b256cc2459363263e21442e386d51b3258f48d68ef110a60d3ca6195e5268e37d471590f524f21f0494790809b032de44288a992d35530e751885110aa2164ad9936309164c7c6cc904f108a3bc4429963d29863bc46c092d8a98737d47008f62a09f58f442a855125964d4e39596729de3215475188592b66122c9b1931f10a23664b1e91ad118e171c3488797233e432472f96631bea46ec9dd884d20aa4bac711ce23108a54546ff884d1de24d4c74f96b1011e464c86c904f051e093ca614d9990aa3a8c42c88511b32214442a86e71ec23a8c42c95b30916231c9b187970e3e5b2c42692e1108a545473d8a4b21ba4b042f091bb2da637f48c491cca5833a8c42a88512d9621649b186e725c22114348884d25d63d842e392c1213a4c8c3d990551c463bc49a9808f1d3e5ac48c981c721b2413c8c494c29cf72de45b28ea310aa2164ad9848b15b62144b6593630e3e408c4e2911d0dce4b844ed91a52cca4eb495c956928d23c44961884524fe) (ReplayFast.packedGroup 6 0x519a679ce3719e54ca6751879b10b20dd4348884d0c161aa487793291fae3f849cf88511fd6215c7b0828f0daa445c6cf91ab1c82469c971945aac135824a4151a79b621cb43958f69234d3c8e84d92551f7e404c7918ef2ad2f4bd463396969a43216442982db108a21648f2837510a61154690834f08060964a43923b1f4e4284b128d2f07da3ab402080351a3e4b3467f90669a4321648f288531a423c326accfb923b534864298455290e34846ac5665a73a59926accfa72d1d401e8098ef2abaf2abc55c884d2006211493f89db2bae2a649fc4fc99cf23ee47e4514b9872452aa91d13b241e4e2ca914f2fa232317cb4bd6971d1154d69969534ad2f3efc8095351a6a23bcab32d44122954d469a89012a29730d484d92551f7e404c7448f239e4645349968ef518894b0e5b292c29ceb39d48a5532da65a452a84dd32d18a1403e5ed8beea27f2f6489f51199912446288dcc892235404e64490129b5736ac4274cd599aa403a67ecfeb19f942868508852a8bb51744274d7b9af6426a891c53f224536166c2884aaa97552c42652a1a5423a1e7418e86ac132a649fc543793b6292c73c8847138a51aca1b4ce38c16338a727c84502120104727566dacda5822671cce30a1640128d2c9db2e0e4694b328aa32bfa2db45c18aaf2d2e29847994ce39b1e338c9578f2f200e0f1c6ac50c1909a182cab19697200a2b6c33a90c09f933f24ab24d3b9c6e34ea68ccd19239e429c68591caadd75bac4285485a90a2f0ab38d31f2ce1471eafe91c72b562b6aaf6c84d02a257b28f2c85923ca3494ad9885723ca0e0473f95150832587483b958110aa4794ad98857070221448ee8ea30f2e39fc78886930cd24324b254f118c16560424595b310ae21548f2840b266e2144751838123ba58f43cb8f110a86559c9a68e972ab21cac8c390209e2356cc42b91e51cfe3b2c530841907024a6c1478c6720ee182c801958109162b6c644885510a24774751879716f2102c99b8039246a545493f8b651e222fd44e2911d1fc64eb4b25871f1ffe598cb668f4d13b64f3c8ba93e5278e55a4961946925ee56048f288551cfe56cc42b840b266e182c428838123ba598c75187970e3e3d348ba96cd10163b2c2418487007259f4b5991751016182c42b85c71d56355483556b39fb2022c7a396b320224e3443f92c8a5ef37cc0a692f71532339c0d28f371fea513c5b68b832ac657ac89e8e7d1f6a3b4c8374e7d949a4424a808d2717b62fb473e8fd91e8a4184b178bb6ac3b21340a8846b20c25874147961aac3b2134117846b02a21064b0e9193010602248cc95452601592e633902117722d94788848b15b6271488e923510aa3f8c9d688531532584cab492c31e2e2a8c1a788571d962984305900319120e0442891dd1d461e5c5bc840b266e49fc20c8bf5263e1784877934713b64f3cb668f372d82513ca288b6d2d862e0cab18bc117b6592c8a08e7d2d265404a41910b02a211ac8309630a0ef56cc42b91e520ee053420c83812b02122c42a840b266e39fc428803925ee541466d93bd2949336e42a95b310ae10641c091e50072102c99b88512b02122c83b8e7f029a4bdca828cdb1bfe4a6c305958523ba3a8c3cb9377207e15649918e370d564d1c36792b11e9a3db46f5908f1bce408440591770f063adc7ea8f03102642c43da90d8aa0b215c0a68dff0c16553c75187970d224c7c92b816d02de54149a38e3721065b4c21c8d132c0941de8f295b310ae10641c0929b051e39fc99995151be6215420593372b02122c305954f090621448ee8ea30f2e00e483b951b1fde38dc81f9021277a4b9c38f81a7030e3dca7f7c8552b66215c8f2840b266e5604245860b2a9e3fbc73f951508320e0494d828f1be64ccc765885123ba3a8c3cb8faf25e61c7c7a691752cfa3f64b594f739e9a45d47b9921d021a3eec8305077ab66215c8f28e7f1d96215420593372b02122c305954f0906121c1c0885123ba3a8c3cb80392a2a106434885c724ae38dc7d792f310161c7c7558f4d22ea41ac6aacfd920215606ad988572b024792979c03910a60d3cb608e9900e258bc97982a51aaa41da8f2d5b310ae0e0499491e5109a211cad988551d462144922848b2d4a38049db93912376368c92b53b790ae4edc42956a596f22d94922848b15b6479452592c7109a211c87789db1cf24eb4b81956928d23c44961885514c232249b18ea310a21e5c3059003155e1a44ad98e7f24fe5a9438f8fff2046271474395fd16da3f7c5c191072bd644f46d785e12112319c5fa8a991f6a35c439e8bc3176e2f6c7a294151cf936be4288ea310aa211c2458da324ad5a965bc8b65248a122c56d91e514964b1c426884721de276c73c93ad2e0655a4a348f1125862154530936319125a944289003155e39fc93f95b317ea214c5dc8f171b5e37fc6338eb30a86271474395992bfa2db46c08bc117b6592c8a08e7d2d262a646b84eb3a48a4d8c42a91e5109a182c423848b263e3a8c9a388510f2e56cc42b83810832100c7f64daf9cfe54546d78df29ae32de44288b651ae14916ad98fe110ad368e38f880b0f2e1aac352860b108e171c3488da3248a43646c287f50fe6195431786311e063f547598f91242a424c8fc8da71b4242f26d7d51510a60d3c74c80711b5d368e6d187970e3e)) (q (ReplayFast.packedGroup 6 0x453488c8ef320263efc62f92551e3a30e46c7938314c24442693cb79155e349c5e18ceb2a85471e8f283751a4256b45bc8ea316ca276cb8390c1149a39e49d6970315322a8ca599469286a4b0c5fa88452a2a211c91a8ef510aa2134801879718ce49fc7ff8c352cee59647eb91c7051e566cb378b6d29fa096414c89c51fbe2e0c56d910b176e2e3ca60956329062f04b3250c19a4256b45bc8ef5188a3a8c42a9337109a1c7c36a879710325b1c9c890030c162abc8f28c6713b65c1c422927f1ffe30d4a1a8bf516ca430481189c51f924eb4b8195d7246a5afc241848b090e2b6cb3893e52ad257f453092c328d22db47468d811fbe44f49c58f9310aa3a8c3cb8d210e3e213455795ad16f2575cb5f848b15b62d94422927f13b6430481189c51f9248d49f295fd16da1a445308e8d1d3a3d3454c9583234a2f027c9d5f5273a52348a691191de6404c7df8c5f24aa315c7c993f11e3a30e4a8194731b1e4e0c5db91672c12540274ed6f9176e2f0454c969aad7f575c4ed9707108a49fc42a8ea31a421c7c8f290c1204627147e493ad2e062d945fa94352b5a2de43489337109a1b543cb88192d8e400c557837518ce3ffc61a96772cb25afcb668f4d051e4b0ca348e9d15323614ac1968915b64fe48d290051e2e2f04a41912f2ccb57d4a80913d2cc9575e8f28bf5186a3a8c6908fff13b65c1c422927f10aa1c7c8609023138a3f249d6970314963a1ca59943528d6575c9e195ad16f251545b28b6d1fbe2abc99b884d1dea31149f9848b15b629846c0913d27162e0c36a879710325b1c8018c67220e57d49ce948d229a446477990131f7e317c92a8f1d1872363ca08938315324442b38d3bf2d9a1b9cb3853f3ab5a2de47518b6516da2e0c38f8bf508061a4436a879710325b1c1ba8c671ffe30d4b3b8f4d1b0a560c80296c32ac644f45e0938b2bea4e74a46914d22323bcc8098fbf18be4fcc78e50c1908a545420194351a4256b45bc86911dea3a8c42a9337109a1c7c36a879710325b1c801860b155e0dd44ed970724fe238c414882b25ea59dcb2c8d1d1e9a0a3c4e28fc9275a5c0cb5f92c315323614ac190c1149653f4b7f9705212237e490b95771bca436481a85f30c7640aa860cd2110aa3a8c38f93370daa1e5c42688192d8e47945b292f513b621148018aaf11c60dd4b3b8d1d138a5c1c93f8fc9275a5c0cb5f94692cb22fd42018ef5188a319c7ff8c3528d63a1caeb8b6d1fbe2e0c9fc90c1293a44f49c58bc12bea4e74a46914d22325a5c62f8f1d2dfe5c12ac1cbb72b0652fc39e935c9deb3a8c42a8d21266e213438f86d50f2e2064b639003155e47941ba8c6713b65c1c422927f1ffe30d477a84191fd22fd48118b65138a50d4ad684031f922de47a393ad2e06507434889db2e0e211493f88551d46348438f8fe923ca4cdc81189c51f924eb4b81841906ea213430584031e8e56b45bc943516ca2fd477a86d50f2e2064b639003155e319c7ff8c351fc2122c56d956914c24b0ca348e8d26de575c5b68d811fbe44f49c58a991b0a46947999005290654045e195f5273a4cb488c8ef320263efc62f909b18724e0c6b8916714962edc1a78fd31dc205d4b204d7196f22d94422927f13b62a646c28d71200a459c8888bb719ca501422a834f04b20b6c196966ca83b211c5269235283a5ab401c946b1d0e2a64241848b090e546caeb94b327f22b6ca2a8b6d27865b74a418fdf293a44f49c593731782349c5db96c128994dceafa939d265a446477990131f7e317c84d8c3927064dcc5309110a20f2de44e2884d20062abc422927f13b6292c8838bc3153235c27f4d2f51fc14cde99b8ea30806215c1b68419108a21647f48ecd078e0f147538f472be53dbe97a8f6f23cd4cde8f2885706da348475195ad16f2100ca1a8b6517ea106477a8c4710aa1e5c4ed97071ffe1c7c61a884d155e400c42c933713b65c1c422927f10aa3a8c690871f1fb2408c4e28fc9275a5c0c348884d10b2400c55791e510ae0db4ad68b79286a2d945fa8c671ffe30d49a1848b15b655a453092c328d23a349b795fd16da3f7c6c0913d271654d49ce95f51532361467193f92d3652129a1c85706da10647eb5337908e293491a941d2d5a477473c8a99266e4d0c147848b269a3d349d6961315462b6caec8e57296657f4aa392c328d22db4b6e8fdf293a44f49c591492d013d1e42a8ea30f2e348438f93429b032d945b68b7928d23604a4e4fd990b2215c2019336ad032114a8a91e5108e1014b4088571d4634847ff8c351fb23d1c75390a71a0a211c2028857026e05348be93272a2e499a682cdf31d3e3414b3e945128c9545e18b9516abe70c5caf9546590ae3bd462394651daa122c22a8adb176e520c5e095012bea459c9ce9383291a30e462f92512236398c8035535986a215c6238ef52a693b8622a8ee0a04320a497a96ff1f3534866909020adf33d84b7c5665a2ce4e2cb325343a77e3fb2690c8590806348420f828d1b9934868f2885510a634842019343265221641ba84552c7209641a785510d223a8c428946725ea122c98c8db10e5a1cacb3d8fa7214248ec8dd828f07da37cc6978fcb029633ca98cd2f510a60dd422a963908063a8c3cd85512db24f9c98c967b25fa1ba4a31843d086e3a64b67814b1a75519e42c885305b6) (ReplayFast.packedGroup 6 0x3dec17282db1d3e409c7b28bb72cb627149b296ff082a063c5308d5921064eb4b809703153255a455192c32bfa3c5cb61839b186a4e1c1c994c918ae548c5e6852310323862868c37517ea22d41478f0d16f22144690884f091638d49a0822713b208641148fe1188a2154952884d20062abc6339707258e44cc56e936521a23f5cb7f95e9082a062c0c78a6114e6476c9d697012e0655a49619705179a44ec7a8884f09164d945fa828f109a400c5578add270e572c1cd8a9929ce4dc4a649571176e4f7455189c51e2e39c4afe8e8d14965b0c73c8fc1228544ee61a93872b962a64a648bb715463c5cafe913b2d864e2ca91920f18ae4e741c9914b27ba4e0c7388bd514962f04ae091fcae0b1e7c426871f0a463866b638e192e0a485a8a1d13d1782459cafa91429e1b3484427848b1c6a214c16d8f0c9c6b3484427848b0396072471a4e19909a148c40c8e18ad8f2064b63570790ae0e0442b8d21109e122c20c8fd6a58f4b1cb838a4b23f627626accd591d05386642685cf1c324a24a774f19909e072c0e4848b1e323ab4a2f8039071641a40c98f66a54b213c0e092a49cf32abcab98e7929064de49f694052a8d3cbe42a854b2e1944ce690884f09162114690884f044e4d040e581c91c695b1e36a87972d8d5436328950c9cf339e4551884d155e57f4801910f2265450e9ce93832286561c8a48f2ea29730d48a54d219a4256b44284d2190b23484751933710aa1e6c2a88fff0e3e479461a837521de211c5268405258e408497a93e72d72120c24584871d2e2d947b086e70dd25be48ee877f0f062b6c5fa89c5286a00e4b108c6728c62edc42b8c451d062a64a8d8b79231e298470a93ad2c26531c88995692b864b0c5b696c31e2e2e0c89e938b2292446477990131f7e317ca46939d2bea2f049c49562a04321541ba90ef108e4cdc69090212a265964a68829121f14086b7b8ea30e3e4082877c8551d464cdc3cd85511a421c7c87792f527ce122c37386e928c64b82877c8551a424cdc87783752cee3a8cb2c8291051e464c6c8871f259620a47b78e150daa15443cd929d080656b4348846d23ce46549b294ab1b1a052cb2d8313061e0bfc18a84511a625bfc99a8393072e57346cf90d91f3636b482950d9a1b2182c7db919d059a41e48318d6c9b5b36b438892b69edf21541ba96771a424cdc8778ea30e3e215c7b792caa1df56b4751871f109a43bc810c3752cee213475185230d52182c3cd84031fc24b2c42b882b204246a299bd3372b5a214299bc8591d464cdc36a88550f2e2114690871f06ea4304117927f108e544cb4c95ad2a2a3db497a90231db23d347b0941b21e6093c12a918923264ccc93292269e9b211404791e5108e545476c846d090e120c97a84050072546ca89822f06ea21547518d210e3e3d34b668e572c8a50c4a1191e3089a472c9f096ab0c164ffca0d8ed321723ab27b6c8472a2610141ba88452cee5bfc1fb8e35215243cc05580891eda09549988f1aa4ff49fc01c90c12a2621547518d210e3e528497a9023090e120c9c888452a2a100c117837508da3b6404790891cae5c24a11844d239602aca7f91891d5a4e9a8e5d1cb108a402c01c96452d6234646fb8255293e0b1c96a8d38ae13071cb849192a4ff3484ad694352942122c56d939113b65c1c422927f10aa3a8c38f91e525ea408c4e28fc91f1e55a49618b7916ca51a48608ab1286e2db47ef8a4b28d62fd4a8a8403045e0dd43cb8c671ffe30d454c969b293a44f49c5846d2aa6023c74f90891cae500c05596cd26663ab4373824f23660c1ca7b86e928c553dea7b86912ce21414a0494ad2976585c7ba5403908a023caa9846d090e120c1178c352c8a5ac4a18940329123114a908bb722922f0488c95f526a15486a90954b1e5950c642295151d3e071c7569430a1132114a8a93912aa63a7c860808f08da528424384831a422154751871f25ea47942018691045e1e5c8448e551e9a184c2de93bf1ec24364b2296b12862458c828844d03d253644318255058e3f9aa18c8452a2a0dd48c98433049e50c48d994011d4e57ca791cc351e45528642290c12722554c8f35391908a545434890c106ea3a8c42a87971a421c7c305939129424bd4245931f2ce2495c6fa8e0123263a1c52595131be63354a118ed323c653e46d54e879a4256b45bc8ea323ca2d94a50848b15b6276cb838e79275a211493f88550e3e4bd481189c51d0e4f1cab49469286a4b0c30595d9218254549c8931f0f2e4cdc36a92571bea38048c99089103208bcb388e4f2d8e2fd4348837518ce3ffc61a8a991b0a560c95090051e2e50347fc913d16da4e2c5c19563178257d49ce846d011e58cc8c9860b0cae431499a8d8d1be63354a118ed31ac558ce0f29633029631146f98e9f291a49748a695daa9f317cc9ae55dbaa42576a92bc48b0c161a442f085bd24ae18cc86c54a19d46215499b88452a2a430411783750daa1e5cb3b9659051e479c8ca808f2cb60c3ca5094f8a18347945fa8c351d4634847ff95ad286a276cb8390c1149a39e49d6970315322a8ca5992c316f22d94a348847246a2abc55c91c709162b6c426885525ea576471d8b6d1fbe1c7c81189c5266e4694a4e913d2716400c422927f27f2520c77a8c450daa1e5c40c96c718ce349cafa939d291a))) (q (q (ReplayFast.packedGroup 6 0x5bdc2458858adef21641ba96f72cb20a441478e392b9557e675188510f2e44fc36a95f92aba367ab7bc85909162124b7b95ad109a594442482270916210c42588530a1a3a8c89f88510daa428c34f840306ea5bfc42a87850e3e1e5cb639677212236a4a86928922c24192851c8512b5a2124245965110a63a8c4218847214621543c2871f0f2e517cacd9659049e3b7c71c9260a8bf102c2458ea31086517c1fb8f611a3a38a2ad6c8492b5a21440e0848b1086214c75188550f0a1c7c9e087971dbe5962b28c85910863a8c42988550e3e21143c2965109165962751cea310b144264ed8a991096270c8848842aae72ac44268a991096270c421884513b24aacae4515faa76457cab95475aad251d272ace551b9645d480c4ea390962124751884f0916440c1138edb1c4e0724b474e279092212c751884f2206089c2458edb06ea215471392092aa6572c421848b24c2212c34f88530f0a1434b0794e12d1e37fcae79392aaa7212c4248ea32206213c24582271db6554cb47510390962124751884f0916440c0e581c92d1d440e424884b1d46213c24583752b96215442588491d46213c713910310a2122c1ba9677227e3a0c61a8add1386447454c911f1086211495589d91f92584cab492c30f3e14dc34f8bcd10a62edc3c2850d21b64f248f48f1d2006210c429878506ea438c76f939ea0072134557900323ea513cb618f171fc22fd4a5e8c450c1a4e547a78dc69d072114421837509163a0ca73884d21c6409a741d5cb10a5389e424884b1d46389c741884f091622fc99f8291051e3da299fc84709164cfa741c84b10923a8c427848b108e102c42a884310a61e142868e83044e428c7a49355051e3ab471c94af026e49849e28ec9220241640c4965aa6ab211c427848b267d3a0e5e6884b10923a8c56e89c3223a2a6488f8a4d1d064d54b0995691c4e11b44269003155e47d4a2793c3176e213c88196c31e2e210c429850d10aa1e14423848b06ea11a4622840b108a443c29b94832ae62f5480790eb05220a3cb288bf51c72391c9c1939d26ca561c710914d07ee4464acd8e890722404c62b8e4ca1d721244258ea3109e122c1ba939e9c530e341c5884f0916428c7144e2790962124423840b1d46213c245885510860dd47138291051e38e487588530f0a14347528fdc9c4f212c4248ea3109e122c99f8846ab9f210c3c287252b9e389aa3ad6c328ea50327eec85307ee3f747ae522b9ab248aa80dd1672bea406a76dc84f039602e476d5109a2123394836539390b202ec05c939326ca478c6f0935d1b764252723c84708222f8c7238733006e0694abd557396f255ca723c8431c8e535c2ca813b1ee144fe4258859227e213442493a32ab6216479f848b109e2124a7a8fd7108a210c29a885526c6214489b8f612db23cbc6db513790b2215c42484031d2936de39596732376134c6db555b90b23f5c422913f1e7e210c245884f0a6a215c426955b109253d442a879b08320e04423840b25363fb4148828f26d2464cb4f4f3f90ae21647f08848a9eb3a8c425555b9fae211442c884310a6556c427884b29ea4d8c79f8ea3109153d6201885310ae21641c08fd7108a210ca7a83f11ec244daa7ac84b2ab653d4427555b90ae21641c0913f2ab552f671390269e3f3c7ca5e4dc7a73a38848a491191b8e52347269012a27f44fc42b88591fc2212289fc8431fae211442c848b26c6571c4254d59a23a35644244e4d98be393288ccc6722313c5e78b913ea97b52f489e5347a68e21529e0c54327815436a86884aa04f409c42a4e8d9f922984746936f1e6e2122961d56926aa4b0a79bcf371f724a829a3d34720953f5e42b88591fae212442696d10832212442b884d02a211acaf6955323713f5e4248857083221641c08fd71096212442b885910aa210c9b1848b1c86213c71b88f31d46150caa7935f1fee55ac2f09347209641227fbc84310b23fdc42a848b109e150c4248ea30906121c9b1885708320e044238d2525363b2c7d788511ec24fec97a933d26d649a44248857083221647fb96852475412e3cb948b209536de2a08db6a3d347a44214ff79fee215c82488489fef21247fb88571fc221627fbc84910a62164421848b109e4bd4751884aa9eb3a8c42455c996f25724a7a8ff6ab9f573c8f4506da0da520a8f4c4bf23d13f267e48848a14702ec8515685ad0a21227f9c84914c23fcaa3ad475289d443e4e18843108a2764955910ea7f329844248843108a4aac9fc4ff3a46a3fca80dcf1f203533964ed884519ca56d29e0c84f278214dc8fb52618a6e49848b04dbb9b764c329d1c85702a24e8ab4ad1672d2957d678f95f4a3db21143cd91eca7f3270c4ec8f3127f1594e24796529b9b0a34201841f1b99440e245837522053c8e42c9363186a319c7918bf528813cc64e18f311085347642a85431a394bd697a8e76a81b2de4428956928d25b0ca06944f19d24abaab9d573178156d6ada91089fef2d947fb51b990ae46e46f94f4f9e9e483ab63c71f2d8d3486690884f1e1a211cab08f1909160e2c1c68e70aac334844278f0d108e3c6424595612682062c7eb4f0d9a42213c24596f71a42213c24596591e1a44cc690884f10aa21443cf848b1c6a4d0410c82291fc23114952884d18ce5c1c9638add1ec20a4445a8bf521a2) (ReplayFast.packedGroup 5 0x214436a88431ea2390c319961f1ec233f474a94cc9ea337345bc884310a23a8c3cb8fe12ca62d942458adb138629849158d591532584cab49469258644fc7a896ff109248d474b8bb9109e1a4c5fa84870906102c36a8ab123ea51d49da8f610dce1ba4a458cfd1d2a59cc8d694630b82578c622960d149a553c84691131fe6370c6f6937b2816563c91c88151f563c7c8af95f5273a38848a491191d12404c72695872d2a57243df89db23be463c8f053b59d46210c7f096531b9a21443cb8e9717722d944e18a612456356454c961309162b6c55891f528ea4ed45bc956928d24b0c89f8f512dfe212491a8bf5118e121c241963d149a444c7f98ded24723c7c8af95f5273a38848848fe10916373475188432ca621443cb96ff10924cf43c0878927ce1cac89f884f0d26102c36a96672dfe102c6e688511d461e5c89f86d51bf635ec67e828f23265222b33d3472cce46b4a318dff1b86427c8c78585215237ac67e8def1d5a57b47e35109a212456cb4a8e7522323a248098e4d2b0e3114a89961b2bda3ab2b0fc8431fc2122c427860b1092594c7218d2b0d56587c89f8ea31032373442887970daa4f9c99e8deb0f121e048e9886510061d2485853b59fc2122c4278ea3108621149da913f1b9a21447518fe10916213c4228e151092362c7a896ff10861a4cb29840b0daa571c7b086e70dd2522c67e8e952cce46b4a3195e32c1a370c8c7908d26f6563c95991d31b4a3de2ae3cdcd16f2210c4288ea30f2e3f84b298b6509162b6c4e18a612456356454c96132ad251a442295c72dfe212491a8f311bda48e49618e9717724aac4ec8e8d28ea3c7c243848315624fe48af95f517ea4e7471088c72c7a4d9c52695732d2a39d488c8e8920263934ac38c452a26586c80d969e9fc32164b7b8dcd2dfe213c4248fe1081621447518797227e1b541ba96771c215bfeb7f88430a865bdc42756ffadee213c6e688511d46210cb7f92f510b25bfcb2988471092213c421869f1b9a21447518797227e1b54b1e8f610dce1ba498a967328c617843968503228e46fcb698d2b08064ce467e908d27660b6c850563daca6213c6e688511d461e5c42193e72c7a448c39591bb1a565172891d653109e37344288ea30f2e210c9f3963d22464d4ab7fc8591092213c7f08dcd10a20dd475187972cee100c89f86d52dfe42a27f0c8431fc258326c5cd8b1b06362442185431d4647b46958ea3108621143cd902c9b9b21646e68848a7174e2ca9d91671e453a2674496531de5406e0e38eaca36721641ba82592d3e0eb48d99192aa77214c5dc953b20353b8e77188509a4321246908858adef)) (q (ReplayFast.packedGroup 4 0x213c46396531b9a21447518797227e1b54421960d1fd65bb48548ee328c63d84aa7934708aa096475188432ca61e5c74b848b109e231c2058d7f1bfa1cb472a96d305be58929a3d3471b8a370c9158819215948ae75188431fc2594c6e688510f2e3a5c5dc8b65138629849158d59118e5bfc7a88a992c26122c56d8ab123ea51d489f8849109e58345bc956928d24b0c2058fd3027651fc61a923517ea121c24186d52dda5bac8468ee328c659ccaa78a4d1b8a370c8898ff326f637b46f283dd0fe248e4b6492af1e763c7c8af94832a024e2a9afc84d10324d7c72193771a563facb7590a90ba237147b08e9521593fae89f8ea308163f4c09b845504b2210c42887971d2e3fac67e8fed1ec23ab49b4933d1d7e3f948ba806f24a634bc83d4f5190923f84245884f1086594c7a8884d1c8634ac6e688511d464d7c46396ff0f2e44fc36a96e91b9a21447518fe12ca6122c421884f1ea2213472196ff081644fc3fb8cfd1ec24cf4b0f87890f023c0ab74d0a92dd23a8c89f88510daa210cb7695f9235a4fba7a8d13f2dfe212475188431fc2594c6e688510f2e3a5c245884f0d26231c20586d51ea235fc39690310c2a5c34b698fed213e3d847f58d2b211a544c8c8947d1d3242849d94f51adfe21247f0848b2ca6102c751913f1b9a) (q (ReplayFast.packedGroup 2 0x214c38f88430f0a5ae476f96589fc3210c7f085432dee213a7f0c85910863f84245884f0d26231cb2996ff081637344288ea30f2e44fc36a88491ea24d7cb7f840b1fc2231c7a8947f1092594c6e688511d461e5c89f960d08324a6c7b0829126d646ca94dd6ff1fc2231c94d560d9ea25bfc4248fe10916) (ReplayFast.packedGroup 0 0x4258d2110aa210c6e685432dee213a6e6c8591b9a214475187971fc2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4040000001000000040000000000000000820048020000010040000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4040000001000000040000000000000000820048020000010040000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4040000001000000040000000000000000820048020000010040000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [42, 52, 77, 87, 90, 101, 107, 174, 204, 234, 242] 0x4040000001000000040000000000000000820048020000010040000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 21 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 20) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 20 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j5.mp hpred)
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
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 53 ≠ false
    have hv : Q7.OrbitH7.ext p d 53 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
    exact (j3.mp hpred)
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
  · change Q7.OrbitH7.ext p d 121 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j10.mp hpred)

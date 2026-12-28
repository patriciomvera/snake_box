import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1f63ac7186b)) (.fork (leaf 0xf61d439863) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xd55a3246)) (leaf 0x1822e45a899))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0xba15426845)) (.fork (leaf 0x17627c4d893) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x108e0a264)) (leaf 0x1a233c64851)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x13623445883) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xee5d5254)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0xb5d64234)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x139842)) (leaf 0x1ce394718c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1de3ac7386f)) (.fork (leaf 0x106a0b) (leaf 0x146685286))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0xe0dba372)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1ee39c5b8a7)) (leaf 0x14227c4c821)) (.fork (.fork (leaf 0xea1b434865) (leaf 0x11361f26a)) (leaf 0x1b235c6a859)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x14224446889) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xfcdf23e2)) (leaf 0x1a23344684d))) (.fork (.fork (.fork (leaf 0xca13424845) (leaf 0xc658523e)) (leaf 0x1622bc568a9)) (.fork (.fork (leaf 0xe21b43582d) (leaf 0x12f65727a)) (leaf 0x3d8770e71c431853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 10 5 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(inc h 25 3 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 17 6 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(inc h 1 5 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(prev h 13 7 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 80 [79, 76, 16] (by decide))⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(inc h 28 3 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(prev h 21 7 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 6 3 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(inc h 36 3 (by decide))⟩,(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1ea1d439865) (leaf 0x14167b284))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0xdc5b124a)) (leaf 0x1822f45d89d))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0xf61cc35863)) (.fork (leaf 0x1be2fc5089f) (leaf 0x1578fe))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x10de14266)) (leaf 0x3d06c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x4e01c)) (.fork (leaf 0x11218d) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xf5de4258)) (leaf 0x19e334658c3))) (.fork (.fork (.fork (leaf 0x27c2f83f04007e0e81701e) (leaf 0x11d88a)) (leaf 0x1d62bc5582b)) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x13b846)) (leaf 0x1d2394628a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1021fc3785f) (leaf 0x14c691520))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xe6dc638a)) (leaf 0x1ca324628c3))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1de3ac678cb)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x11862926c)) (leaf 0x1ba3546685d)))) (.fork (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x13a2540e815)) (.fork (leaf 0x1ae27c4b893) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x102dfe260)) (leaf 0x1de37c6788f))) (.fork (.fork (.fork (leaf 0xce15c27847) (leaf 0xcdd94242)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x13f84e)) (leaf 0x1f23a4728c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(inc h 12 5 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 26 6 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(filled h 13 (by decide))⟩,⟨(bitC h 5 1 2 (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 19 7 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩,⟨⟨⟨(low h 31 [32, 29, 23, 15, 63, 95] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 85 [87, 117, 21] (by decide))⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 114 [116, 98, 82] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 15 5 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 29 6 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 23 5 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 35 [39, 43, 51] (by decide)),(inc h 8 4 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 116 [114, 124, 100] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xd8daa248)) (leaf 0x17e2ec598ab))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0xbe16c2784b)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x10ae0e41a)) (leaf 0x1e6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x2023f4768dd)) (.fork (leaf 0x19a2744688b) (leaf 0x1498e2))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0xf1ddc256)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0x104139) (leaf 0xb9d6c236)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0xd219c32829) (leaf 0x13a8c4)) (leaf 0x1d639c718a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x2023c4688b1)) (.fork (leaf 0xfe1ec3985b) (leaf 0x14968b288))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0xe3dc037e)) (leaf 0x19631461883))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1ba354668c5)) (leaf 0x1c22844e891)) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0x115623444)) (leaf 0x1b235464859)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x15222414809)) (.fork (leaf 0x1aa2d44a893) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xbe16c2581b) (leaf 0xffdf825e)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0x109145) (leaf 0xc9d8c240)) (leaf 0x1e22c457891)) (.fork (.fork (leaf 0x1da1b43284d) (leaf 0x13365f27c)) (leaf 0x1d239c728a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 11 5 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(prev h 25 7 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(inc h 18 6 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(bitC h 27 0 1 (by decide)),(inc h 2 6 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 113 [115, 117, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(prev h 14 6 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 80 [78, 72, 112] (by decide))⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(prev h 28 7 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 13] (by decide)),(inc h 22 6 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(bitC h 33 0 4 (by decide)),(inc h 7 3 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩,⟨⟨(up h 54 [50, 38, 118] (by decide)),(inc h 37 4 (by decide))⟩,(up h 116 [115, 114, 84] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1fa3b4668ad)) (.fork (leaf 0xf21dc33857) (leaf 0x1438d6))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xdedb624c)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0x7e0c41782b) (leaf 0x17a2d44e895)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x2bb))) (.fork (.fork (leaf 0x105163) (leaf 0x110619430)) (leaf 0x1ee35c69857)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x6d05a)) (.fork (leaf 0x15e27c4788b) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x12e8ac)) (leaf 0x1d633c6584b))) (.fork (.fork (.fork (leaf 0xc612c21803) (leaf 0xc2d7e23c)) (leaf 0x1de2fc5788f)) (.fork (.fork (leaf 0xda1ac3184b) (leaf 0x13c8c8)) (leaf 0x3b0740e51c431052064))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1f23dc738d7)) (.fork (leaf 0x18628c41803) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xea5cd252)) (leaf 0x1ca33462845))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0xb1d5c2b6)) (leaf 0x16e2bc53827)) (.fork (.fork (leaf 0xde19c31827) (leaf 0x11c63126e)) (leaf 0x1fe37c6b89f)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0xde19c17827)) (.fork (leaf 0x1b22e44c889) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x105e04262)) (leaf 0x3b86f0d019e3286308e))) (.fork (.fork (.fork (leaf 0xd212423809) (leaf 0xd1d9c244)) (leaf 0x1ea2e45a8b3)) (.fork (.fork (leaf 0x10616f) (leaf 0x13866927e)) (leaf 0x1f63b4758ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 13 3 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 31] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(bitC h 48 0 2 (by decide)),(prev h 27 4 (by decide))⟩,(up h 107 [105, 123, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(filled h 44 (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 101 [103, 117, 37] (by decide))⟩⟩,⟨⟨⟨(up h 33 [37, 49, 1] (by decide)),(inc h 5 3 (by decide))⟩,(up h 87 [95, 71, 119] (by decide))⟩,⟨⟨(up h 53 [54, 49, 37] (by decide)),(pinD h 35 1 (by decide))⟩,(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 16 5 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(prev h 0 4 (by decide))⟩,(up h 83 [87, 91, 19] (by decide))⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(inc h 30 7 (by decide))⟩,(up h 111 [107, 127, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 24 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 9 5 (by decide))⟩,(up h 90 [89, 92, 122] (by decide))⟩,⟨⟨(bitC h 54 0 2 (by decide)),(inc h 38 7 (by decide))⟩,(up h 117 [118, 125, 85] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1e61ec39863) (leaf 0x13be704de))) (.fork (.fork (leaf 0xb613425843) (leaf 0x124818)) (leaf 0x1f22e45a899))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0xde19c27847)) (.fork (leaf 0x1ba2844e88d) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x1021842f851) (leaf 0x109e0c416)) (leaf 0x1c2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1f63ac5d87b)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x12b8a6)) (leaf 0x1ce35c678c7))) (.fork (.fork (.fork (leaf 0xf20e41b819) (leaf 0xb7d68236)) (leaf 0x1d22e454889)) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x12263d272)) (leaf 0x1d6394718a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1021e434859) (leaf 0x148689288))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xe2dbe24e)) (leaf 0x17e2ec4f83f))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1722dc5a8b3)) (leaf 0x1822844e899)) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0x114621440)) (leaf 0x1c23646a8c9)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x14620c11803)) (.fork (leaf 0x1a228448889) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x2b03603c0600b215024018) (leaf 0xfedf625e)) (leaf 0x1da3746684d))) (.fork (.fork (.fork (leaf 0x18a19426845) (leaf 0xc7d8830e)) (leaf 0x1e22c4578a9)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x13165b27a)) (leaf 0x3d8770e81ce38863066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(prev h 25 5 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 125 [117, 93, 61] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 60] (by decide)),(inc h 2 2 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 32 5 (by decide))⟩,(up h 113 [114, 117, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(inc h 14 4 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(prev h 28 5 (by decide))⟩,(up h 108 [106, 112, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(low h 44 [42, 48, 36, 60, 12, 108] (by decide)),(inc h 22 4 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 50, 98] (by decide)),(prev h 6 6 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 36 7 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1da3ac5686d)) (.fork (leaf 0x108175) (leaf 0x14267d284))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0xdd5b324a)) (leaf 0x17a2ec5a83d))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x2023fc4087f)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x2b3))) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0x134838)) (leaf 0x3d06e0d81aa34862094)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x5b036)) (.fork (leaf 0x19e2444788b) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xf7de825a)) (leaf 0x1d6334658c3))) (.fork (.fork (.fork (leaf 0x1021041c821) (leaf 0xc0d7a2f2)) (leaf 0x1da2c45682d)) (.fork (.fork (leaf 0x1d21e434865) (leaf 0x12964b276)) (leaf 0x1da39452865))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x14622c41803) (leaf 0x14d693524))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x129822)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1de3ac738e3)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0x1ce1a433863) (leaf 0x11a62d26e)) (leaf 0x1ba3344e85d)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1422741081d)) (.fork (leaf 0x1b22644b889) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x103e00260)) (leaf 0x3b86f0d019e3284704e))) (.fork (.fork (.fork (leaf 0x109147) (leaf 0x122814)) (leaf 0x1e62d4598a3)) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x13766727e)) (leaf 0x1d239454869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(bitC h 57 0 3 (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(inc h 12 7 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(pinD h 27 0 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 20 4 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩,⟨⟨⟨(up h 32 [28, 16, 64] (by decide)),(prev h 4 6 (by decide))⟩,(up h 86 [88, 118, 22] (by decide))⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(inc h 34 5 (by decide))⟩,(up h 114 [118, 82, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(up h 51 [52, 49, 115] (by decide)),(inc h 30 3 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 23 7 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(bitC h 34 0 4 (by decide)),(pinD h 9 0 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(inc h 38 5 (by decide))⟩,(up h 116 [114, 84, 52] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1e23b4758ad)) (.fork (leaf 0xf21d439855) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x12589a)) (leaf 0x1762cc5589b))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x20238440861)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x1568fc))) (.fork (.fork (leaf 0xd619431843) (leaf 0x10ce12266)) (leaf 0x1ea35462855)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x5)) (.fork (leaf 0x19a2b44e88d) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xf3de0258)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0x2782f03e04007a0e81a01c) (leaf 0xbcd722e2)) (leaf 0x1d62bc558a3)) (.fork (.fork (leaf 0x1d21c434867) (leaf 0x125e44274)) (leaf 0x1e63ac71863))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1e634c59873)) (.fork (leaf 0x1021f43a86d) (leaf 0x14585a))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xe5dc4250)) (leaf 0x1c632c61883))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1de39c678c7)) (leaf 0x1c629c51883)) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x11762726c)) (leaf 0x1c23746a89d)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0xda1341680d)) (.fork (leaf 0x1aa2d44e895) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x1308b0)) (leaf 0x1a233c6588f))) (.fork (.fork (.fork (leaf 0xce15c24847) (leaf 0xcbd9031e)) (leaf 0x1622b448831)) (.fork (.fork (leaf 0xe21bc3384f) (leaf 0x13466127c)) (leaf 0x1d239c64869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 26 4 (by decide))⟩,(up h 106 [98, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 19 3 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(low h 30 [29, 32, 26, 14, 62, 94] (by decide)),(prev h 3 5 (by decide))⟩,(up h 85 [87, 81, 117] (by decide))⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(inc h 33 5 (by decide))⟩,(up h 113 [117, 121, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 15 3 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 81 [83, 65, 113] (by decide))⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 29 4 (by decide))⟩,(up h 110 [112, 106, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 43, 51] (by decide)),(prev h 7 7 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨⟨(up h 55 [56, 51, 39] (by decide)),(inc h 37 6 (by decide))⟩,(up h 116 [115, 100, 52] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1e23bc758cf)) (.fork (leaf 0xee1cc2b837) (leaf 0x145683286))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xdfdb836e)) (leaf 0x1822fc5d8af))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x17e2ec4f89b)) (leaf 0x1c22844f89d)) (.fork (.fork (leaf 0x1ca1b432863) (leaf 0x11161b434)) (leaf 0x1c23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x2102202402803004)) (.fork (leaf 0x19e27c4780f) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xfbdf025c)) (leaf 0x1da374688cd))) (.fork (.fork (.fork (leaf 0xaa13422843) (leaf 0xc4581300)) (leaf 0x3b85f0b015e2984702e)) (.fork (.fork (leaf 0xd618c2582b) (leaf 0x12d653278)) (leaf 0x1de3a473867))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x108115) (leaf 0x1ee39c5b877)) (.fork (leaf 0x15226444809) (leaf 0x1478de))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0x12a8a4)) (leaf 0x19e324638c3))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x11a804)) (leaf 0x1101a7)) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0x11e635270)) (leaf 0x2023846c8a1)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1622bc1882f)) (.fork (leaf 0x13e2744d81b) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x107607262)) (leaf 0x1a233c66891))) (.fork (.fork (.fork (leaf 0xb214424809) (leaf 0x123816)) (leaf 0x1722dc5a839)) (.fork (.fork (leaf 0x1021c437851) (leaf 0x139e6c280)) (leaf 0x1da3ac5586b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(prev h 13 5 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩,⟨⟨(up h 50 [49, 54, 114] (by decide)),(prev h 27 6 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 21 5 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 42] (by decide)),(prev h 5 6 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 53 [49, 37, 21] (by decide)),(inc h 35 6 (by decide))⟩,(up h 115 [116, 119, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 3 (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(pinD h 1 0 (by decide))⟩,(bitC h 18 1 1 (by decide))⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(inc h 31 4 (by decide))⟩,(up h 112 [108, 128, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 24 7 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩,⟨⟨⟨(up h 36 [40, 44, 4] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨⟨(up h 56 [55, 64, 40] (by decide)),(inc h 39 3 (by decide))⟩,(up h 117 [118, 85, 53] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1f63ac5586b)) (.fork (leaf 0xf61dc39863) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xd5da4346)) (leaf 0x1f22e45a8a9))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0xea1942a845)) (.fork (leaf 0x1422744d895) (leaf 0x154878))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x10960b414)) (leaf 0x1e234467891)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x15623c45883) (leaf 0x1488e0))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xeedd63aa)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0xb6d66234)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x12163b272)) (leaf 0x1e63ac728e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1de3ac678af)) (.fork (leaf 0x1021e43a859) (leaf 0x144858))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x12789e)) (leaf 0x1fe2fc5d8af))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1de3ac578ab)) (leaf 0x1c22844f891)) (.fork (.fork (leaf 0xea1a432825) (leaf 0x113e2043e)) (leaf 0x1b235c64859)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x11620c05803)) (.fork (leaf 0x1a224446889) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x12f8ae)) (leaf 0x1da3346284d))) (.fork (.fork (.fork (leaf 0xca15426845) (leaf 0xc758723e)) (leaf 0x1622bc56831)) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x13065927a)) (leaf 0x3b8740e71c431853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(prev h 10 6 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(prev h 25 4 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 17 7 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(inc h 1 7 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 32 3 (by decide))⟩,(up h 113 [114, 117, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,(up h 80 [79, 72, 112] (by decide))⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(prev h 28 4 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 102 [98, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 50] (by decide)),(inc h 6 5 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(inc h 36 5 (by decide))⟩,(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1da3ac668ad)) (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x19a13425845) (leaf 0xdcdb224a)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x2023e440879)) (.fork (leaf 0x1be27c4d897) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x10e615266)) (leaf 0x3706c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x5702e)) (.fork (leaf 0x13e2444788b) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x12d8aa)) (leaf 0x19e3346588b))) (.fork (.fork (.fork (leaf 0x10ca17) (leaf 0xbfd782ee)) (leaf 0x1d62ec5588b)) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x128649276)) (leaf 0x1da394628a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x20220430841) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xe7dc8250)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1d239c728e3)) (leaf 0x1ca2d452825)) (.fork (.fork (leaf 0xee1a433863) (leaf 0x13783e)) (leaf 0x1ba3544e85d)))) (.fork (.fork (.fork (.fork (leaf 0x10a125) (leaf 0xba16c0e81b)) (.fork (leaf 0x16e27c4b817) (leaf 0x150870))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x1035ff260)) (leaf 0x3b86f0cf1943184704e))) (.fork (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0xced96242)) (leaf 0x1e62ec5a8b3)) (.fork (.fork (leaf 0xfe1bc3384f) (leaf 0x136e6627e)) (leaf 0x1f23a472869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(inc h 12 6 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 26 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩,⟨⟨⟨(conC h 5 (by decide)),(prev h 4 4 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(inc h 34 3 (by decide))⟩,(up h 114 [118, 98, 82] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 15 7 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 82 [90, 114, 18] (by decide))⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 110 [106, 78, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 17 0 4 (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 23 6 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(inc h 8 6 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨⟨(up h 55 [51, 63, 39] (by decide)),(inc h 38 4 (by decide))⟩,(up h 116 [114, 124, 52] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xd9dac248)) (leaf 0x1f62fc5d8b3))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1a233c2884f)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x185703604))) (.fork (.fork (leaf 0xce19431843) (leaf 0x1338b6)) (leaf 0x1e635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x2023fc7b8df)) (.fork (leaf 0x15a2744888d) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0x12c828)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xbbd702de)) (leaf 0x1d62b45588b)) (.fork (.fork (leaf 0xe21a433849) (leaf 0x125643274)) (leaf 0x1e63ac718c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1f63d479873)) (.fork (leaf 0x1f61ec3985b) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x128820)) (leaf 0x1c631c61883))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1ea3946a8c5)) (leaf 0x16629451883)) (.fork (.fork (leaf 0x1ca19422825) (leaf 0x1368bc)) (leaf 0x1f23646a859)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1aa2744c895) (leaf 0x14e86c))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x1005f93f0)) (leaf 0x370680cd1943104604c))) (.fork (.fork (.fork (leaf 0xae13c24847) (leaf 0xcad8e240)) (leaf 0x1e22c457831)) (.fork (.fork (leaf 0x1da1b42682d) (leaf 0x133e6027c)) (leaf 0x1e23a473869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 11 7 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(prev h 3 3 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(inc h 33 4 (by decide))⟩,(up h 113 [117, 121, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 81 [82, 89, 65] (by decide))⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 108 [106, 124, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(prev h 22 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 43] (by decide)),(inc h 7 5 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩,⟨⟨(up h 54 [38, 22, 118] (by decide)),(inc h 37 5 (by decide))⟩,(up h 116 [115, 120, 52] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1161ed)) (.fork (leaf 0xee1cc33857) (leaf 0x144e82286))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xdf5b736c)) (leaf 0x1fa2f45a89d))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1be35c4f897)) (.fork (leaf 0x14227c4e891) (leaf 0x2bf))) (.fork (.fork (leaf 0xd219431845) (leaf 0x110e1a432)) (leaf 0x1ae31c4b857)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x73066)) (.fork (leaf 0x19e2bc4788b) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xfb5ef25c)) (leaf 0x1da344668c5))) (.fork (.fork (.fork (leaf 0x9a12422843) (leaf 0xc357f2fc)) (leaf 0x1de2bc4782f)) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0x12c651278)) (leaf 0x3d0760e81ca38862064))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600a804) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x15224444809) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xeb5cf252)) (leaf 0x388390660c818a30842044))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xb2d5e2ba)) (leaf 0x1ce2dc53827)) (.fork (.fork (leaf 0x1ce19c31847) (leaf 0x1388c0)) (leaf 0x1be33c4f85f)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x620bc1682b)) (.fork (leaf 0x13e2744d88b) (leaf 0x152874))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x106605262)) (leaf 0x1c2344678cd))) (.fork (.fork (.fork (leaf 0xb212422809) (leaf 0xd259d338)) (leaf 0x1722dc5a8a9)) (.fork (.fork (leaf 0x10a16f) (leaf 0x140850)) (leaf 0x1da3ac658ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(bitC h 53 1 4 (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 13 4 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(prev h 27 5 (by decide))⟩,(up h 107 [99, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 21 4 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 38] (by decide)),(prev h 5 4 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(inc h 35 4 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [12, 14, 2, 26, 42, 74] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(inc h 16 7 (by decide))⟩,(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(prev h 0 6 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩,⟨⟨(up h 51 [49, 35, 115] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 111 [103, 79, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 24 5 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 44, 4] (by decide)),(prev h 9 6 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨⟨(bitC h 54 0 4 (by decide)),(pinD h 39 0 (by decide))⟩,(up h 117 [118, 101, 85] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x13d673282))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xd7da8248)) (leaf 0x1f22e45a839))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0xa213c2684b)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x15587a))) (.fork (.fork (leaf 0x1021842c851) (leaf 0x10a60d418)) (leaf 0x1e635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x2023f47d8dd)) (.fork (leaf 0x19a2444688b) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xf0dda256)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0xb8d6a236)) (leaf 0x1d62bc568ab)) (.fork (.fork (leaf 0xf21a433865) (leaf 0x12363f272)) (leaf 0x1e63ac738e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x2023c4768e9)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0xe35bf24e)) (leaf 0x2023045f8a1))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x17e2ec5b8b3)) (leaf 0x1422744c821)) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x114e22442)) (leaf 0x1c23646a859)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x12222408809)) (.fork (leaf 0x16625449883) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xf61742d81b) (leaf 0xff5f725e)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x120810)) (leaf 0x1822c457891)) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x13e8cc)) (leaf 0x1f23a4738e5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 11 3 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(prev h 25 6 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(inc h 18 4 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(inc h 2 4 (by decide))⟩,(up h 85 [86, 87, 117] (by decide))⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(inc h 32 7 (by decide))⟩,(up h 113 [115, 117, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(inc h 14 5 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(prev h 28 6 (by decide))⟩,(up h 108 [106, 112, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 13] (by decide)),(inc h 22 5 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 116 [115, 114, 124] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1da394668ad)) (.fork (leaf 0xf21dc39857) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x12681c)) (leaf 0x1fa2f45d89d))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ba3344e88d)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x2b7))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x10fe18268)) (leaf 0x1b235c4b857)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x6604c)) (.fork (leaf 0x19e27c4888f) (leaf 0x14b866))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xf8dea25a)) (leaf 0x1d633c658c3))) (.fork (.fork (.fork (leaf 0xc611421803) (leaf 0x11e80c)) (leaf 0x3b05e0b015a2a85208c)) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x12a64d276)) (leaf 0x3d0760e51c431052064))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1ea3945a875)) (.fork (leaf 0x14624c41803) (leaf 0x1468dc))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xe95cb252)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0xb0d5a2b2)) (leaf 0x1ce2bc538a3)) (.fork (.fork (leaf 0x1ce1a433847) (leaf 0x11b62f26e)) (leaf 0x1c237c6789f)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x15a29416825)) (.fork (leaf 0x1722844c889) (leaf 0x1518f2))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x131832)) (leaf 0x378680cf1943184704e))) (.fork (.fork (.fork (leaf 0xa212423809) (leaf 0xd0d9a244)) (leaf 0x1722d4598a5)) (.fork (.fork (leaf 0xfe1bc2782f) (leaf 0x137e6827e)) (leaf 0x1de3b4758ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 27 3 (by decide))⟩,(up h 107 [108, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 20 6 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 49, 1] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(inc h 34 7 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 16 3 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(prev h 0 2 (by decide))⟩,(up h 83 [81, 87, 115] (by decide))⟩,⟨⟨(up h 51 [52, 35, 115] (by decide)),(inc h 30 5 (by decide))⟩,(up h 111 [112, 103, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(pinD h 24 0 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 9 3 (by decide))⟩,(up h 90 [89, 92, 82] (by decide))⟩,⟨⟨(up h 55 [63, 39, 23] (by decide)),(inc h 38 6 (by decide))⟩,(up h 117 [118, 119, 85] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1da3ac728cd)) (.fork (leaf 0xfa1d439855) (leaf 0x1428d4))) (.fork (.fork (leaf 0xda1442684b) (leaf 0xdbdb024a)) (leaf 0x1f62ec5989b))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0xea1cc32863)) (.fork (leaf 0x1be2844f89b) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xe619431843) (leaf 0x10d613266)) (leaf 0x3d06e0d81aa3104a054)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e81b) (leaf 0x7)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xf4de2258)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xbdd742e6)) (leaf 0x1d62ec578ab)) (.fork (.fork (leaf 0xf21a433829) (leaf 0x126645274)) (leaf 0x1da3a4728a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xe65c5388)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1a233c668cb)) (leaf 0x16a2b4548a5)) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x117e2826c)) (leaf 0x1fa3746a8cd)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x420740c815)) (.fork (leaf 0x1aa2d44a815) (leaf 0x14f86e))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x1025fd260)) (leaf 0x1de3446788f))) (.fork (.fork (.fork (leaf 0xce13c23843) (leaf 0x121892)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0xe21bc2782f) (leaf 0x134e6227c)) (leaf 0x1e23a4728a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 54] (by decide)),(inc h 12 4 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 79 [80, 77, 111] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 26 5 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 30] (by decide)),(forced h 2 0 (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 19 5 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 23] (by decide)),(prev h 3 7 (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(inc h 33 6 (by decide))⟩,(up h 114 [116, 118, 82] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(prev h 15 4 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 29 5 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 23 4 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 51] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 55 [56, 39, 23] (by decide)),(inc h 37 7 (by decide))⟩,(up h 116 [114, 120, 84] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1ee1dc33857) (leaf 0x145e84286))) (.fork (.fork (leaf 0x19e14427847) (leaf 0xe05b9370)) (leaf 0x1822fc5789f))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x1ea3945a8a5)) (leaf 0x1822844f899)) (.fork (.fork (leaf 0x1ca19431845) (leaf 0x111e1c436)) (leaf 0x1f23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x2402803004003004)) (.fork (leaf 0x14224447889) (leaf 0x14c868))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xfc5f13e0)) (leaf 0x1da3446688d))) (.fork (.fork (.fork (leaf 0xca15422843) (leaf 0x11f80e)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0x1d61ac3182b) (leaf 0x13d84a)) (leaf 0x1d239c63867))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1922a444809) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xed5d3254)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xb4d62234)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x11f637270)) (leaf 0x3846f0dc1b034050060)))) (.fork (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1722dc1c837)) (.fork (leaf 0x1762744d88b) (leaf 0x153876))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x132834)) (leaf 0x1c2344678c9))) (.fork (.fork (.fork (leaf 0xd216424809) (leaf 0xd45a1246)) (leaf 0x1722dc4c839)) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x13a66d4d8)) (leaf 0x1f63bc7586b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(prev h 13 6 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 80 [79, 76, 96] (by decide))⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(prev h 27 7 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(prev h 21 6 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 42, 50] (by decide)),(pinD h 6 0 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(up h 53 [49, 21, 117] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 115 [116, 99, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 17 4 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(inc h 1 3 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 31 6 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩,⟨⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 10 3 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 39 4 (by decide))⟩,(up h 117 [119, 125, 53] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1f63ac6586b)) (.fork (leaf 0xf61d439833) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xd5da4246)) (leaf 0x1822e45a839))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0xda19426845)) (.fork (leaf 0x17627c4d88b) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0x10960b264)) (leaf 0x1c234467891)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x19623445883) (leaf 0x148860))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xee5d53a8)) (leaf 0x1ce33c638c3))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0xb6565234)) (leaf 0x1622a452889)) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x1398c2)) (leaf 0x1ce394718a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1021e43a869) (leaf 0x146685508))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x12781e)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1da3ac568ab)) (leaf 0x1822844f891)) (.fork (.fork (leaf 0xea1a432845) (leaf 0x113e2026a)) (leaf 0x1c23646b8c9)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x16224446889) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x12f82e)) (leaf 0x1da3346288d))) (.fork (.fork (.fork (leaf 0xca15424845) (leaf 0xc6d8623e)) (leaf 0x1622bc56891)) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x12fe5827a)) (leaf 0x3d8740e71c431853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 10 6 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(inc h 25 4 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 17 6 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(inc h 1 6 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(up h 80 [79, 72, 96] (by decide))⟩,⟨⟨(up h 50 [52, 58, 34] (by decide)),(inc h 28 4 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 102 [98, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 6 4 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(inc h 36 4 (by decide))⟩,(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1ea1d432855) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0xdc5b1360)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x2023c440871)) (.fork (leaf 0x13e26c4b88f) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x10de14426)) (leaf 0x3d06e0d81aa3484a054)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x4f01e)) (.fork (leaf 0x11518d) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x12d82a)) (leaf 0x1d633c668cb))) (.fork (.fork (.fork (leaf 0x10b13f) (leaf 0xbf57723a)) (leaf 0x1d62ec558a3)) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x13b8c6)) (leaf 0x1ea3b472865))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xe75c738c)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1b235c6a8d3)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0xde1a433863) (leaf 0x118e2a26c)) (leaf 0x1fa3746a89d)))) (.fork (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0xee15c1b817)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x102dfe3fa)) (leaf 0x1de33c4784f))) (.fork (.fork (.fork (leaf 0x18e19c2b847) (leaf 0xce595242)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x13666527e)) (leaf 0x1f23a4728a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(prev h 12 5 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(prev h 26 6 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(filled h 14 (by decide))⟩,⟨(bitC h 5 1 4 (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩,⟨⟨⟨(bitC h 30 0 5 (by decide)),(inc h 4 3 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 114 [118, 122, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(prev h 15 6 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(inc h 29 7 (by decide))⟩,(up h 110 [106, 126, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(prev h 23 5 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 35 [43, 51, 99] (by decide)),(inc h 8 5 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(inc h 38 3 (by decide))⟩,(up h 116 [114, 124, 84] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x13e675282))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xd95ab248)) (leaf 0x17e2ec5989b))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0xf61ac2d84b)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x133836)) (leaf 0x1e635469893)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x19a2b44688b) (leaf 0x159eac292))) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0xf25dd256)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0xba56d236)) (leaf 0x1d62ec568ab)) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x124e42274)) (leaf 0x1d639c71863))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0xf61cc3585b) (leaf 0x14968b514))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0xe45c124e)) (leaf 0x1c631461883))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1da394668c5)) (leaf 0x14227448821)) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0x13683c)) (leaf 0x1f23646a899)))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x19222424809)) (.fork (leaf 0x16a2744c895) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xf616c2581b) (leaf 0xffdf83ee)) (leaf 0x3b0680cd1943104604c))) (.fork (.fork (.fork (leaf 0xae12423843) (leaf 0xca58d240)) (leaf 0x1622bc48831)) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x13365f4bc)) (leaf 0x1d239c72869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 11 6 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(inc h 18 7 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(inc h 2 7 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 33 3 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(inc h 14 7 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 13] (by decide)),(prev h 22 6 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 33, 43] (by decide)),(inc h 7 4 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(prev h 37 4 (by decide))⟩,(up h 116 [115, 114, 52] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0xfe1dc39857) (leaf 0x144681286))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xdf5b724c)) (leaf 0x1fa2f45a8ad))) (.fork (.fork (.fork (leaf 0xde0c41782b) (leaf 0x1ba3544e895)) (.fork (leaf 0x14227c4e899) (leaf 0x2bd))) (.fork (.fork (leaf 0x107163) (leaf 0x110e1a268)) (leaf 0x1ae34c4b857)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x72064)) (.fork (leaf 0x19e27c4788b) (leaf 0x1616bb574))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xfadee25c)) (leaf 0x19a32c4684d))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xc357f23c)) (leaf 0x17e2bc4782f)) (.fork (.fork (leaf 0x1d61b435863) (leaf 0x12be50278)) (leaf 0x3d0760e81ca38852064))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x13224444809) (leaf 0x15069928c))) (.fork (.fork (leaf 0xea1742c855) (leaf 0xeadce252)) (leaf 0x1ca35462845))) (.fork (.fork (.fork (leaf 0x16e0e41b833) (leaf 0xb255d2b8)) (leaf 0x1ce2bc53827)) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x138840)) (leaf 0x1fe37c6789f)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0xee19c1b827)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x105e04406)) (leaf 0x1a233c668c9))) (.fork (.fork (.fork (leaf 0xa212422809) (leaf 0xd1d9c336)) (leaf 0x3d05e0b816a2904a034)) (.fork (.fork (leaf 0x108a0f) (leaf 0x1386694d0)) (leaf 0x1f63b47586b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 13 4 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 55] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(bitC h 48 0 3 (by decide)),(inc h 27 5 (by decide))⟩,(up h 107 [105, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 21 3 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 5 4 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩,⟨⟨(up h 53 [54, 49, 117] (by decide)),(inc h 35 3 (by decide))⟩,(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(inc h 16 6 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 91] (by decide)),(prev h 0 5 (by decide))⟩,(up h 83 [87, 115, 19] (by decide))⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 111 [103, 127, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 24 4 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 40, 4] (by decide)),(prev h 9 5 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(conC h 3 (by decide)),(prev h 38 7 (by decide))⟩,(up h 117 [118, 125, 53] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x141852))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x124898)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0xee19c2b847)) (.fork (leaf 0x1422744681d) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x1021842e851) (leaf 0x10a60d264)) (leaf 0x1ae354698c3)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x110a1f)) (.fork (leaf 0x13a2444688b) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0xf05d9256)) (leaf 0x1ce33c63847))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0xb8569236)) (leaf 0x1762bc568ab)) (.fork (.fork (leaf 0xe21a433865) (leaf 0x122e3e272)) (leaf 0x1e6394718c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x1de33c5786f)) (.fork (leaf 0x1021e42c839) (leaf 0x148689510))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0xe2dbe37a)) (leaf 0x17e2dc5789f))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x17a2ec5a8b3)) (leaf 0x1c22844e899)) (.fork (.fork (leaf 0xea1b432845) (leaf 0x114e2226a)) (leaf 0x1c23646a899)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x18620c21803)) (.fork (leaf 0x1a22c448889) (leaf 0x14d86a))) (.fork (.fork (leaf 0x109159) (leaf 0xfedf63ea)) (leaf 0x1da3344684d))) (.fork (.fork (.fork (leaf 0x18a1942a845) (leaf 0xc8589310)) (leaf 0x1622bc54831)) (.fork (.fork (leaf 0xe21b42682d) (leaf 0x13e84c)) (leaf 0x1e23a4738e5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(inc h 25 6 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(inc h 18 3 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(inc h 2 3 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(inc h 32 6 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(prev h 14 4 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩,⟨⟨(up h 50 [54, 58, 34] (by decide)),(inc h 28 6 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(bitC h 43 0 4 (by decide)),(prev h 22 4 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 34 [42, 50, 98] (by decide)),(prev h 6 7 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨⟨(up h 54 [56, 38, 22] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 116 [115, 114, 120] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x10a175) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xdd5b3364)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x17a2b44e88d)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x2b5))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x1348b8)) (leaf 0x1b235c63897)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x5d03a)) (.fork (leaf 0x15e27c4888f) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xf85e925a)) (leaf 0x1d63346588b))) (.fork (.fork (.fork (leaf 0x8e11421803) (leaf 0xc157b2f4)) (leaf 0x1da2b44682d)) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x129e4c276)) (leaf 0x3d0760e81ca31052064))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x18622c41803) (leaf 0x14685c))) (.fork (.fork (leaf 0xc214426811) (leaf 0x1298a2)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1f63cc758e3)) (leaf 0x16e2bc538a3)) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0x11ae2e26e)) (leaf 0x1c237c6b89f)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0xda19416825)) (.fork (leaf 0x1b22644a889) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x103e003fe)) (leaf 0x3b8680cf1943184704e))) (.fork (.fork (.fork (leaf 0x9211c22809) (leaf 0x122894)) (leaf 0x1e62d459893)) (.fork (.fork (leaf 0x1de1bc3382f) (leaf 0x1376674cc)) (leaf 0x1f63bc768eb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(bitC h 57 0 4 (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(prev h 12 7 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 107 [108, 99, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 20 5 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 35, 1] (by decide)),(prev h 4 7 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(inc h 34 6 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(inc h 30 4 (by decide))⟩,(up h 111 [112, 107, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 23 7 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 34, 4] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨⟨(up h 55 [51, 23, 119] (by decide)),(prev h 38 5 (by decide))⟩,(up h 117 [118, 119, 125] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1fa3b4758e5)) (.fork (leaf 0xfa1d439865) (leaf 0x142854))) (.fork (.fork (leaf 0xa213425845) (leaf 0xdb5af24a)) (leaf 0x1f62ec598ab))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0xd219c32863)) (.fork (leaf 0x14227c4d897) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xd619431823) (leaf 0x10ce12422)) (leaf 0x1aa3144a855)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x85)) (.fork (leaf 0x19a2744680d) (leaf 0x14a864))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xf45e1258)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0x10613d) (leaf 0xbd5732e4)) (leaf 0x1762bc5588b)) (.fork (.fork (leaf 0xf21a433849) (leaf 0x125e44486)) (leaf 0x1ca38c52865))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1021f43a83d) (leaf 0x1458da))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xe65c5250)) (leaf 0x1c634c61883))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ee39c6b8c7)) (leaf 0x1ca2d4528a3)) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x11762744c)) (leaf 0x1c23746689d)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0xde13c1780f)) (.fork (leaf 0x16a2744a815) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x101dfc260)) (leaf 0x1de37c688cf))) (.fork (.fork (.fork (leaf 0xae13c23843) (leaf 0x121812)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0xe21bc3382f) (leaf 0x1346614c0)) (leaf 0x1d239c54869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(inc h 12 3 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(prev h 26 4 (by decide))⟩,(up h 106 [98, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 19 4 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(bitC h 29 0 2 (by decide)),(prev h 3 6 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(prev h 33 5 (by decide))⟩,(up h 114 [113, 82, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 15 4 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 29 4 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 23 3 (by decide))⟩,(up h 103 [104, 111, 119] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 43] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 55 [56, 51, 23] (by decide)),(prev h 37 6 (by decide))⟩,(up h 116 [115, 84, 52] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1fe3bc758e7)) (.fork (leaf 0xee19c2b837) (leaf 0x145683504))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xe05b924c)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1da394568a5)) (leaf 0x14227c4e821)) (.fork (.fork (leaf 0xca18c22825) (leaf 0x111e1c268)) (leaf 0x1b235c6a8c9)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x610a212422843084)) (.fork (leaf 0x12223c46889) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xfbdf03de)) (leaf 0x1ba3446684d))) (.fork (.fork (.fork (leaf 0xca13422843) (leaf 0xc4d82302)) (leaf 0x3b85f0b015e2a84702e)) (.fork (.fork (leaf 0x1d61ac3184b) (leaf 0x12de54278)) (leaf 0x1ee3a4738a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x112a23)) (.fork (leaf 0x19226444809) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xea15422815) (leaf 0xecdd2254)) (leaf 0x1ce324638c3))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xb4561234)) (leaf 0x15229c52889)) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0x11ee36270)) (leaf 0x202384688a1)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0xee1cc1b833)) (.fork (leaf 0x1762744d893) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x10760740c)) (leaf 0x1a233c66851))) (.fork (.fork (.fork (leaf 0xd214424809) (leaf 0x123896)) (leaf 0x1722dc54839)) (.fork (.fork (leaf 0x1021c434851) (leaf 0x13a66d280)) (leaf 0x1de3ac718ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(inc h 13 6 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(inc h 27 7 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(prev h 21 5 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 50] (by decide)),(prev h 5 7 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 53 [49, 37, 117] (by decide)),(inc h 35 7 (by decide))⟩,(up h 115 [116, 123, 83] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(inc h 17 3 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(inc h 1 2 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(inc h 31 5 (by decide))⟩,(up h 112 [104, 128, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(prev h 24 7 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩,⟨⟨⟨(up h 36 [40, 52, 4] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨⟨(up h 56 [52, 64, 40] (by decide)),(inc h 39 4 (by decide))⟩,(up h 117 [119, 113, 85] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0xf61cc31833) (leaf 0x13be70280))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xd65a5348)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0xbe15c27847)) (.fork (leaf 0x1422744a88d) (leaf 0x1548f8))) (.fork (.fork (leaf 0x10aa13) (leaf 0x109e0c264)) (leaf 0x1a233c48851)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1f63cc758bb)) (.fork (leaf 0x19626c45883) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x12b826)) (leaf 0x1ae31c61847))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x11b806)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x121e3c272)) (leaf 0x1d6394718c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x1de39c678af)) (.fork (leaf 0x1021e43a839) (leaf 0x1448d8))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0xe25bd24e)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1f63ac5d8ab)) (leaf 0x14227c48821)) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0x11462126a)) (leaf 0x1b235c4c859)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x12620c09803)) (.fork (leaf 0x16228448889) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xfe5f525e)) (leaf 0x1da3746688d))) (.fork (.fork (.fork (leaf 0x18a15426845) (leaf 0xc758730c)) (leaf 0x1822c4578a9)) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x130e5a27a)) (leaf 0x3d8770e81ce38853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(prev h 10 7 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(inc h 25 5 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 32 4 (by decide))⟩,(up h 113 [114, 117, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(inc h 14 3 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,(up h 80 [79, 72, 16] (by decide))⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(inc h 28 5 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(inc h 22 3 (by decide))⟩,(up h 102 [110, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 98] (by decide)),(prev h 6 5 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(inc h 36 6 (by decide))⟩,(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1da3ac6686d)) (.fork (leaf 0x103175) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xda1342580d) (leaf 0xdcdb2362)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x2023f44087d)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x10e615428)) (leaf 0x3d06e0d81aa34862054)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x5a034)) (.fork (leaf 0x15e2444788b) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xf75e725a)) (leaf 0x19e3346584b))) (.fork (.fork (.fork (leaf 0x1021041e839) (leaf 0xc05792f0)) (leaf 0x1d62ec5582b)) (.fork (.fork (leaf 0xf21a432829) (leaf 0x128e4a276)) (leaf 0x1da39462865))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x12622c41803) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xc214426849) (leaf 0xe7dc838e)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1da3ac728e3)) (leaf 0x1ce2bc548a7)) (.fork (.fork (leaf 0xd219c31847) (leaf 0x1378be)) (leaf 0x1fa3746689d)))) (.fork (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1422644b889) (leaf 0x1508f0))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x1035ff3fc)) (leaf 0x3b86f0d019e3184704e))) (.fork (.fork (.fork (leaf 0x107147) (leaf 0xcf597242)) (leaf 0x1762d459833)) (.fork (.fork (leaf 0xfe1bc3382f) (leaf 0x136e664ca)) (leaf 0x1d239464869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(bitC h 57 0 1 (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 6] (by decide)),(prev h 12 6 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(prev h 26 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(inc h 20 3 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 28, 64] (by decide)),(prev h 4 5 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(inc h 34 4 (by decide))⟩,(up h 114 [118, 98, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(prev h 15 7 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 83 [84, 87, 115] (by decide))⟩,⟨⟨(up h 51 [52, 49, 35] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(prev h 23 6 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(bitC h 34 0 3 (by decide)),(inc h 8 7 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨⟨(up h 55 [51, 63, 23] (by decide)),(prev h 38 4 (by decide))⟩,(up h 116 [114, 100, 52] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1e23b4758cd)) (.fork (leaf 0xf21d439865) (leaf 0x13f677282))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x12581a)) (leaf 0x1f62fc5d8ab))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1b235c2c857)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x15687c))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x10c611266)) (leaf 0x1ba35462855)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x19a2744888d) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0x12c8a8)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0x17a0f41681d) (leaf 0xbc5712e0)) (leaf 0x1762bc558a3)) (.fork (.fork (leaf 0xe21a433829) (leaf 0x125643484)) (leaf 0x1e63ac718a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1ee3cc59873)) (.fork (leaf 0x104a07) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1288a0)) (leaf 0x1a632c61883))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1be35c678c7)) (leaf 0x16629c51883)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x116e2626c)) (leaf 0x1b23544c859)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0xba1340e80d)) (.fork (leaf 0x1aa2d44c895) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x130830)) (leaf 0x3b06e0d019a3286204c))) (.fork (.fork (.fork (leaf 0xce13c24847) (leaf 0xcb58f240)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0x133e604be)) (leaf 0x1f23a473869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 26 3 (by decide))⟩,(up h 106 [110, 98, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 94] (by decide)),(prev h 3 4 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(prev h 33 4 (by decide))⟩,(up h 113 [117, 121, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 81 [83, 89, 65] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 29 3 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(pinD h 23 0 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 7 6 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(prev h 37 5 (by decide))⟩,(up h 116 [115, 124, 52] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1e23bc758e7)) (.fork (leaf 0xee1cc33837) (leaf 0x144e82502))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xdfdb824c)) (leaf 0x17a2d44e83d))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x14227c4e89b)) (.fork (leaf 0x1822844f89d) (leaf 0x63e))) (.fork (.fork (leaf 0xd219431825) (leaf 0x11161b268)) (leaf 0x1ee35c4b857)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x79072)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xfb5ef3dc)) (leaf 0x1a23346284d))) (.fork (.fork (.fork (leaf 0xca12422843) (leaf 0xc3d802fe)) (leaf 0x3b85f0af1542984702e)) (.fork (.fork (leaf 0x1d61ec3786b) (leaf 0x12ce52278)) (leaf 0x3d0760e81ca388620a4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x105115) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x19224444809) (leaf 0x14785e))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x12a824)) (leaf 0x1111c5))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xb355f2bc)) (leaf 0x34c2d8570a814e28843026)) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0x11de34270)) (leaf 0x116a2b)))) (.fork (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1622b41882d)) (.fork (leaf 0x17627c4e89b) (leaf 0x1528f4))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x106e06262)) (leaf 0x1e2344678cd))) (.fork (.fork (.fork (leaf 0xd212422809) (leaf 0xd2d9e33a)) (leaf 0x1722dc5a899)) (.fork (.fork (leaf 0x10c16f) (leaf 0x1408d0)) (leaf 0x1da3ac6586b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 13 5 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(finish h)⟩⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(inc h 27 6 (by decide))⟩,(up h 107 [123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(prev h 21 4 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 50] (by decide)),(prev h 5 5 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 53 [55, 61, 117] (by decide)),(inc h 35 5 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 2 (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(pinD h 17 0 (by decide))⟩,(bitC h 33 1 2 (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(prev h 0 7 (by decide))⟩,(low h 83 [84, 81, 87, 91, 67, 19] (by decide))⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(inc h 31 3 (by decide))⟩,(conC h 10 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 24 6 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 52, 4] (by decide)),(prev h 9 7 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨⟨(bitC h 54 0 5 (by decide)),(pinD h 39 1 (by decide))⟩,(up h 117 [118, 101, 53] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x13de74282))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0xd85a9248)) (leaf 0x1f62f45d8b3))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0xba16c2684b)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x1558fa))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x10ae0e264)) (leaf 0x1ae35469893)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x2023f47a8ed)) (.fork (leaf 0x15a2744688b) (leaf 0x149862))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0xf15db256)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0x2702e03c0400720d014018) (leaf 0xb956b236)) (leaf 0x1d62b4558a3)) (.fork (.fork (leaf 0xd219c32849) (leaf 0x13a844)) (leaf 0x1d639c718c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x2023c4768b1)) (.fork (leaf 0xfa1ec3985b) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0xe3dc024e)) (leaf 0x2023045c8a1))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1f63cc5d8b3)) (leaf 0x1822844e891)) (.fork (.fork (leaf 0xea19422825) (leaf 0x11562326a)) (leaf 0x1f23646a8c9)))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1322240c809)) (.fork (leaf 0x16a2744a893) (leaf 0x168eca592))) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0xff5f73ec)) (leaf 0x3b06e0cd1943104604c))) (.fork (.fork (.fork (leaf 0x107145) (leaf 0x120890)) (leaf 0x1822c457831)) (.fork (.fork (leaf 0xda1942682d) (leaf 0x132e5e27c)) (leaf 0x1d239c728c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(inc h 11 4 (by decide))⟩,(up h 93 [94, 89, 125] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 25 7 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(inc h 18 5 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(low h 28 [26, 32, 20, 12, 60, 92] (by decide)),(inc h 2 5 (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 113 [115, 117, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(inc h 14 6 (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 80 [78, 72, 96] (by decide))⟩,⟨⟨(up h 50 [58, 34, 18] (by decide)),(inc h 28 7 (by decide))⟩,(up h 108 [106, 100, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(prev h 22 5 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(bitC h 33 0 3 (by decide)),(pinD h 7 1 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(inc h 37 3 (by decide))⟩,(up h 116 [115, 114, 100] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1da3946686d)) (.fork (leaf 0xf21dc39837) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x12689c)) (leaf 0x1822f45a89d))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1be33c4f88f)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x2b9))) (.fork (.fork (leaf 0x2c4388350660c818c21022) (leaf 0x110619268)) (leaf 0x1ae34c63897)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x6a054)) (.fork (leaf 0x19e2bc4888f) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xf95eb25a)) (leaf 0x1d633c6588b))) (.fork (.fork (.fork (leaf 0x9611c21803) (leaf 0x11e88c)) (leaf 0x15e2ac4782f)) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0x13c848)) (leaf 0x3d0740e51c431052064))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1ea3545a875)) (.fork (leaf 0x18624c41803) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xe9dcc252)) (leaf 0x1aa33462845))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0xb155b2b4)) (leaf 0x1ce2dc578a7)) (.fork (.fork (leaf 0xde19c31847) (leaf 0x11be3026e)) (leaf 0x1be35c6789f)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x7e0dc17827)) (.fork (leaf 0x1b22844c889) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x105603262)) (leaf 0x3b86f0d019e3286304e))) (.fork (.fork (.fork (leaf 0xb212423809) (leaf 0xd159b244)) (leaf 0x1722d459895)) (.fork (.fork (leaf 0x2dc3b83f0700de1a83304e) (leaf 0x137e684ce)) (leaf 0x1f63b4758cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(low h 49 [50, 51, 53, 33, 17, 113] (by decide)),(inc h 27 4 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 20 7 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 33 [35, 37, 1] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(pinD h 35 0 (by decide))⟩,(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(inc h 16 4 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(prev h 0 3 (by decide))⟩,(up h 83 [87, 91, 115] (by decide))⟩,⟨⟨(up h 51 [49, 55, 35] (by decide)),(inc h 30 6 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 24 3 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 9 4 (by decide))⟩,(up h 90 [89, 92, 74] (by decide))⟩,⟨⟨(low h 55 [56, 53, 51, 63, 39, 119] (by decide)),(prev h 38 6 (by decide))⟩,(up h 117 [118, 125, 101] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1da3ac728ad)) (.fork (leaf 0xea1cc32855) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xa21342580d) (leaf 0xdbdb035e)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0xee1cc33863)) (.fork (leaf 0x17e2844f88f) (leaf 0x15787e))) (.fork (.fork (leaf 0xe619431823) (leaf 0x10d613424)) (leaf 0x3d06e0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x87)) (.fork (leaf 0x10f18d) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xf55e3258)) (leaf 0x1d236464889))) (.fork (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x11d80a)) (leaf 0x1d62bc5588b)) (.fork (.fork (leaf 0x1d21e434867) (leaf 0x126e46274)) (leaf 0x1da3a472865))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1021fc3d86f) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xe6dc6250)) (leaf 0x1aa324628c3))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1da3ac668cb)) (leaf 0x1ca2b4548a5)) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x117e2844e)) (leaf 0x1ba3546689d)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0xba1540e815)) (.fork (leaf 0x1ae27c4c897) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x1025fd3f8)) (leaf 0x19e32c4784f))) (.fork (.fork (.fork (leaf 0xce15c23843) (leaf 0xcd593242)) (leaf 0x1e62dc5a8b3)) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x134e624c2)) (leaf 0x1e23a472869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 6] (by decide)),(prev h 12 4 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(prev h 26 5 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(forced h 2 1 (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 19 6 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 63] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 85 [87, 69, 117] (by decide))⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(inc h 33 7 (by decide))⟩,(up h 114 [116, 118, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 15 5 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 29 5 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(prev h 23 4 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 43, 51] (by decide)),(inc h 8 3 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(prev h 37 7 (by decide))⟩,(up h 116 [114, 120, 52] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1de3ac738af)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x145e84506))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xe0dba24c)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x1de39c578a7)) (leaf 0x1c22844f899)) (.fork (.fork (leaf 0x1ca19431825) (leaf 0x13583a)) (leaf 0x1b235c6a899)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x640a813024043084)) (.fork (leaf 0x1a224447889) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xfcdf225c)) (leaf 0x1da3446684d))) (.fork (.fork (.fork (leaf 0xaa13424845) (leaf 0x11f88e)) (leaf 0x2f8580af1542984702e)) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x13d8ca)) (leaf 0x1ce38c63867))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x2023e46c8b9)) (.fork (leaf 0x11e23445883) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xeddd4254)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xb5563234)) (leaf 0x1722a453889)) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x11fe38270)) (leaf 0x1d639c728e3)))) (.fork (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x20230440841)) (.fork (leaf 0x1762744d81b) (leaf 0x1538f6))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x1328b4)) (leaf 0x1e2344678c9))) (.fork (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xd4da2246)) (leaf 0x1822e45a8a9)) (.fork (.fork (leaf 0xf61dc3a873) (leaf 0x13ae6e280)) (leaf 0x1f63ac718cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(inc h 13 7 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 80 [79, 76, 112] (by decide))⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(inc h 21 7 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 42] (by decide)),(pinD h 6 1 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 115 [113, 99, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 17 5 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(inc h 1 4 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 31 7 (by decide))⟩,(up h 113 [114, 115, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩,⟨⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 10 4 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨⟨(up h 57 [58, 59, 61] (by decide)),(inc h 39 5 (by decide))⟩,(up h 117 [113, 125, 101] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x228c32184f70a4d110e2c688ab0c56190c27b88890c3d05560aa88a488630b5445844238dea1bdc46144218d1622d220fc1f30445060e59481831655106e373895d0dc9105e412858d108a1a8c405440584c61132201c40f116d0ffe11183d90cfa1bb2039c07309ba22ba1fdc0f506f90fe6452856d0b6d0a9e15582a70441053e0a788a487eb17fc1ec43e58dd2256437643d98df21bcc11143d18d6220f437243cf8a2622821e6c321078b10dc20543af8e760eba1e1c8b105d60b5a1d7c73f04450eb628b88a0875722a421c808102e90ea621c840a874f19ac3e787ae874b1c2c387821a87270bac45043919162082c18e438f84b2097c110438d9a4e34da184c30917190e2e1848b8a86f70c245c4436d86122e1a1b5c30917090a061408aa086c30a0454f435f85022a721aec28115350d6e1408a9881f303e4549435981f22a421abc0f9151d0d5607c8a8c86a703e454540fb81f629d21a8c0fb14e50d3e07d8a70869b03ec537434b81f629b21a4c00b14c90d1e1868a12868b0c345084343861a283a1a0c30d14190cfe14b89f085c70b8c4f0433d85c6277a177c2ef13a50c4e17789d0851b270c189828d13690cee18989b08673226c24e41cd91320732071c89901c5011e44e8046866f0bb445843358ce622ca18fc6890f810c7617282d68637159c2de43198a8615144614317916619a43e787b086232e843458ba286132e040008b828297052c45242e180de01a2166c9e913d60a3e26d88a68107139404188a881f729a411c8a6a81f32a1c54480f781ee15c42b988a901f622d207bc8a501ee03e4454857511690a2653b88ed14f10a0654a823f152d09e627f88aa84d7295c52a8a2d11d228ba005c00b1486294a005c31705020c3450a830b140e0c244fb82e313ce0b8413c8289051e0b34135800b1a6a34cc4bb400b80162612135c26b13250b36166899c851f0a3c4d54289851226ea13cc27913950b8617089d885030c34185829705c60bbc5148a2b1432284c5018a0513f627cc4f089d306220a3414089b3136a26bc4d1814313410c464e18311137d0c5e186830b052e28fc5208a2d145e0c545128a13140a27c44f488e113d50c565178a2d142e239c50c43138626267c11389a086270a044d143118a46228a186ca090476282a185c297061227d214bc30b061a0a5c1468281138a271c4df89b3136a26bc4d1814113410c3617789d486170b8c4f1430986120bbc17089d686130b8c4f242ef939a000c4e742e393b608dc4ee42e184f20a5c4e44279851209e44dc4289851e0a244d4428f859a0a3c4cd42cd859a0b846998d3112e90b860058982859b09ac4c8429784f20a344db4279851209e44d34289851e0a244cc428f851e0a5c6988d2f12e50a5e0058980851f09ac4c7428d84f20a044d24279851209e44cb428985120a346978d2d12e10a36005897e851309ac4c6428184f2265414082891a5634a44b64289801625ea140c26b131109e613c82811a5a34ac4b74281801625f213cc98b04d722744c3400b913225e2004c0091252002a132c009124e002a131c009124a002a12ac0091246002a124c0091232002a003c00911fe002a002c00511a6001a11fc00511a2001a11dc005119e001a001c005119a001a000c0011196000a11cc0011192000a11bc001118e000a113c001118a000a111c89f113622fa110c89d113222f210dc89b113e22ea103c899113a22e20fec88d001507ee43f800a83f3213c00541f78ef6002a0fac779001507ce34f800683e31a7400341ef8d36001a0f6c699000d07ae34a800683d31a4c00341e78d1e001a0f2c6510005074e327800a8397193400541c98b12001a0e2c585000d070e2c180068383160400341bd8afa001a0ddc57b000d06de2788006836313ac00341af89d2001a0d6c4e7000d06ae26580068353132400341a7898e001a0cdc4c5000d06662618006830b13040034181897e001a0bbc4bd000d05ce25d800682d7121400141458906000a0a1c4810005050623f8002827b001c23e80048273001c23d80048267001c23c8004822f001c23b8004822b001c23a80048217001c23980048213000c2378000820f000c2358000820b000c23480008207000c23380008203118400440ff88be002207ec45b001103b622c800881c3112c00440df8892002206ec4470011035e222800881ab110c00440d387f60022068c3f90011033e1868008818f0c2400440c583fa0012060c1fb000902fe0fc8004817b07dc00240bb83ea001205cc1f3000902de0f88004815707bc00240a783da0012049c1eb000902460d88000811f06bc000408d835a0002045c1a7001102260848004810f041c0024085820a001203cc101000901de06a800080eb034c000406d81a20002033c0cf00010196049800480c702440024061811e001202fc08d0009016e045800480b302240024057810e001202ac0850009014e033800080a30194000404f80be0002026c05b0009012602c8004806f015c002403380a60012015c051000900a60278004804f00a40004025804e0002011c025000100860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e0028017000d005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x229232bc40b116d104e20988b686fb0df445a427f84fe22ba32ac0010cb9095612a88528ca71ebc45946518f9222d2131c263110111763e388b484cb099422e42dd85ba22c2327c2db1161193616c88b08a1f143c450450d8a1a2282324c5111141191639088ae8aef03dc44f8576836700040d946398e4622ba319c6d7115918ae36a88ac8c3f08e406c4283850622ba143c287115d0c3e124830e850b0a14457461b846e01a2058c0b1114102ce05988a0816b02d4450422d845a22b2016c227005905460a888a4845708ac45641ff800a07fa307c37f11690e161c288b487070e0c45a43fd84aa0ff20a6c14d11490176001805c82f305e4454417b82f622a20bec17d115108d611a88ac846708cc456422f845e22b2304c7b1116518063d988b28bef1ed445945f58d9e22b22f9c265112517c636988ac8013002444b45318f5622ca206c40d116d14b629688a28a5f14c445145278a4e228a295c52f114514a629488a288c714ac451439b8c3e22aa1cac00908c50d3e1ca839b11810d0e459882d09ce130a177c34f0686297c530826b0be20d0c52f826b14aa295c530853b148a292451982ef142e09e450c45f19142290c5248a3305de17be50b8a1901330264458434394860d0a251cc450946311a2f4c8b5087622d407a82888bbf228431284d9079d171656b85c515b1175641f880f12be201a2c1c58313810d0e1a18a4c8ae715cc67d45cf8ae633e2166c2cd13d915ae2b589fc8b7f082c1078845100d16f636888ac8b7333744208cde84c32fd41308bf68b6f2ca42fc8b2a8b5731143a08c46817322b411680b9045d16a62e9816d0446169e00282208b332d9c18a8b648b2b2cdc59c8b2916562c7447e8b148b1f2fd437d8bf68b131d3446142d591620b5447282dc846308c4456458781ea0e122c2c8ad046a235c11844b98972228a2b7c81f090d054e0a988a48a370b6448782d48a0b2114274c4d1100d122639e873911850f163868381878a22da1a4c43b02e90b7e45882df05fa0b721a2c3e302220efa19fc58f0b2a086a18ac8ab0c92228a186c8a50ade129a185c8ad030a06a436642c385861d0445742a98b46169410d4297870222d2144c3e909d10a06113848881f7167c2cc821a81f322b4351881d0dad026e15482a51181002e1448585050203e41718a8501f60d1419f800b052e0c2c1868a6514ce0c541a48a19142e295c52a89e913d6026c28288a0869327c450283491432295c4fd851b11450d265098a011422289c51d8a43149d0cfe19f8a21069209ac51b4345869209ac1a28a3b14a2002c53345858ada2aba144cac1157e16141448ab08b0b0b8c540835906c20d462b68aac85c70d442c2834314a20b8c1a28a3c8b0b298c1a18a4314990d0e1718a39146e0c54177c28d14390b8e146833f14450a361a185850b0e0b8c17785830519161e16689ee8b0b15ac4ff4583914626f425c89be8b032dcc0038b748aff2ebc0028bb08afb2ef42be8bbd177e083c458457d915a1a9c5df457b914631dc3ba8c788aeb15d44598cd7105e33522bac8ad19aa0f5466b4573916633dc2738cf48ae3345c1328d18868f347c0048d20868b0cfc51383470ad60c2c501433f868a15c4166833e8ae315ac50042cd93d2229c4f582cd00e622822b6caa31156169c552431197460c4445a81e3174105d60ba88a88ad727e404189fa8acf2fbc6018c0517ea2fdc5f4891517c11576111823b0441156637286ef095a155c11186ff118507a637786e903d212b411145578dfa1552243c80f12c22022176c8a105da0b9424383ce8aab1c0c1114553903e20320dbc8af114e135c2918859036e1c822a8c4f5091e12222a7c8b30cd61ed40f481f10dcd1536351854b903a2032137c26f0df622b22a4ccbd073232fa0d5c8a50b7606f40d582228a8b22cc3d889550f65150e29086010845149638e88ae8a4717cc45341bd914a129c0de85ba8a43181430483d88a3b09c413482208a2f2294325856b094d145603f82208a272ca4595860d114d13fe6228c47055a1d54457417f82fe22a2279c809128a2042278c4e7116513be20888b689db190c29344eb853202ac14e44e983c20df20e1c7870f12086a0ddc8a50376070c2dc44e790da229a272c8a30a5606b426ec5350445136e28a88a089a31ab4357821a899b0cb4195820689971dd445144c9915e1c8c4aa8724835b228c29581ad0a4d131e1c7822e898b1c7c45744c38f5a22ca260c54f0aa2230a25fc7d10f9a1f2c3e782230a92152c46144bd997a1f4c65f44bb8ea21d5c11144ab903a1aa440444a78b6e22921c3c38711e20e020c6cb29031a2caa252ccfd087e33fa251c7470e8a088a250c8ef02a112763c8878f0435121e26a88ae890b2b745784483925e14c2240c727115d11fe3448847083511f620c88c088f722940aa88f1029d11e63e189590f8d11de3848476883f339412a8ce6835f06bc20f42ad988a0ab462344778a721df223ac58d1019020e04188a288e7305c616447199060924642446b9a0211aa237c2d5116111b6190840a889b1134685446b889a3422234c7cd0f96230a233c7c511691196452837706e60542230c6711165117e2af822288b70b5c4584459908a202a226cd0504c6341a223c4471145112e45184b7088911264a7861e888f149c49b8528888b) (ReplayFast.packedGroup 6 0x1ec63f887eb0b751ebe02280308f5b0b9c22d47ab8d96325c3cd87a9994a1e9e65a8cc28f471a2441e86ee85870b0c110479f99ba0fac66f479b8cee15ec22685cf06a211ac1b0479991621934488845a8f2f2c1c58e447f896e11fa0e2c4c3038a17da3cac38111691e4e456881d0f1719b43c1c5f5033618ca3bec4970a6a136a3bdc8b3103a1dfc1c94779914614cc26f852c8eef22bc336886b098918c6450875f0932228426c86310a1d1dd6459866d0ac60d0a382c8a10a66134c1e7439391661c3c38c42ed87260bac29982ec8c1b195c21c88a8866b025404b8206838f0cd40e388ae8aab1554303860b0e091556301860b0c1a181c2aa88c28e0b1c141114773907220544084753915a0f2401d822c82f705e4477817a8e9f025404b86f08e9705c40b7868a8e931c240a947478ac21fa4298474582b20fca066c0b90dae04a2065c0cd019623023a0c49105011ce62cd8597043519e604185268cc3198433c86548e4f18ec32384688e4b06b423181a90e1d11e623c88b483571b9437481e70355124e24982808e471e6445b832986521e4c45a47218b3a2114403471f916621ac33686528e3b228426a8533079d1c6e11183d90cfe1bba38cc8b30bee180433487138ac2088a0f6c60103da130a388c7810f06086a387c7cf0fa2088a147c28f114105fe454817d11c605fa250c8a50942053a386c593103e204a384c19d033e2302381c1b9036500c60188097021e00b2036c1df0365019e03680670cad1bfe45b84390cae1bf60b8816f040d03be077861e8de30c9c1928206824b049447a81268daf05640ae82208dab164c4128486870f0e1c45a44e789ce22ca369c8a901d2061c0bc456f8b2615ba024c0b9045e049c02480db04410be617c8761115d1a2e10b8219040d19d63c586738d021952338cc5118a60ab461c8c1b184919be6108c3a8b53308461a459997f6303a2c1c31117c916065e88be48aff2f445f5457d8b0215f22bccb2f168515d65978b488ae7110458c457196062c622b6cb03163d0d6e1ad8af086970d2c567456b956a2b3a2aec34b15910dae55a8ac886ab0cf42cc8bfc867b0c442bf8be686230c4419e835506d62e5a188c31117a50cf62ae833d0cea2d6a2aec4770ce62d1223bc4570ce22cc222bc4410cde2c6a220c4410b062c12220c35b0aea2bca1adc3530ada2b7a1a9c34b06b62b2a170c23705c10d2e1a9834b156d09263ad824908ed0fce13887010e0e09a42ae43078b9605a42d441a5911615e20d1c1a503450b2e18382ca83a30c1c0e8404b860e012a199c3f30665073e1f981ce86631104198419188ae0642146c28d0d150c4e1468a49062615c452e4353851a0d4c2b58a4a883f107c2b946778cee15ca368ccbb19911b3e65c8cc88d9b32ec66346cb9972331a364cc9919551b1e64c8ca88d8b319c1bd46c39886315a35fcc4118ad1af66218c548d77310462a46b9982e30ba35acc1918591ace5f88c068d632fcc603469f97e2302234ecbf318111a6e1af8bdc86132d3c184469996a20c2234bcb2716751a565928b3a8d272c9c59e469195f22c3a347cafb1621002e0058aea8d1b002c574468b94920d4a146c68b051a287a345ca1b14690d1e687834686c334341a343599a1e344a1a8cd0d1a250b8e1718ad286770b8c568400b85c6002c56a42ef86762ae2171c68b06a20d841ac82ef05c62a0a345c33b157919ee19d8aba868f34441a3444d9a0611322b9ccf10ae5173e67785ce883f334c20f467799a2107a1c5cccf071515ee666838a86f731d41bd436d98e60db2238cc7108e215ec63e447188e232222cccbe30aff0c445e7435f973e0d7a1aecb9d06b90d5e5cc83568afb2e541aa431186d615f42bf8b9306222e922bfc57f176515f62be8bc086132d8c184434d96c20d321a0cb5d068116065ac833c86d719d41b5858116ae16645b445818b022dda33acb410ce72cb4338cb170cdf2c042c1caef0aeb2b6c2b6cac706b70d2c559435394b60c4a1a5c5710ada0d6c1a98a7b14b20d2a2b6c56d154d15c6523856b943628c2166c9af05990e364d682cc868f0e341a385711a390d1e1a38d24871b0e342b585711a3515ae1a38d22883f107c671857519b5107e20f8cea87170e2c670857519b10e2e20f8ce886f70dec2bd8c8086f711c4646436d86da15ec63f436d88e2322a1afc35f06da0c445d6436d8afe2eea1afc57d17910d761ae835f06222eaa1afc57f17710d762be8bc686af0d5c1ae831117510d762bf8bb686af15f45e2435586aa0d5c1888ba686af15fc5da43558afa2f0a184c30906aa16645b843558b022dfa1a6c38b069a16645b7434d8b022df21a0c37b068216645b643418b022dea19ec36d067a16645b5433d8b022de219dc33b06be0bbc53f8356867715b4555431386260d741aa834d14f90c4e2b68aa8859b0d042b582cd067a0c4c19d85828acb1594453465f98da0cdc63545518eea228a205c33f09a2086c2598550823322dc21a840a81b308e408c80ef01b116266228c4709fe1622265c4cb05b11306113855080d308dc0408068897f1f2c3e684c1097d197611b806f00d111be3ba846e83430c540d043cd879a22da32dc5cb02d2295c52a85410a7616a406188a08cb30a74485829e8a23228428889330759103e20788b68893112445545bb8b76))) (q (ReplayFast.packedGroup 6 0x17d6336881d0be924fe26c893e9293125c31541b3899a06ca49fc66d10d61ca249dc32111692426631836c894f12dc253486990d222ca17ac6f105e921a638785610ca5167e258859e805f22943b28681005d17ce43485f28d4f1a9c4534279921222ca04cc09904f2228249bc1c309e524ce33d86c69263246c49188c092530d4c1ad848510322b0a493cc4d0fbf22ec62f84708b871f7c65f417b82f622a22e0c5c30b81249600f801d0186228429d88a2911b22cc64d8ca1196e1b4433b844d10f611ac2e7888d0af5219643285f28f6b1ed41b6492397ea09bc5fb491d8386199c32a491b97ee2fd413689198b1e22b248acbf5122a2fda48bc4b70dd1115622a88b09223168c3c88806921f1a241e8490b825e2364096431f907a0c7a484c563103e130a353c9490a45083e10786a71159241e05f8220920b22a458985b712072c7459949018af61ea645c87a8830706340c188c0870b0df405b8384840306e410082f48b2b2ce42ca8b1316390c8e191806c8bfb123c14045fb8bf617f411148ff873e2302479cb290c0e2caa477c8ad0462240411748ed98a2330c6318cb506da23ae45c8ca49057189c41585f291d322d41f0837c91cf22d41f0838491cb0e843e988b491c322cc2b2853088c30a74483829a838f071c23088ac91af235c459428f8c4a1364287407380e60a3a46fc7e911bb000c11048d78ca624ec2fb48d380060ad411048d18076049a467c0f106f91a1634286548d0f1a14343837c919b207442c48cb8f0604aa314c6230c5204a23c1c56511650e464588453072107be5f08bff1802163c5e68580816b22b401d83cb045902ce319878303de088a02fc0b300be02d2464c07d05b905b656b8ad902d205b411044dd8a661372463c4b708c523160ef870290830314110465d810219723cfca4304d51e6e28185910966124a1a1c8b30cca0d0a2dcc23f044503ee45780fb0c890e36459838d196e1b44446879a85f30e3417c879f180a30545ff884085df16e456288a5156220641778acd15c11eae1c682f90f3e1eaa362c38d0f3519ee17c86c488e30be4238457d8b7219ea188c65f0af90b362dc865f059a0c445f543578cbe0d5a23bc5b9059a11dc5a4435d8cbe0d7234dc65f0d350cee2dc833a917f16e4177434b859a16e41a542e38b720b8a19ec5b90cbe0b3419e4583859a16e432f85828ae716e4166857288af16e4166845686ab0b342dc865f06aa303a2aec2cd0b72157245ec2cd0b7211dc5a1435b8b720b341ad43538b720b341a9426b8b720b3413544418b720b342208b1e8d23002c348468f80161a3a33bc38d0ced107e1c6841e87170e341c5457b871a15ea364c79f0d911b1e3cf86c686db0be41b6437b85f231a41bd48bb8f3e325245cc79f192d13ee27d84fd0435227e079861e913b03d40be459f89ea167c3a0489b8b2a2bf45834899902a206c46146078c16181c11148978bb6229a210c8b504461c3c33f846683c7078c21048958c8a254431c489397ea0fcc5fb4891896e211c372407380e6229a2f7c209041a081a16cc8b105ce0b6228dc51b116114ee52b853b14a913e650b8a190bde13e4450428d915e3074156828c911f1c3c300488d9986331425e8caf1961222e65e87e9197d097612d825d11810b6e45882e705b5222622685cf08d621ea350c6a10d4a086a440c455116e221c455487f8fa60e8c45a48299162082c17582d68f8f0c0414c47b3903a2042346c6670985002e2dc868d00162064561400b8676002a3cfcc8f0e4632422dcca771166159453c438d8b7222d466f879f105d0b363d982cd1052228424d838c8f6722b41c6803f0599197e3d987c711590be66368c6b10fa197c17c88ac90fb01f4450487b9a2a0d1a437c5c515610f7e45a81e107be0df2436c8af09ae1d5c2924289851222d23f4c7e90fce088a1f5c3eb07c2202a3a3c7471165218e1f583e11021217e45985610cca130a3d6c1e106020a820a1c7ad116105060a181410a4d216645988ad04461c6433481f10c651df64508535092e1df442bc9310c91214e29b853911851df63be88a081f724cc24040419146088c25684e4805f229442284b701f606aa016c02f008200b2428c3010aa20f643e1871a909f0f841df47c1860221143e0482f908a22923b4c82f11651d9642284b70dc90bd60ee81b280fb01f43b482f5115901f63b288ae80d701f4035453d8a7e14f4461484d9162084c424c30105a9210660987ab985630f43d54835915a0f6411186690c6520ce21b841480f701ec03545c18b82088a138c271045517ee59485fb16550c4e2e28ac506d50a366128c39189909ae146826b062520c603886d690530e3401e82cc904f2f545f445d795ae175c56c4823997a1fa465f481995ae058456c42b9988a0ae462348178876078414c8917054520066508cb08fe30d441b047eb95ae174c56c47db95fe2c1a2fecb290bfa2caa25dcc450976311a0d8c481036213123ecc6630ca91f5e1f588a48fab085410882068f931ba44ab86ea8f8f2e3c2308b9085f331ac17c8c6c8f8b2ca43038b2a8f8715441f284ad11451eae36186710d8a318c363836d0f551f062a886e90f7f12dc45140f9915a19b407c40c394ae295406180c90441059e0b383fc8f6f30f4628406b80d6186a3dacc5118c51ece5c781c71721) (q (ReplayFast.packedGroup 6 0x302c25282f88d9312943d546c5894a1b122cccc0b0b310b364ca899d0d920b3223bc99d132a11da35ccc0b0d7111ce6058472869726741a5433d933a265419e4583933a26542c14573933a26542b94457933a265422b455d933a157245ec99d132a22f21adc99d132a0d6a1a9c99d06a509ae4ce826a890b26542424441932a26742204691932a1a42005c99500162be4588444d894a1132235c4a508d527466058c12939f265457b49cd932a2bd2471cc0b1829126e24d88ad11c608d224dc75f0936143a3bbc75f0eed120e241852c8a871dbc25986e487eb150c1fa842291f722dc20988fb0819272e27b84dd0a31238e03e88e2939301f411649c78ede1d924e2c8a309ee1dbc3bc80408ea722b4175875286ab2654605899d067a16644d983549113129420f8888938725cc11d87e891c31e0c329896711c1270640f8593101126fe1ea812891a3207445683d5103e23424dec4b7035a06aa4ddc8a5096e21142dd49b98aea0d024dbc3d510112436486822a836b22b4110838f036a08ca4dac81d0f0a20220bfc07902fd187e062839581120882182c3050729039e07380db0c3d26ce48a8be0894b12944d988b519fa21e467f44a5894a22a24d9ccfd087a33fa347c99515ee1a3a2cacb230b29257e1e7892d075918ae27b88a28bf317e40c588a8861722b418581a912be18aa2d0c5a1022622924cac94315d9226e4548b151642226a4c9c993132a22b24d8c4630a120a024c9c8af05aa0b7445083371325097e01c825f11dd24066288900935f23ac65a4475904a11d22eac59d0ba926b645987cf0bed26ae2c089a98af20c42471c03f0a1d0a7e14f88e30541269e5948187165526960c58afd16562c1c48149139162193c489864c934701f416e49a1933a228c521853b06a5267e3cf899d942e026450c499b96122c744b24943928622aa208c439082126662e88bec932f22bc3af8992932b22bc16e82d50ec222844c9c4d90a49240648489009323114c45846a98d521aac10d498f840e26360408298931722cc40e85f6931309cc15049878bc2178c10d49859162114c45c495b907e1dfc40648cf916a1bc40f088ce88bb119c4ad845c8b730ad43a885b893071794455498197ea14745fb497f9806159c5fa8bf712d62f5438088f312fb0d045998b4692f72fd445dc85517ed02160428220869b15fc194406184fe018414343418d920d02184c6c90d262c8c1848b370d362d2c359834d08e6174435d8bed1266300c3658c1511761b12188c6c9062125e6364834c8d331b2434c49778d920c2219ec6c90679160e364858286ab1b241aa47698ac213722dcc5b904410f563b483d5115917ae2f588a690630a1c14181bf1061099620c841d02bd014e20e826480a301440298174871303d41c4405b8542016c14c46b597aa2fbc2b3869d182a1ad461486bb187a24cc62886cb12121ea4362487b984a30fc36189330d9619dc226887b08d6173c2bd8cc3196a23ac4848c510ce216ac61847db966e16542db87da92eb1e242b7497391ca21fc11049718c0e229a2eccad70bb22b624b7c7c5114d25b645284b70c8606f24b5cbf50e0e2fda4b2cb3515fa15c24b0cc9b1941237e43f88e511bd257627c836a8e77138429340fb915e1cec07d48e9916a03d447449598c6e20f44a7492b916a0fa44a744d591421354495871c8d932d540cb8b5285c71b2417188f915990b8e1718ae491f32b5c56c8ac511f22b0a31bc63712af20f445a495589fa1d022a0c453028514c645985630cda14c44b284c2850b15042a382228157024c055828492a3031405e82848bcf176c2f285e7115222dc21b845308d9253e45a843707f52536459865312a618024a1c5e7114d247628085030435057e0af815b118123f6107845a81e7004400688b50de210dc0798296806f20444a18806805300a401b814c917730a46618c3d196a314448488ea917322c418086c690d32ac42b58ae115c62064561836a909718e406087f1866e22b2363c8b104061b1a3a2c8a5096e192a393cc4d189e16ac61885a881f719ac07d433f820e0cfa392c4dd0a5d1b1e17282dc89ab1354450464b914a192c18644d589aa14cc26d44c199820e2a19fc33f09811a5e45782ad183a15fc6028c15185230f4628890911d632d4661841f089a1fc423585cf071633046588ca10fbe0a34609832997fe09840f74289916a10d4194828884c7218413146938d2e1a4c5948b2b16422c5447e8b12889311241cd8455116d13e64518a4309f209aa2b2c5630aca15843a2812a8cf7228c39387248cbf19ec32f437b86f6197a1abc37b0d8d0d061a0835686770cec57246c985c62b9a32fc8b90d9111c645c8ca686bf11c46248c6086bb0d7432f835f17bd1f5e1ae8bda8ba30d745ec447188e222ea1b6cc6506d9173615688af097617442e685888c6f212c3eb4197914e18dc0cb88a085eb0454434401380260bd2084c109123924fe3af893e863f0c7c45a48ff91620c04101864e8f870c043e1471589ee18ec29b84628c1b179445b85e70bb6183233ac7150ce922563bf88b28b0f22d421b8586874f0e9c459442589ce10922cfc6ab0b3d0806192820090ab1c0428e87070b710dfe65e8cbf0a9223fa060c895115d029e45a80a701820dfa278c45509e2215427741cd838e07322b5c57d0ad5) (ReplayFast.packedGroup 6 0xbbc4e68b07163a2cfc45682eb179a08cc05a824317c22fb434e897f11c61ae407f84f9122903fe5e6857112ca2d1c07f41d3915a228445888b7065211545e68ab1117e0b8c34789cf15fa2c2c3498a0b145a267c43489cd11361a6434d8b15160e2c7445388a919da32b445a8ccb1166326c25e81d304062f844518a430a7624a42b88965169a25e42e88bed0d3a2cfc26241d3916a22cc25e88a710d61dfc64d88ad1156228445888b7065211543538c5b110a2f3455888bf05c61a3c4e78afd16161a4c5058a2d133e21a44e6889b0d321a6c58a8b07163a13643128ced195a30c431b8ccb03a61d6419b82330486228c5218be10a7624a42b88965169a25e42e88bed0d3a07ec4ca862f0a6615e40fa8898898b2f345a3897f0682238c5ea86b90d9107d6289857506822f5445d856717d2306c47187170d720bd40fa41fb914e0f5451c86af0d5a261a0fac79f05f1074e45388b310d6228426c8625115a0f3c287803f0af20f5411682e5109613140fa87a50a46074c0fd88988af3229c459877f14721abc3568986865318dc4558a65065222ca07fc34117aa2fa407f4329914e259c35786ad130d03fe62d88ad0d92236407f844f13a22ffc194891b0622060c2bc4a65914e22d445588b30efe178c4f84a63830e2372210c13d022e04e421046c9915a30c462d86c913a20d34188857916522cac3e28187112628d417c8c1b17d222e45f047eb962a2ccc4b287eb11e5062e5948b2b11e6062c0c385a6947b2ca4595818b030e0e3a505c8a70bb622aa407c80f147a259a0adc15b141529862388cb48d4f13dc4514197832e1a9a3cfcbf517ee25ac3cf4a5f8d0622423f5c7eb09090d365e6834d115927ee5f089fa93d327a42874a3b83c60a62317c8a109b214dc3178994922b2ac44528ac5103228ea0f7c9d1122a07ba52ecbe9148d0ade0e18a3885630ac415b88c094432f842c78a2094b7026c1504a59958a05245614a5391620bac3a782d694a32d2c4bc49f7997a25cc65f4907915a00ec4fb404d80b601344834a4f95c227324b3c80b12ce201a526c3a31125292e64d8c31187a1b0c49988b3184a19c461c8909193621ec4758cbd197e208c44683a31493234c49340138026081a523cbff13a1291611f828494831f343e588a30c8612dc23181ad147f0c643874a3d841e0f544fb88b08d6b22fc17189cf161a165458486b514770dac24244a58ba20d042524849909222c2511ca2f14aa288a107c20f11610cbe048832e947320344a38810846b20743bf8235128e2032508c6a31421087e5fa8893043a087c0ac812a91772fb434e8473179a30c45ea84a517d2311462382f90eae22ec5fa4a378d8631444998909142922ee5f6869d08e62f344568c3117aa12945f482b911760be251acc311126234c50fcc030d76238c4998c290d9630f450f4a33890a2c224f8c5a313e20aa2518c4850ae128ae15385148b73311462382b90b7126ae4d58598945315e4188858112f61662513cbd717d116e63ab85b8944b2ffc4e88c248b9719b44c5423b95ae2b640b6823b0b95288e55888bf05c6273c4cf8869139a2c342ca8b4b12f217445f6868f0d2625dc34d86b308e630c418482f905720ad45f4816d17aa11044be4a2197d20be250fc8ed0d8923666188c2b11b128766588c25194230e4493451585420a740ea851494372d1c1a048418542016c4204a1983b60a6250bca2d1142228c521853b0ae5236661e86c30ce224cc48486cb11d632d4661857b111108ce11988ac885b10b406f82a0846b1dfc3d94233846a23641194a158d9623ac3d3c7a70d89284e24b85bc94231dfc508883d128e1eca508c83d0a99283e3918a0d8a9a22ca16bc2d7116116ee65e89c3197d12be25785ba8b9f309c61c87270b9e3132505c1930251282648e821b09660a02290ca0911650fd629083f4941321ac3bd4a07923a280a502c5e30435280e321894b0735280645989ff8cda207443584c2933b228c452899d096e1dbc39d49fd923a06b24fdc93113f316042cc49f7915a0bac11649f58bca22da4f9c4d10a8517e659485f9165527c62688654892b12544f7c5350a21102e10d82270815180e30188c293db137428849eb8cda1492386c77f0e19250621c817a88f3250423c477195861dc445249e9830a0f3a4f3c76503ce139243bc877116919ce26886728ee315743b849e589ee228a339c6670f0e19ca4f1c6670ce51dde26c877693c317e411040a18146028215acc45056a311a4efc81d0d46204a3b8c48510de24a2004c771001111e608b813908f1010608b80408143028409344c1998632c4260888891a7311462382b911a612ea4d6c8b30cd626b232ac6670d0619524eec6670989172e2e585d30445276e4518643138926564ca895f1159276638387c2926b24d42974479916a1c3c32884790cfe15a4111499d89a226724ebcb2916652756333898690ef21dc18f41a782ee069c2dd49d38ff21fcc1cd49c98ad211e24cac511007e26524cec8a5096e1dbc0d6802e932b257c4e483ce8b07160c2cc49618dd624bc377474189661d023cfc7010445173e1568c1a88d7173c23546b5933a1e7a252cc0b094a1ad243dc4a510f50e362528471071a2582494c995133a24a234bc4a518161a5a184cc0b094a0c22446c4a511191eae252838c85f3)))) (q (q (ReplayFast.packedGroup 6 0x1c2c4f1425f84be22b2208c411116d15062a088b0867f040c19f42f582660bd2151c2ab08760c0403f81e10545042608381088f4f176c45547778eee22ba3cdc8e1116511764af88a08617117445a4185830a0c2a38ac6a50f351c4e38a88a2808f12e402340e38f06038a2e7c5cf0519187e032861e862323ac44642b7856e0c42252cb4b168e25e4252410194ae295408080c28d930b9c3cc46b591421d7c1478491130d09c60b781710bdd00e601c82708d1f1d8c4324655821e04341034635917a0c42118c231114118b6316862108d1126e0ba805902f908c624d82308c5f30fc3da450f8a1e22c2301c62f133511de45288a30c8626721a0c47706810a3e14788a089f322cc40e866d0985139634489f2898b228c26e893509c912165948b2b0a26180a1d5c6bb187a24cc628837192120d3665688b51166326c25e8a1486531b2c3d342978ebe208414b42ef875e24fa169c4850ad90ade57e88bc852f18d42f9406b8efe22ca026c8a7115627d402688ab114e18dc03585e30bc218343548455116606de0508966825b04b446a812a83430bbc4e641378602205a079c869139903be60089d0814320742d185a50d520ada035c6370e4622cc40e86a31471013645888ab009a2204035860d114d01d6101884880d72f3455888bf05c61a3c4e78afd16161a4c45888ab009a221c45b8881115a028417584f910d2273458385950d321a6c01d8075086a33b44a388a70c6e332c391836f06e20d8c1b983270e9e294c65e8caf193623fc47e85ef17c220341ea822b1286176c59f806b11522c541d58b4b01022c7452c897905360dac2e880bf17da05b434e84850341028645388b111560134440860d179a2ac445f82e30d1e273c57e8b0b0d26267c43489cd160e165434c869b116222ac026888719da220403a88a719960d8c1b98cbd195e326c050856d0bb62cfc4548b15169615c44cd8979168e17441a08bd517de1a74262404d9156229c4fa804d1165038627b8a02809b22ac4538637026e1b2435a88a700ea22ac458834d115a00ec21a86370b3a16842d288a507b623c41f38713009a06dc10680ef05f60b3c3ec82a90386042440881e307aa0384378860c81df22b4104820d0b3a22942d285a100760bac21a851b089e0a5c3c381090caa20440f183d50542016c4c780f3045602fc06f86d7019e03bc09442978b4a261a0dbc8ab11620d3438988a70b4a18dc48383d51472178c0e1413792ce1abc356898681c302040b8829b075605e409b80e10252065438440ef83262302026c59d114a23c42d285a1114e22b401d82eb10d610d431b874f012e025440782090bde0b4c0b780ef01ce1bfc41987830f0a20441ea822b0fb20ca41548667021223840f1829705a2229c43582a100b6013413b88df0c5206da407c8a7120e0f5451c8787130d1f662f188a68e2722ac45385a50d5a261a364c8a70bb622aa35ac8a71156176c454434d9146229c45586370fb22f3455888bf05c61a3c4e78afd16161a4c4cf8869139a2c1c2ca86990d3601d445588a1114e1b243898b3f169625e42e88be117da1a7458a8b1d12fe238c35c8c5b1862167445289151032266c5a3834117aa290c2ce8ac5167e228429d8a2d179a2bf44538ccb117a0c441a6858113a21ad461585cf187a1f7c361867112120dec23885e519da22323ecc9670f4b1abc38bc6ad130d1c4e2ed88a68d930fa445288a30b3a13dc50146b595fa229c2cc835517ea2fdc4b5870111e518be0d18b328af3035c4604575914a2b1440c8354809b013415045679162143e172864e87ef24243ef837b07190fc62428005134a05b21f7ca5714aa2914061433785f623020cbc1291196065a03ac637116a01d445586a3046a22ca198c7d5109107d62d182a90d521f620e9c85312bd068e2db8b14830f20744ad412f81fe21ac4594101800a0a1207fc12f0f06130a03ac8a700ea179445540d19652155459540b596522cac0c389e0814328b44508ab11146290c29d892880eb22b445881d305d600ec45b88ab141622a421c8ced162a2f3465688b5156222fc171868f139e2bf45858693114e18dc66588b319361dfc25e80ff1106221422a8a4309f221a44e6889b160e1a6458e869b016a083c101820d041228e45f086ff07aa08ac06880750c9a0cd40508b3f00ee019c5178b4b11a225e404e85d114aa2fb449481a2816b2f3455888bf05c61a3c4e78b0b0d261a6434d88ad05d613e443489cd160e2c744518c5b116a22cc25e886b0efe326c6568c311996241c05a82dd10920b5c1ea83d30aa2040417d8be1167e02644d6818316962ccc4bc8b470ba20d045f68bd50d3a25fc5f484c511c615c435c891505f212dc3218a4112d606b40fd40ff916a22cc25e877f193622b445881d305d600ec4558ced116e282c58a88a9179a32b455888bf05c61a3c4e78afd16161a4c45386371996203c2ce88a5158a0bbc40c89cd0d6a2cfc583869916962c7434d89790ba207d4107820314722f841ea8bed04561a744bf84f901a2238c48a86b901fd0ca63bf89f1101d068e34e81a18ae2259426240758c6e22d4459877f041e28e41ea88b7115210e408082fb07de0fc41fb833103460cbc03b816f00ce01d427788d10256064c0ca88c101ba05f409b81a081430cd403b8067014107ee389854483eb) (q (ReplayFast.packedGroup 6 0x180a1adc35b0881299e1ad8a7e939704544e541b18362228a1bec37d1141139608184e492ab040c4aa499594ce22924a4c94911590e261f4838892cb1794455434586422652102c205068901ae1e4806a85ef0bdc4b244b5896a22da31fc63f116d236646c88b6955717944554a918bb622aa44fc32702de227a3d7ca91115514a629488a2842b08543d744cb85e2132a161c2c318890c4e18980f2866f0cdc52d4aa98036005c0b6401d804200740b64aa78bca22aa310c61d035916362c68552808f011c0a84175862a19040ba437d8a6e1882047c08f01220df2552c81d090d26764d4899c87f718dc41e88b508760fea4efc83d13bd2a8e153829e91a323444564aa18c1a22aa54fc98711551d0e11f84a2810b054c015808484931d0c3b58248953b179445544c19166326c2604a9b838e09fa161cc4705720b0a260cca109812a6645184dd0446137c29544ed914612c428184ec898322d465684bd098124b649685f092ab1aac154895489cb20f42724a97879223ba54ac98711552a4e0f1860e8057054c015814a9523252c1cd496992d2202a47ac8f502992a3e40e803b115906ce0d98206951b27cc45541d7916a1bc40eb892a951730fc36189330d9619dc1a3846b0af62a266618cb511d62424543c2ad18a12a16273885b11f52a0e0f1868905350a2e1458c449503114c4584a7f8882286a118c58504610e1e45a815902ba1b5c0ec838694fb229408883e314cd296652c88b692d325a44044a7b8afa22945628acd14151f6e583889b16461f6a218c09908611fc62a8864c8ec31d843f8460389a2282202dc30103c2016a2e5c5cb11650e1e42083868883267c2be8acd149e2c242208603114d29e66018be91096291c5254a77998629d62bd888894e7126441685ac886722940a983850dad00d60ae803501fd02ce3b082e701650ac6451870f086612b423140078e9a0ac43aa800693c32f843eb89e092931be44a449cb822e125c4e541a388ae068a538cb150c6929be5e5899c9113107c444846b13e60d4243ec72309f10bc6178887c94db22c419a82e708b529ae351883d14c928fe51f88b094d30a742a886e494cf057402184a094cb1a243b786e48a6314c44594a59886e100a1a4c8a901ea0d22522c0811405157e459881f0efe157a520c4730d7528fe19a845a8abf22cc2af87d10a890c160cf830488f31e0423c44898c7612223c5c78b115914c64358530942b199c13c4a0f85da154416e445f91661c3c30089ad08bd14c6459882d0a611c36268870c9273179445b438988760e22294c52b127214a21c4c1e10711239e45a80f511cd02f605e8a0e87330e7c1cc88c0941f024c307416382c62302252c69b09492836110838f0086095a505c819149d170e2e18cbc940f22cc2af87d10c1127d64588453011a0cb44fa47cd984e326c2e78c390fbe314c484831186ae0c421efc8b5086a0f7a219c7cb0f9a28fa182c4330609280e454843701ea05d244ec8a9086e2272481c90314350d161e48344862715ac5278313087d1a6645a84350d3127d619a83c28ea72bf45838753114d27ce22a8887116d17ee5f086b30d3e2fd45fb896b17da1c042e885fb13e32ccc419406b87aa01ac51c48f18ba223c24f0cbed13c1278e40e86a31471108645a877f0841192645084970a6a19224f0cc3113490a3e45084fd051d0dc664d8c31187a1b0c1b8499792c6265a4ebcc030d71274617d864c939f26a42db88a6939b163c5e649a5915a2f2c2c78bd518061ae4510499d97c2163c4fc499b8cd6264a4cac72314192636507865692ff0bac47f4681897631322a5c681138d0d66354854a868f0d641a3462f91d63094317497989b22282448c9430bca195a42ec4e710ba23ea39dc68b066a01a223fc76f08fd1206344876f1121068e4dc81a3068106c632185970e72247439d40b3836202cc240471b87b21c6c25683e48c4318841e7426390e2098a4bbc7d717d925960ca8052861b0c344524007800e230a3a9c56d0c0515e60678578861b1ce4186821a8c7f05bc1e644b582e20f32186c4b50c7e0c3223cc6670d090d86456820b0ea50d461a88360884322d423c842086e324cc33883708b9310e44c643b7987a30e44998c51189a24241db43f187e2275a2e3c1a704450a1652b828514a90de62e385c911850a3e450875f09220a3a1b9c37906e6195a4afc91f0819256e2f088a6927f1e1c3da493584d60daa478cbed11c7300c42540cb94ae032c52a48e18bc2229a46cc4350cad235652380ef12d6160447989a8876f1f7c1c6404d876e0132468cbcb1179233e61f8c50917b15fc2c78a468fd7228c04c87d8809b22ac02688a70fd622cc2f186738b4619cc15447eb9156229c31b88bd11650fc658a88a90fd60fc44b248bd88aa259c35786ad130d22ee6618879997a237c65f483188e222323a0c8af05e620c234cc011001a233a27ac6a509ea1d021aec69906b921a64bb835c8d371a6434d444d92ee1a6a1acc44d06b10d4622683508d73238c35c486591c630aa425c8e318510cee19d89ce85c70b8c4e74833969a25e221fcae3139910f621e88b510f210fc45448218bb622aa40bca0711550cc619888b08d931b24458431d863a22c203ac0751161038607088aa901f176c455432f8e460cba24ac49511411f6650188aa8f6b) (ReplayFast.packedGroup 6 0x1532427c84f05c6267c2be433f8d5e0cfa17fc2ff11492bbe135857c95db2c3458485949553221c3c2856e867f12cc19f484f967e2bb422647e38642213a2ecc8a9162616dc3f145a78bf22aa42ec85a695db002c3498afd1615165e0058b0d0d2510ce58988a900161a5434985b715fe2c2a078c8b5047203c4086832709a22b9421943f9914a165c452864307f12bae52380ef1126007415b49cf88ae273a537ca6f11592ba65f08be903dd1a16356868494e322c4101850e939f273c5384ae18bc2086a4bfc97f11612a06540884c8a8322c42a0874b0d1525662ea88ac861b2294423830c8f1b1c8c3c6890c8e8b1d14452482f92b220ba4f5c86b13d525ae618828c8d1b22cc435868c92772b8445b48c3935218d43a9c96f0ea5174e60e88af0cde25aa0c0c1810dc914364568497030a143229fc5db11510c6656b8ad9155216ec2e988191149072e65e8cbf0fca170c45185290a4e072c18c88c30a7e222a0f7c1ef148d0fd6442888307e9104e45b845308250056192834c802300540068011116e133434c45818f0e261c45340ef948e03bc4d9858083bb22d40ee892a8f971dfc2a9468b842e1a2c19a806f00d109563e58254911b216c4af47ab9936328444689f30f550b0616082bb02bd215e1058453077d12a624584a887bf24ec1ef44db90ae136a439c43d10e6195a573c13d12e11d36622874d188d2b9631b83e112cd2b8e50888b491eb23d40a54ae186421a3a53bc8eb14ed130665686cb0981152e22084d10a9517d62fa88ac8b8b229456185c515b52b7e3ed8a50924322c41788798880713bc490840294571bf41c047718ee215c2074c0e9145505fe0bf88a8945710e45154add81d22292409c59d107e204a324c8a111661d7c336871d0c9207141114119916e0c9408c47438e860b0a05bc8a5116a161c4a780b700551ac61738a3e8d3b1a7435889b317d9231e46388a29323264456e4a199432081a3a2c8470e892b762a882a086d7267c1b546ef81ea1bba460c44f08a2230228bc5970a2d20d641a88ac9387270c304483587b2284c41a4a1f8ba21acc5f68473143d252645986690f9e18221f8c3f1143516f64a486f9092e16f213fc06104fe1b5c0578128854322c434582d48127024c05d82a095b72b345274ad5916217bc1758a3e8c1318244594ad38e46116c1dd884514710ea622983a8851320244b4828892af07644ab4abf848208ba182c45106092356150829b0aa219e2346c8b30f021a3234cc8b708a61bf41d44605916a0fa434c45ff916615840e486050bfe226430042bd857a0c3a3f1cb21166d1f763ee87e31185021640e80848c5f2f842c78a5c894f2afc46a40658652291c317405980b2019414e42ff908a129a152c2ff054a0a7a3b5c2130ed5010608580408a33136428c4041822a01024dbc4dd136d0c4e109831283ff06fc0ff4ad191321da2295c8a308c614ac041817488db11b445b40e981d205640aa4acf8d461c6a486c3a9116d021654783d5121a22b2015c8a901ea00ac44e8a0300b20212563c4b9088d26e62a889a28f371e6c46b85f707aa04924dbc62509a507c60f8892c8ddf26dc452418183021bba284c5090a0e13224dbc3e902952436486822c936b221c4da468f916e10dc32b462d8e460ecc4db41fd8c5a11a438e81fd0d1d24f601382dc8ed7083c1018ac6845b0f54547822c8a5b228c29c876b0a5918262fb893d0c1116b62b185ac90eb2bf40d1483b837e08ca004c8750c8e20ec0044769916621ac4d687690a8923261808a2a804f024401382068ea7269c08045a7934e169c47944f58b3a20fc40344a7894e2292269c4d308b905960b288c08683169427a417f81d205fa189c301119105b64948afd0ae2267c1898753114e26e41a085f911e600140b64acb86020b72564c4910be92b1e11a88ac906324243ef86fb86f620c2134c6fb04d222b22e3c96d0b8d0c1e56c8ad716522cac2fc860b060d233646688b28b7b254c2de4ac18dd206a60d684630352088a522ca4511512afe4d98a46957b24144d44abb97d22ab65238aad17ed2ae657e856d156f267c48a49058bf2241253bccb50d9a29da260ccb5098125e64b9898a9227154448945858b0a25e41184a63930e22aa1fdc83d108a22d445281df07f511b621a846c920b16dc47988a90006269c11044a5960e1a4434983090fb612945948b2b11e6298c48248db91661dfc13c4155914a054c46d8154901b164c45544a3907a134440640fd928617941c040eb8946000c161408b8116037407e88c0810b0214075822085df0e941774ab58c2a187429349458b4218dc4a289949567114c54241ed9166158c40f81ec82f3020c2718178895312a41404a89803a224a362cc25187e1b0c49986cb15121b1202bc05702f52abe3c6883d100d243e101890e955b291c46a870117e929fe3ef896b855a3132249c5910925240636189330d96306c457887b0cee291c1a3896b08d612ec480493f8d5a24fa4afc8b712be13ba21dc43b131d0fe645284b7108e0fe2267c4cf08b924b6456892d0c6523de27b88a2909f0444427471f827204cc14288a2867722cc453886b0ac2148c0e4871e86730cec56b82e3117e2ac447b8ad8807f22b401f833881670bac05946039166232c261886b114d068e0d188a686830d6c1a044418552))) (q (q (ReplayFast.packedGroup 6 0x59e45188a70a4e12cc4c3412f91c22472076c209066a09c432e85ee815f25f44aa85b7162a28c2052c209066a09c42f7865d115d00be45188a50c8612dc310802e811722ac04585e5114d022e57e805d156222fc171820b115606ac2ce81a10fb6229459f8a51160e16842f782370552229c07988690076001445a8437195e09c4104833500f6332c1018be1041e0bac67684ef0cae22cc64d84e70e46228c521865d010201a44578c1b00e6316c3268667127e154417d8303014a0f543f6881d02b62f342e8899908e60c2436b8629032e232c096812902f6148c3298079032a182c045841703d20e64110885507b6059a052c4e7116622d445280f51996083c51c88630bee07142618783043e02940ae86d712e60cba052cc9b116a229407a8ac5007632bc3018153025e08a407683cb033a02bc0528bcd06fe060c51143099862006c01082b513ee260418487c514690cbe4ab860e81572544055860e839322940a584a1033e0b0436b41ab9156229c0798afd00ba001445a84370bde09c410483350416332c1018be10356229c2f288aa835733b432b88b30e4616fc24388a5158a068448a881d160e2f3459f8ab914a217444cc81ab0bb6229a0d5cb3f116620745e68819116a03d457e88a715622c544518a43126a28c44aa8bd517d21ae455687d7010222cc45388b5086e32bc1708175115e306c3d7850318b6292c49f89868303241451440dd839a08aa02ec8ab00ba1794453405d914e0bac1048335041622ac1018005116a10dc13886570e4622cc2b7864d0aa2083c4068037108a229440f84ef09ce17bc13c81ed09ce22cc2b186010c4618dc11b805d116a03d421b807b022a042c46f860f03c6185430e88a3095a06a4376405d8bc2228c02e84b30436199c32e88ae80bb187430a86210a4e088c04181c91456186a01bc65711661c8c2a9400591560bac105820f000a229410188b30efe1c844408209066a19342a8859d107a228c25b86430c4206aa002c20b11661dfc41e85ef04e2082419a807b046e083c002888108a2113c1678807006e204445582a907aa2a3c2d088a70cba10e40408069115e01cc435893f053a13ac15788cb0c52065c1d3852302f61b4c46e8606800b082413883350bde01a4175820f04e2080c10582090bde0cd4459883d15ee22ac57c88a700d61dfc51c803b00f608dc039806f009e22bc43580dd04e2080c45382eb041e082c10485ef066a22cc41e88ab15f2013c11b806f115e06042aa886b00761dfc03d8439114605ec369864d12c2181c28e8551000a1f3c33583d104421b5c3cd84b900b903764a585230f0615843ce81250326065406e81e30cfe1a0c34482a9130e17244b385510c3a185445184b31581037645385e51166278c1078af3112205ec27780dd084a10a421381cf06660644197818f14060084451819f039a25843e1822a90b7139c42d84ee9283229c49f89868f8709b4137808a80bb029402e45558cfe181c4a04181907a1dfc51c881b022e15543418afb0301155615489670c9a221421c87c30aaa05ea57dc5510c992be62ed88a695ef20343e54af5841e17240f1896111452bce21e84370ca103ae3ef80eb18992b9e4518a430a761572464c819149d0756180801b03aa2a8a0e9c1d311410ace40c8a3082b305740ac88c8855f1b5c15782b302bd1916457886b0c892b7e49989ea94f721d444d4903989a240a515c0730a45166e455859b0fb127ae64d866f18a61c9c4f54a1b93f21f324f5c909120723ac3ef87aa803b2f3445688e31096224c5f4801d134e2f54519890284d709ac527843f11f224d24cbcaef159a10fc2e28ab112691dde3bb88ae81e703cc4cb857d10e9265e0798b3f15fa277a3bbc66d10d6265c3bb49df8d222b7a466c86910ea1a4c44d8af283fb07f445040e981d22292432c8cd11590d2e577834a9097301442547d7980a219235ccc050d7116666018864867b0cf42cc469d8fae1a724cfc7d717dd17462e8869c92cb17445f74833966a20ca4aacb3514350ce619c8b0a92530ce4586400b8672002a171c2e3161521d61718b0c90d30b8c005456d925215b22b8c9290ae1219e4948b088ad7267c2b5457d933e15f2135c26b0ad520ae45888ad04062afc32740b7816e22a2015c02b11490d6e1ad88748a1b143445046b1945622da342c6b1116117664c388aa83470d6c0d143d18cfe0f422cbc78f0d090fb64f588ae87530ea445b430587da0c12116c81d04591396433882a89b71dfc4ef44838906228a23cc315010614ba23ac4db1141100e20188b6801322140044105820a1392083c10712a910ce3858478882f045457340f38b2e105c4b2884f179a10cc57a8a7b01e6250c2f185e10d4227cc42284750e46243223ac82908e910ce4cf8b3f0afa0b8c219886914a2176457e8b0a95eb290c135459795ea22c404a8097082e27cc4b288b7109e2f344a188b315ee22dc2cb8a1095ef22d43a788d895eb176c4544597899a0ea22c5c1ad0b8d105e451899f12ca22dc4278bcd0b2e29ec07986430c46162c1cd8099082e22c422988288b2f267c2be82e3161a2cfc2cb886914a22bf43ed49378d5224da576c59d01c124560d08ac506722bb44cf8914956f2b1419c81a10b2e2cfc4348a51156e2bb256fc69315bd2bce528886895bf2b7c4344af1908a) (ReplayFast.packedGroup 6 0x33b458a8bcd11c630f4628890911d61eac3ef8afd070e31345ea8c39099e30921cccb15163a0e644194387962a0e1c45444cf979a133a26acbd501ad133e2678abb0bae28c2267cbcd115a2fa455d8a47151228c2260c4b3140910fe385859682cb31146238743058e0afc0b2428b94660a2a199cb1d087d05de0bb8332894b035c2bf80ef070510fe51883d0885724fc5024429874a19ca213c83d12cd109607a83e900b9103e5f08a5c881324243ef88eb09810f4660e80af07a10fde3bf883d027a04e40f6867f10c215621e8cbd501ae2aec1c143b7907a1c3214bc883052d035e4cf80d6870f2bf43cb8386853b1b2c14e439995fa28c21c3c0af0b4e25f21c1c8af183a1b120e8c83d122105ce0bb817303a10dfe2b18a7286bf1b7c5fb8be111e10d6e320849a866705cc1d6432f952e22b2184c72307660f5424342e18ae226a45e688ad13f22a241aa42cf8c86231a039c0e31586229452188a1145a14ec2ae807285972284516853b06950ae659585ed114d06064fc89a70bf204b205fcc45188e0ae405f87570ea20602164c905135503ae0758ca0853b23b453a428b963a02ba052ccaf0b32029461e82ad0d7a314410fc933121229da10ec5a918a631341af836d0df5018e59f88a5103206845198ab9015d015e031805683d3189426741e797aa25920e8c6250a31073e45987810ca507362f288aa8357229c2f288aa832f26dc4504195979a22b458a8ab110320adc575835b03272f5c2bf418f9162082c175818e832322d4307891f0705063e4588453147d060e273888c82eb199433a41678d4221420a3c8a3096e162c463407394662b6456b88a31486196c039413b997a1f9465f41358792215a097cc310b9d04b64c0891881db275c06086b881cb012c2e28ab081c72b0c4cb40dd995e2a2c05240d791c6212c060c9b317d1029e45084f709a9022e21c829c80f319bc629872707ed01ce519886f10cd012e2b58a4f087e23e41b54047915616743ec4007800e17bc00288ab005e01cc4518237008e16940e188b2808f09c445a80f5086e02040ba88a7110208dc3d78503038622ca003c03304e2080c10585ef04120cd400288ab005e2204228844f059e01cc45188b501ea229c21b823705d622cc01d8047115e001c45385e51155001e2078007127e0aa404081750f5e140c4c34007915e083c4598773116a01ec2e4808103b2196406b8425085210ac21381cf059606440e68007116a020432c80d7116615bc03d8437070e229c4358237041e0aa42d08667009616841ea87ed103a056c57a822b04de15e2025c8630c1203fc2c388df10fe064c44b804b02f5001e5728967090e161c42183d51036207411580cf01a6001c164404b8c16063a023c2710bde082419a865c806722ac101820b005e220413885ef041a082419a8005059e316c03988a305d610246768081116a22cc2b7820f0e422bf40d08b0715722cfc56283390fb6294440c8ab101ea229c21b807b046e332c5f082e102ea22bc05388a7116a22cc457886b18362bf4562833903421f6c528881900762ac407a80f3086e32bc5f08a43126a02bc34e897708e6022c2ed8a0302f6051c09d8135025a232c03c80e309f203940e8804b008e006c01980dc814f029c459823706de2b942e4893f0551029e5218935015e25dc1078721116a290c60d80f3195e332c34f8473011622bc459803b116a03d406084eb014e02f449f822b05522a92060cc1b01e61a7c23988b30ade20645588c9b158a2cfc66586d70942168424387af103a13dc5e68a2f17aa2fa442580ed003227dc0528a4703de03044bd40ed983622bc64d89810186291c4e78c2513f230fc3618ade81831c7c4e740a5983622bc657887a8117306c45788b3041e08a4316821d179a0aa45fa8bd5127e29e2039c02f04162204455820f114a21142ce89671165017647a88a4805f017455888bf007622ac00288b5086e32bc2f7827104120cd403d820b1996080c5f0820f05d6229c57e80f305c6022c44388851106251c2788ced0cae316c32688b319361c8c2a880a501da306c0178c310102228c521826b0fb62c1c0608209041622ac045802f148630c40768c1b014a0bac19a864d0aa2221c64d8c5b19da229c0798afd00ba2ac466582030266042c09c84bb11e601cc03285db162903064bd88790d6611cc0608af115a61f0425b8765179a0f5440a885503c6079c115829b167e02ec52883ef120a12944cc858905f21c4c5f48a2f17aa15b44be40c1916621e457e826b160e22fc17187db193622d421b8caf1996229456280f5103224d459f82d314a202bc4bb88e305f230f45f486c317aa24cc5e683290a9a172c475863711be2424307828b18a102be57e80af114d01ce4518643096e1882032c8bf05c609ac3ed8b07163a27c45f088a5158a206449a8b3f146225f44d4869d12ee2f5c2398be915d21aec4258c25076d00be05285ab0416080c00288b5086e09c4455808b110e22cc49f80ed18360bac10483350c9a154464d8c5b19da13c402e8ab1117e2bf417188a701e632bc2f7807b046e332c5f0820f1146290c017826b01ea20643ed8b07167e2944040806902ea01cc097816709c6137c39687350e662c544bd88790eca030458e86b3158a2f342398935133228c447189550d7a2f544998be900c9)) (q (ReplayFast.packedGroup 6 0x257c39181af9166139c11a87b90b950696193802f14a505ce458801d0bb6179c45488b31422316c00e85e5115e2bf43488c9b1166250c4af8419083a03f4193832506d21c8c2f38ccb19da176c58a83730bc6178407a8c1d097222b45e688191146290c29d8aef05c61a4c41e84d1096e01ac51c8ac500ba2cfc40f819f033a113455881a1126224d43ed814f051628c42e884d517aa11cc0b9819d033e080c12e82df07ba0ff4384417397c22aec6128c3f150e1b0c484835711d61eac3ef85d313f20adc5168335005e050a00ec01d09ee228a00ec01d0bb622a200ec51d003a1444458401d803a179445b401d8a3a00740d2875f02e6136445a803f128622c421c878d0a3e228c25985e5130e183400884ef0002198c1dd88b30a42139c342898b07da04cc29981af0905147e312875f11461c74290451d803a22d450888b28a23114c02641a5834a179445b44cf932a2a8a0d2c1a509ee228a25fc5db115106960d2880f11510696457801d116a10e425f88b3034a22c422988a3096624bc4a185e50bc618344c3885b00221c44195866505ea20f456783bb14da065a1f1c2d3015d06964588439115e12fc459811111460f8c25c84b7094206940ac44bf916a007450888b286270c4c45844b188720564250443f92861042201c0ef18490c7e56688c884b31e743d0892c834b22d400e881d0efe252401f88a30966261c332856d1389065e09c819682d7044c3d7404d8bca22da00ec04d0bc60072026c5e5116d00763d3801d09ee228a00ec625007e0c7c45885e109a222d441e8b1511522cfc2298ccb13e606944578c1b18b62f344568cad089217940b585af0b260aa4676849d158a2ac40d08ab7103201ac45f8a7b14a21744239801d034a306c4588625007e11242d78593156e2f3459f8ab1117e068453d8a510ba211cc0898819158a1794676816b128617842298ccb08a2113c4578c5b115a32b445a84b90406100c4548439115a0e9421f81c7009a1614250825b04b21b5c0af807f0961100e61888a3095a22cc64d84bd10d6199c17a84bb0d7624cc3658a75198632d4475890918a230f420184d4803b2f844cc801d127e22ca00ecc311166326c25e886b0cce0bd45218935051600745ea8c3d17d22402258c18902f5100e1b5828b962a0a2a18fc80f162a22a40d28c1b115e316c4588bcd115a32b445a8943063e069445788b5080617844518105085622ca18fcc3108721e344518a430a762bbc43484b3096e12b45628acd119221d453d86930d36179467684ef1166326c27384bd167e29444c385d10002199c239881905ea09e425d8ab10d7624d44998a330d962c7405784d5187a314448488eb069a32d46658cc3002222240c7838b145a33040ca8a1c838322d4344883d0ca2070418f442f903228ca201c8b5034a22bc36f88b30efe1ed42d343bd95de09ac4648ab1159a207c2b18ac50d1a12c42ec43b5948609ac4d0830b95de29ec40c814e84bf29ec4668a51143d06962f1880f0349093e26a84ce834b069427b88a2834b12fc58a88a918b622c45e688ad195a22d401f8625097220f415681a513e6114c22784510892332c59f816b0b5e164c2d182a90bca12745628ab715620684268868319da28e440c806b022622fc43a889b14a2174445984bd0ee6206c64d88a3148624bc49a806317aa267c076824f114622d441e80090ef20ac432888710e6e097a127cc31049e1aec5f0893317d21b2c53a8cc3196a23ac4848c51187a1f5c55d8afd146106964548943087222d44588b15115a0b9462d8bcd097222e444a8be11146290c25b8aef158a2b3446483b5114612b449788b5112a20f401f86891286178426888b300121de4387865106161cc44388737080614b424189c50a6e158444c81a4876b21a443a889b0d261a6c2178b3f14a2179430685d1133233b42778afd083a2c1c58e881906e2082c1de83b505ba128417d830307b912fe2f288b6849f22b41018301049d0dc645988b5107a2c546658a39103e2ac449a80af14622f540768be915761f5c1b8442f8bc213421eec26502be10bc277425f90a6120a127c43904be03a40ac819d0942093c1ee8a5a893f12fc23a44678dba1b8c28e44038cc20f3e4c384b311450e660a785b713e10696459843d0f76216c300414f94660e6201fc9430bb617944548597007e22c445b832108a60e0201fc6110c2a22d401f84db116500fe45a85970bca22dc2ed88a90c2617844a185b30c4a22b40a784d90872100c27388b107520044391832b1166228c323863b0a3e12b425989870d06199c17a818f079e14443ac876308d2235c01f849f107a06942bb84668b4f178426088a2829f176c2cb85e5116e22a44a18439080622c41d488ad08a6082c08884b9062a22bc17285b305ba0bec1818265076a053a267c4cf0705102661888b5116612f457e8c9b183a02bc5188bd501ae2aec61e896b0ce210222cbc6150bb6169c45480f5062a18442f185e10b6612e42cb88b2884f134421345a7916a184430a85e30bc2134441e8807093a12cc451459789a22b9402e458b8d4626d22bcca470fad15b63e886088ad718242738a9a8ab30cd43644555903a070c404435f8db20d7a2a9ca4718a230944848c39120514765fb840e89d7164c55484ea8a33224c16444eb841e09c401b44e39936) (ReplayFast.packedGroup 6 0x22bc45082f3057203f205cc8a30bca228403488af052e0aec45682df125e0bcc01d883d06ce07045f088190afa12dc5628acd149e12cc6568b3f18b62f3467680b919da228403488af052e0aec45682df125e0bcc01d883d06ce07046658be1145e15f440c84b7158a2b345278875195a2cfc62d877f097a30740798bcd10ee10842b4828514862bf464d855d0fb62c1c1698a51015e17ec5ea84d508e62fa41c183d1148e115c5fb8ab10db2164c3e540b9962a29ec52880b9183a228407985d108e633b466588190afa2b34527883d167e1dfc25e820f1472207c64d8ab106d60da205cca4301721ab44c3436995fa28cc19940b9914222b445782f30076326c60e80f3179a17442398ccb17c22064517857d159a293c41e877f097a01ac3d18a39045e02e4380881f07de2ac42b9855d10ce2bf416983d0838322c43bf88ad00760bcc1b0820b065e071c0dc89f5005e21cc54280d903821e0c06d84c307e61fdc3d14367916222b436f86c704060cde0358abe85bf0bcc15c80fc8577176c4544297915e22d44508069115a0bcc14b843711220ae64588325064e00ba14bc5db1151099e1f0816d864204d20a7c6df0dc62042034c14f116a01a450840a9885e2c72034c29704ce053c25c88b1114205b445088b110d622d4298860d0e460cac19684cd066a01a427c83bb07661e0c16b80ad0152049214bc5db1151099e45884bf114222bc306832b065a1a2c536414f829e22c20d7c6230b2616b20a7c14f035e228c2f081fe835f176c454843704b212e4133832113c616d42f288a1115210dc457825913c618dc0d74267886e224212ec7e90e31096639187850cad07fe49f84c0829f17940a741d38fba1c6209ac111026905b610c8030829f10d442d86a3103a15f443488a1097233b446c846d0232257c39183270e9e332c51c86370b6a2b1456685db11522c5452188c914f621d434981af115e1dd412e8ab110320dac0a78b3f05160d7434e816d05d600ba0b6cc1b08e632bc45785cb0cda16d45628c9b0d4630c440e8a2f11422f2c5ea84d5133e30f43618c5b02da269465e846711ca21fc61280c300f20adc53741af81ea23643a7895f02321974173805d0caa067c25089d104c905b60e289210f5a1e2c4368864827f203c0974131897218dc2da805c825f04bc27b88a2825f007445488b10c4a250c2f085e3025e1aa409884d9052e04fc3918321116621ac40e89e310fa172c41c86dd1086096445181a50c921f840e9413f8bca2432098c12f0b1e178c2f086a90bca33b401f88a91286007421b8b15116205cc65788af183a179c32b895f1166326c6658723064a0c9c57e84e7103a278c40c8b3f108a1b8436e86e3158a2f844518a43008212cc5778987159a217c3328a4f04f2130c4968a7b160e233455882b905ca294458e86b3126a25f42398a3112ee26a44718bd715d2316c0178383032e222a097c5e519da178400e88a9162a22c40b98caf115a2f34098812f1836316c0b687230642332c4598c9b10d62cfc40c88a3148614ec25684b3096e2bbc4c3842b158a199c6188acd04f206945278ab1145a23341da82b714ce17445eb857f01de13542398c25187a30e43618671126604fa0b6c5e51152250c486413f921223ac1c683290fbe208c340412f8bc204c45e688ad0bca33b44548943003a10dc58a88b102e632bc2f3865705ca257c4598c9b19961c8c192832715fa139c13b8691188a2cfc40c88a3148614ec25684b3096e2bbc4c3842b158a0b8c3338c5b005e30c43d6869304f228b45f0844d15620ed40b686350ba226645ea857f15d203b43eb86bb187a24cc628890911d60e3419487df197a32fc09787e711ca24141aa4131979a22b42f185e10bca22a44a1801d086e22c40b98caf097222bc60e85e70cae0b944af88b319360c941938afd083a10642688b3f026200bc516857d027e067c0ce89311146290c29d84ad096e0b2c56288c90aba206453d8b07029e0a2c5ea84d5035e32f42dd836302ba12820d7cc1d179a2bf434888a9115a22bc172802f145a15f41718693089a1744239855d18b6332c6768b15035e0e0c2c98195148e2ac43e282cc827f00744a185e509721efc09f414b87d212c209fc95f083a22a421b865701ea126c0a5847b07ce0d8c1b783dd0dae099c15d81fe8263007445488b1115e179c21b85e5116600fc4a186570bc2178c2688b3f12be106420e8afd064e0c9464d88ad05ca30745e68b1502e632bc16f819f033a04fc09888a314862b1456b853b095a24bc5778acd119229ec58388cd14a21744239802f145a157408981af197a152444583670ef20cda16fc01d115210dc2f289430cae0c945228654835f316c57e8ccb19da0ccc5f08c5b15fa332c4578c1d19da1b8c2ac8037145a2ac40b6863517aa1292017c02f147d05ce0b9801d05be1a8c40788a912861e342f283cd035e257a16fc8b1003a05cc25c88ad179a250c2ed85e50bc21834236895f06e622a458a8ced0e460ddc4518a431166326c66584e70a7612cc25684b708562bbc1e78ac518b630c440c805d0cce067c0ce82f511b62cfc1de84bb1562233443a889b126a053c14585d117aa267c07686bb126606945168195056e15fc3eb8c3d18a2242447587ab0fbe173c6268c39184a306c45c841d083227ea12ec8d908da))))) (q (q (q (ReplayFast.packedGroup 6 0xecc5f48c3d0d7e24cc1da8a5714aa249438f80c90a8e25ec2dc8552876b326c4998be11862115c4e78abb184a19c43e68c39121227e44758bf50f5602fc493421d99362f846188bd507662fa461e887b0d7e291c499829c82ff0c9c073413d956222fc4348a2f009621d43498c9b1166206459f8be10bca33b46658c31195e228c1fe8a5106ba0f5c156813d115a2f2c2c786a30ba226644eb86bb15fa1084562836b00c62f545f48a470fae30f46288357043a22cc09e88ad0d46108456285e507ae2bf42c78ab11032228c1fe88bf10d2012c43a8693167e29441ae8bcb0ba22f844cc89d719da332c62d82ad18621aec6578a4302fd087660e828d184a0db461c88eb043a32d453786d114ea330c65e8cbf10461f9c1428a43139d05fe517804b06d628cc64d8933115a163c5e588a117c230c41f18bd517d2291c3eb8c3d0f9a0ed40bf413d87ae0ab455888191166179445183fd117e21a402588750d262cfc528835d193633b46658afd1486316c21785e507ae290c45188b310322f8467684170d4604f42108ac4827b2f8455888190bca0ef445183fd117e21a402588750d262cfc528835d19da0f5c52184170b1e1acc62d8afd160e332c1b583e312ee275c22c813d17d22f5c06385db162911661eb82ad186217946768be11032228c45a8a43082e163c55888b3145e0ff445f8869009621d43498b3f14a20d743598afd160e0dac1f1897713ae1aec62d8c9b1996273c5eb81ef17d21f5c0528c3d197a32fc41187cd0fce0e8448282e10bb62c52217c42f158a1674422804712ce140c3568986885f3074517804b160e32bc5f08c3106d60f8c34e83b308e630f435d8c511266242441888eb051a32d40f786d1139e29d4492871f117510862ce884512cd105e62d8ab1145e012c57e82ad11660ff445f886910ea1a4c59f8a5106ba32bc6658c31179a17444cc84170b3a211402389670a0217842684417958a0dac0318bd517d203b435d813d139e105209ecc9b116630c4492871f10f225ec09e4415993624cc5ea8be9186207bc3eb8c3d053a286a10ec3b3187a08721ebc8b311462cfc1eb8415158a1674422804712ce140c3568986882b2ac4025881906d628cc57e83e287af290c45988af18362ac440c8a2f0bca228445183fd117e21a402588750d262cfc528835d195e22d464d8be119da332c618869d076611cc61e86bf18b6292c49981ef053a291c5f48bd5179a1a8c40e83b515fa0f5c4e744118226043c32a880b0de20fea1dacc9b1166295c52a892501920ed214ecc9b1166005c08585bb053909a65628be1018e27e400f8be113f209a400c890486d328bc45081ef148e0da415b43fd917e012c43a8a9111350f9e1458a4312690f5e562859d08b10bce1f789ce84ff22bc01d82f304fd0de61bc85cc87a307442ce87210f1e205a1e7c84515890ef641088a885c32f84170858f0b050ed62a389f7053b16e414e43b397c225dc1b342ab80fe0aac23043ab86020fa40f084ce85b7026416d4383916614cc29a85390a6e1c3c5684039807222b21bbca8314d10dc61f286eb0aa228ea0afc15f0e9103fe4df80fe83df2f5c5f481ee86df27342c1417f939e29ba092c1250f0605fc27c84c686d3006400f83ee827b291c052412d915e12840e4874080432cac20b8b28803f008400f812c8217042c08a879e803304e409e879e802f005c00c812c85b322c416c809505410d9e47189cd09a90d7e01785e5116d0cc62f288b685ef326c61882ad07550b061608740826b2f3460e8afd026901c6457815f04ca1b5c03882c505050b7e676896b0fbe11c43d542bb88321c22080c9a712de04042ae4297997a32fc2e1888b0fca14f2134cac5145e0dac2ba8a31124a1c7c514402f928600ba12ac58104f102e645882eb0171093e51788a1148e2ab45fa8bf7146209a438081ff87de157205cc17102de09c415c88c515a90236302833080d32bf42ba402f8172228c12784b3005e158c40f868d130d00be0348bcd0afa228445680b91146290c25b8ac5159a23242ed8a7b116222a459f8a5100ea2f844cc85e519362434676824f04aa32b407985d1162a12cc40c877f097a316c558836b14660a2c58e8bd501da2fa40178239002210ac6658c3105f22fdc36c8afd06e100be64d88a9116232b441e877f097a0bac62d8005005e0cac0468ccb045a28e436c8bf705f230c42f081fe84ab22b42f281a59162069446c424f9142176c45488b500d222b445881a50c19070641b881504a906be40f81ae826b2c541c38bd5049d031e517836b114228c446140b9914201a44568819052e22bc60e80f3179a15f44588c5b05762cfc05c8c31055a228c21c885b107a12dc5628acd149e21d40e080c7199604d42758ab119360dac57e8a330fb60b4c52880af0ba213542398c3d0d7a31444998909069a17946764135914201a4457829701720aec21c88b110b6031c45688a3117212dc0e08819158a20f41798a4317c230c459f8c5b0efe03cc5e682dd0606179464d8ccb145e15f45668a4f10ea22bc1568c1d114233b42088afd083a10643ed8a510ba2266423986bb12660d344848c51187a0d7c47184d51472248c40f80cb1562299a063c8b1115a00ec179811107920d84105832f05ee071c4fa82dd018e236c09a84150606056c1eb847c8383) (q (ReplayFast.packedGroup 6 0xef445a88a1116e250c0d2413d915a176c58a8a7b14a2290c09e894307ce0f3c4c6413d915a163c5f088bf10d2012c43a869317961134359899913ae32bc45a8ced186227845ea8cbd197e208c5f487e707420e8c5238905050a234c3eb83530d7630f4499867112120e343ef85cf14de26a457e8a30817322bc60e82ad15fa290c3ed8b0713be294405288ad1796163c2e8899908e6238c35d8c3d1266314448488eb05be0ca45238cbd197e208c5f487e717aa0a141a983e2814b22dc05c81a481371f7c0528c4c806b026c45782ad1862307409e88a315da2adc459803514222f3459f8ab1117e203c0d08a7b14a2174423986bb17c226645628b15193620642f28ced1996316c4998a43126a0a2c0c68bd5121223ac3d587df051a2aec57e8a30813722cc01a8a11179a04f455888bf10322cfc2f28be119da332c4518aed101e14ec56281a1156e29ec62d8a510ba226640f988b3006a28445e68be1167e2ac445f813d11462bb40d0880f14f629444cc8ab70ba2316c56284bd193620642f28ced199630c410e88b3006a28445e68be1167e2ac445f813d11462bb40d0880f14f629444cc8ab70ba22c54562881918620f9c5218bd5126a2fa40768afd013628c435f8abb0fae30f204dc035027a22cc4518c5b193624cc5f08a11179a179459f8aed158a203c0d083e717aa2fa455888b1148624d445f8a7b14a2266458a84d90c4a20646768ccb18622bf45188abb0fae30f433887cd121223ac3d587df014a313461c8c251836026c35686af130d026e4598a11115a00ec1758bcd0efe20f41de8be10bca01ac4b385a50226026c08b8003021627e44d489a7120a06fc0ec822b13b22a8a04dc03b02b622cc43588b70872026c459886b002e05744fc88cb13520e9c479409b831626a44fc8bf517ee246c49180190aca148c4a1898712e2069433381cf08a2113c46087d301361064202421d995a290c49a828b17aa03b410e8c1b055a063435d821e83e70dac1458bd501da2fa45168b15158a20646188a43142e0adc55d87d7187a1afc3e689f90032042c4798afd0ae9063640c8afd017f2c545f08c31051628c45ea8abb17d21f5c61e8670814b2f344568be1188a311c15a80bf0ea22fd41644035806a22bc1568c31183a2cfc09e88a315da2b140d0880f07ce2adc55888bf14f6294434e84730d76290c49a8b15193622cc62d88af055a30c460e83b3187a31441ab8caf116a179440c8be119da332c4188909051a23ac0f78cb50da229d46618cbd197e1f9c1d0890513522bf45184035956200d4516804b027a206459f85e517c233b466588a315da203c29d83fd158a2adc58a8a5107ce290c34e8977056e2f5c0768c5b18622f5c5f481ef0fae30f435f8c9b0ce20d5c27b84d9195e18944598415053a2f34052875f13961c144454035916604f426c8625156222fc59f8be10bca228c576880f158a068455b8a7b14a20bcc59f8ab1117e04f42f283bd11462bb40d0880f14f6294458a8ab7158a22cc40c8be119da332c521893518b60a2c34e897703e60ab457e8a31076a2f343518341006a044c20b403597c22cfc55888bf027a17941de88b111462bb40d0880f14f6294440c8ac5116a290c49a828b12ee2adc34e8ccb19da316c58a81f3055a2bf451883b5179a163c4eb875f09b218944e588b30cda0d0440e86a3007621ac64d8c31031a1d7c26c8625139622cc336881d007621ac65e8cbf0a9216ec1cf815d07a20f4c11480350f0e261a0c6c0a503de26a40c6818b02ba0f441e583d3045200d43c3898685e722b45e5858f0d4620743af866d139617444cc89d70c661bcc4798c5b17c22f2c1f38bd517d22ac445f8a7b14a22664456858f162a33b466582f3183630c415686bb115a163c40c8ab119da332c52387d7187a1f345378a43135224d457e8a3085e722fc53d8a511332206447182f317d22f544ae828a87cf206455883e6882f178c2aa403582ba03d4431803502a6028c38482fb0acd0f4645986030bc6070a1daccaf18622f5407686bb082a326c4598c3113522aec5948b2b0042269c2fc860b112621e405241f397c2179445188b309b232bc45a8625103233b46658c1b076611cc52582f303de2fa45ea8bcd0ebe0d041f689cb076a22cc43588f303e6172c3c38a62876b26a457e8a3085e730c461e86bf195e22d464d893314960a74523413d94860ed445782ad1862307445088b3027a284445680f3179a2cfc5588819145e179445183fd14a2174423986bb19360f44562836b00c60ecc61e8c5106ae33b46658c5b15622b141b588af055a307464d8b3f17c230c457e806317aa0ecc5f48c3d18a2242447587ab0fbe0a3452381ef0032007c17943b594860ed21ebc83d0226259c35686af130d0ed6459813d1142228c1e88ac5076a306c1568c31142222b40798bcd167e2ac440c83fd14a217445f0899906d617941de806317aa03b435d8be915fa316c6768ccb07ae249438f897b148e1f5c61e87cd04d2176c58a43d797c22fa457e8ac5116628445e688ad145e206455883bd0bca33b46658c3108ae2aec3eb8c3d0f9a09a42ed8b1487a30f4402385e10a0213421daca431142332c2f28ced167e2ac440c8a2f116604f450888ad179a228c1fe8a5118b62bf4025836b146603cc2e8847319362f8461883e317aa) (ReplayFast.packedGroup 6 0x17842f185db09a222cc40f856f08422b943918787070a24742248315148a1044015406580ca00d42c9883d11661f2c35686af130d01964a18b3f116a02e4516857d11420ef403288af0bca22dc01a88b31146203c52182cb119229ec52888cd0a760cfc62d809b103e158c64d8caf055a307421c8be119da332c61884f104b209e430085e10bc6261c268866514722f3442285d113322b14239855d0d7604d44998cbd1046293427140b98bca019445780a5077901962f288b700ca115401a85930c460ef4459881f12ea15bc391877f0f0e22d42ed88a31286247440b85e30892134418a8ae5148a104405b4065806a0194459886b11460cfc2f189870386285204dcaa10e4615ba032c0350b2622cc2b1881f00ca20f43e5868d0d5e261a032c8a10bca22dc1de88b51286069201acb3f17c217946658c311562206445f88b31936316c0328a11179a228c064880f0a762c5409d8a2d0096233453d8a510ba226644d0828b17aa2fa4076813d116601945088bcd0192203c59f8ab1027628b40258819006a179445b8455115a26841458bd5117e233453d8a510ba20ef409f84bd18b633b466580b9116601945088b3f1562228c064880f027628b429d85e5116e00d422a86a7077a04fc62d88b1103233b46658a4313422bf404d8c1b128603d445b843907020464277837306ea09dc20e829b11aa0a7c04083150c860c0c17d865507ba054a04dcc9b186222fc02588cd179a29ec52885d117c226641458bd501da0ecc61e86bf12662fa458a8571017e2ab44848c2511d630e44f5809b0f5502e665680b91836290c09c413d915e0ab45218afd0d7615c405f8933155a242416f413b901e2c54459806514222f3445684bd0bca22dc01a8c5b08aa326c55888bf167e0ef45f08ced199630c40798a4304d629ec52885d102b622cc0328a11115a03cc5e68b3f156222fc45180c9101e179445b803508aa0ef4521826b14f629442e88b150d4e04fc3bf8c5b110a206421c8ccb027604f460d8afd160e2c7409c8bd512860a2c4be84ef126a144c13b8ac50706190c23184830aa2020c045413d8bca0ef401a88b708aa0194459813b195a28445e68be1167e2ac445f880f115a290c1358a7b14a2266407985d1162a12f462d8c9b19da332c23980b9027a25f458e8afd160d056e4578c1d055a02942398afd195a0bdc583825f07662c7400b801f016a25f209cc8b312b62bf46568be1167e22fc407826b14f629444cc8b15116e1a9c25e883d193610e46768c3117d203b417c82f700321f5c2538a31126a2b1421f85e304ee13441bb807f12f604e4099808311461374321852e827b00844d38a34827722cc50888ad116e250c0d240c9914622cc0328a11179a22b42f288b7006a316c22a8ab1117e206459f8be119da332c4508a2f01e6012c52188750276056c09d8cad0bca22dc01a84551166019450888ad077a22845218ab1145e012c07988a3179a12f462d88bf10322cfc5f08ced1996176c58a8a7b14a217444cc80c918362bf45838b1d031a04f45ea418d995a326c5f08c3117d203b417c82f70032007c3eb83ef0ae2129a0adc8af183a2bf43ed8b0714a217444cc847305ee238c1d98019003e0f8c1f78352827b0a2c4be875306a5032645f804b14f6294464d8be1186202e4145835314ae2954492871f0a8e03244bd85b904bd02e65f08bd517d230c42e88999076611cc61e80b88277179445b803508aa22cc0328a11115a0ef44508943034902e664d8c310d7e24cc14e82f880cb2ac40328a2d009602e465788b50bca22dc01a8c5b128e11544418885193622cc45f8819167e0ef45f08ced199630c435388a314862684407853b06160a2c58a88cd0d3a06345f08a2d00960a2c4bb88bf119a1a7458a853b0c4a32bc64d88b3116e10e46768ccb1862136409d8bcd0b1e1d7c22e89d713d20a5c5108bd7056e056c562413b97c2012c1458977117e233434e8caf116a326c4598ced18622f545f480ed027a2f84025828b17aa2fa458a8caf116a326c4598ced18620ab435d8afd126615c405f8abb12121f5c1c688eb187a1f7c194829d0b9e32f465f813b13f104f660d84d5187a1afc499829d148e0be46128671197a32fc411813c831b22bc60e82ad076611cc35d8afd187a24cc2b88c51121223ac16f832903de32f409d8cbe81f313dc45988ad103a1a8c31284d910d61d7c07c871d106a0fd42b08522827b30e448483a314920e3209dc3a10fce2af2032ccaf116a179445b803518b6251c22a8c9b11662ac445f8b3f077a10e45f08ced199630c44078b1500ca02e42f283bd006a22dc22a88b5101e2c5409f8caf1162316c4a38883110a326c4598ab1117e21a459f843917c233b46658c31027a22b45e5858f0d4620743af866d125a16f437b86f311e61a5422686b3148609ac53d8a5102761c4c4a186db131904ee21185890276097c4f08c1b12860f9c1738381158a1d3c5694065915e307415680a515fa290c4568bcb04d6163c12f88cd197a32fc1d087e7120a01940adc8451286263209ec8b5116e11544a181a4817332bc45a803518b6179445b8455193622cc55888bf10322cfc1de8be119da332c61888a1145e012c43a88a3017217941de8035116e11544518ab1117e28bc0258c5b128e326c4598819167e10e4665813d0bca))) (q (q (ReplayFast.packedGroup 6 0x21d440c8ac5006a179445b8a43126a28cc2ca8a510ba211cc35d89331162085445984bd026a33b4665809d195a1b2c53a8cc3196a23ac4848c51187a018c26a409d860207841d582010dfa05fc21d4093942222ca024cb3f0bca22dc00988af055a307409a8ab1117e206401a8ccb1862228451686250096012445a8caf0bd218141f481e101ea22cc64d83250322228c52189a109ee14ec407828b06162c54466869d08e61aec04e8013115e0ab46188c1d114204d401a85e5116e012445a88a3101e290c5588a2d009614ec4d0830b167e22fc466881905161a7423986bb162a07841f480f5032217a41928723193622cc3028caf08720aac6768ccb0036207443c88df0c121994049859f130d0276456809d15da115445c409d916e078415283e9167e10e41558ced012632fc2a489f7073e010c4ca84250226043c18a87090dfa112420e895e8127290c0f082ad087220646188ac5056e2f5c06b8c3d18a20d5c3658a75198632d4475890918b20c044c78045021e052a024c8a10bca22dc00988af006a228c024859d15da20fc22a85e10bc622e444a88ad06b222ca024cb3f156222fc516804b1142228c4078a7b14a2233458a853b0bca004c45782ad183a206401a8ced199630c4562836b05161a7423986bb009228444594049915a2f3413084d517aa30f46288c5b12120dec64d8c31121223ac3d587df051a291c2bf8a43056d006e45084f70266065a009c5e5116e04d421c8035114622c4180801b0bca22dc01a88b1060204d40098439101e250c02c401b916a17a430283e903c203d43d6805b064a172403f898f03221f5432a88a1008a031406f82570dae033c06984a102ae2bb4384815301f100564a486488027179445b8035116204ec4568203002a212422a88b3097a004c517801b0276005445685e5116e22c401a897f0132228c101884908aa011c09a88b30efe176c0098a2f10d612f464d82eb007609845e68b3f156233b4665810d027a295c52a871f013a01242a383d50e1e26b406685448037006c08985e10bc6109a00dc035026a179445b88b1115a080c4bf83350002326c62d8b3f156222fc521826b10ea206404c88a3109211540238ac5126a28cc2ca8a510bb60a2c5e680f30ba22f544cf80ed018224cc58a8ced1996006c56e83150f5e16944c3401b916222b44bf833519360bac01d8203179a024c0da801b018503362b082848027179445b8035026a04ec4568015116621ac3bf88b112fe0264451820310921154023809505d600ec10a830102a60c1421c880f0146004c01a88b1115a080c11c810d019a20f403585e309a1004e19a8a1903b60a7c1578013022605ac4a18315024a0f542434013916621ac3bf88ad019a242c07f83d50f06071c33585450466004c3e8838f003a137423c8adc802b22c401a813b115a080c5e68b3f0bca22dc1808c5b114604d421c8ab1117e20646768ccb1862228451688b309ee203c025877f10d6326c53d88cd14a2174409c8aed1286221422a890d11720b744d08c1b0ec20a2c26a84730bbe30f40608383126613fc6288909069a00540f087ad064e10ec3aa822713aa264a09ccb3f156228b402588bf1146228440788cd02762f3453d8a510ba22c5464d88b30efe14ec27b88b1006a22b410182610bca22dc1808c5b103233b46658c31158a0dac1458bd5133e03b406089330272221422a88b905ba306c3b084d50bbe30f41c184ff0a26314448488eb0f561f7c5218afd059a0cf452385ce827322cc09c81130bc2178c21341398276326c62d8b3f156222fc516804b114622844078a7b14a22064562836b05162f3446685d117aa267c07680c112662c5445984bd0a76179445b8035115a098409a8ced199630c409e8093047e269c5218195017e30f43e68afd0ae9024e56288b10602080c0a98261060a316c21c88190272290c15b857f148e032448488eb0d9a29d46618cb5195a0fa40f084a10b92283402280930025032661880c882a722c4174844f05b904f662d88bf009629ec5288819158a0dac14588cd0ba22f544cf80ed018224cc58a88b1060210e4618816f14860adc2bf8a47017e30f4338890911d61b3453a8cc3196a32b41f481e1064e05fc1c48995108104ee50888b28273057409c407f860208544c7405980fe01640bd4139855e145209ac80f115104663c384aa819319c405f8c3c818330c435f86bb187a0ab460d84d4817f166406087d6813713fc3a6837880cb164c45a856f15ca1c8c1c2802a806b179445b8065115a1a8c01a8593104a026c4b48455107a28e4391860c8137019445680350bca22dc04d84550d46164c45187150bc61554459409b80ca22b401a85e5116e0ef421c809b027e041c45985631286261c27782590685026e03288ad0d46163c5e580350b262cfc2f288b7077a10e45f08ccb114228bc4518c5b017e00d4032809b116502fe57e8a43017e2b144228943006d02fe45a88af19360ab46188c1d0afa21a41718693089a1acc23986bb126622cc6578ced159a282c3ed8b0714a226644718c3d18a2242416f88eb148e0ca45f48cbd197e0c645ea83a10fce07fc1f1409b915a158c435887d0c19019601a85e5116e019422a809b0bc2178c1db88b281731dfc2b7409b877a22d407a85e5116e019422a80350b26188c21c88a31286) (ReplayFast.packedGroup 6 0x18240e38322814f044447488e703c603543b2815e80fb004c45b84531161012645b801300fa01244578015014e22c40088541012e025426689431219029e40788a880fb22dc00984531161012645888b7002601f402480151052025c04a84cd0c19021e3d38b1480fb004c45b84531161012645988b51146004c45b8015115a012429f80690d46213403e88b1116e1d2c1dd83a880fb0b542a883e5115a1bd4459886b107a106c341877f103a27fc2e5855b123a19ec44186270eba17ca034c17306bd016643680810115012600988b708a622c200bc453116100562f28013116222dc22980150642183200ac8b5116622c40098b3f101e021c1058a2d1146290c1658a0b116e22a421c88a1003a14ec27b845319da316c312877f002a158c40f80a7115e261417282dd0aa21c4c00b883d1166207c3bf801b0d462b3c37486b7140d005e5e68017103222d445984bd195a326c45782ad186230742be88cd14f629442e884730d7624cc3658be113322c5457e8b07163a20f400986430c8e2b142ae8387056610245ea880311061a5c37483f70175005e459877f12860274020885b111d005645a88b3097a326c4588013167e203c043820b145a15f44518a430596282c53d8a51116e22a421c88cd162a228400e8cad0a7613dc2298ced18b630c4558881907922684145869d00b22cfc516857d1146290c1658a0b101e29ec52888cd11422ac44d0881905161a7445988b50efe12f464d88b10026021c105801d195a14ec27b88b708a633b462d862509b200545e68bd5133e03b406089330d96005c4508625114613dc45a801509b2004c59f880f010e0f2408888b30efe22c410588a9116e114c18082dd00fa0bb42ef89e90e1e1da43f987f907362bb44a1831514fa012200bcbe1018a2f5440c8b15115230c43218ac5056e07bc064890911d632d46618889071633046588ca10fbe173c4fc80170216062c03440c593a6027404989e91372010202cc8af183a261415682e508e60ecc5f086bb05ba2bf461e883d126615442b88c510d9624244758cb5198622241c58cc1196232843ef828d03de26a415b8b29165600844d38ac50c162bb43218acf100610fc33c8058817703444d440a79166158c45088a309ee189443584950a8a117c053809d0eb2191c31d81fc813b228c4588a0f0359024e459886b135a1c3c0fd4015916621ac3bf881d0029021e51688a314860b2c5058cad116a228429d84f7116233b462d88ad0036021c3188afd116612f464d88af055a30c42be88cd14f629445e585d1183a11cc35d89330d9622b441684990ac62c54454877f035e0c5c2e08819158a157414582b317aa135461e8c51121223ac65a8cc311120e2c6608cb119421f7c14688d1135200844d389050f3e07542074087916a22c445188a9116612f44508013193628b452182cb141615f44668a7b14a22f2c2e88b15195a22dc2298c5b156220644d0828b17aa267c07680c112661b2c04388b10432085c1dd8698810f2f2c5ea88b3097a326c456801b114214ec27b8ced0c4a28b4618877f103a252404388b310d61922043c8af183a0ab426a8afd187a15c4628890911d632d46618889071633046588ca10fbe0a3446889a9056e00844798ac509ba1df42f0883f03d2059c4d1405b8cd6149202cc37106ee09cc13a8039054d012645688a915ba10e407480590a2a22bc110838f09b202ec1184035840e133406d80d88027004c01a85e5116e016c4588301010e179445b80350026012402d88b10602164c311883f1146024c32184550892178440b80990f1e25fc4ac409385aa1dac4594087916a176c1f481e1115217244a7808d0e4622cc22a856e80b7012400980350bca22dc450805b114201240098593006a179445b883f11620c0440788a9114610e4576894309ee110c2788885110600dc3c688db1166083c3f781e50ac60b742ec860100fa051424f405b916a203c0f08435115217a445987230ac6207c458830111460a6457689430c8613dc2218083110a220c278812f088a14bc0f686010eda14dc3ee84dc8093004c2c980350bca22dc02488b503c2016c2ed88a90bd222cc391881f11620c042e4808d08aa121a02dc5e5116e012445a8435006a07841f48605101e22a42f480f50e460c940c8805b002622cc40f85631142179445b8435006a07844ff88af11460aac27b801b11be182433488b10602021c2e48654810f10e40ac81e101ea0eac0a587c702aa08fc25c8083062a1c9202dc8ad11620c0402d87ad040610ec21680c502a628340228397010e053412b80cf0e11012600980350bca22dc0248093142222ca049c8ad00ea115405c88b280ff178c35440498026188c01a85e5116e22844588301114613dc024845500fe2844459407f915a080c45c82dd115e0bb424a88b3103e1dfc435845e8093004c05c88b28027004c4578135006a179445b8049114601fc2ce88b1060208544598093041e080c10888ad030e22d4302809c812722c417382db05ba1154023407f806a04d402485e5116e10e404988b50bd218140f0832500fe22c204ec1e10875024e01a80490bca22dc00988af012622b4458807512fe080c22a8095013a044c32a81db03721c0c1848906813b326c62d8013115e0ab46188c1d0092024c45680f3179a2cfc55888bf0342)) (q (ReplayFast.packedGroup 6 0x17c2d0848680bf22bc17386c914e2113c17e8253094200c60388265058100964588331115e0b9c4408799012a0232011c0350662008c22a802508421abc3568986804b00d4198802308aa15bc5588a4304d600944568bcd167e206456289350bb62c5414585e5005b2f5455888bf148609ac43a8819126a28cc2ca8a51183a0ecc07985d108e6326c5f08c5b115e22d401a8ccb19da0ab457e86bd14622aec6128c3f150e03744188cbd197e208c2e983a10fce21fc28c40258bca206440780350662008c59f84550ade1a8c40e84f303422ac456288af116a290c49a828b117e21d444d8a51162a30742c78be1156e1acc2398c5b199633b404788b1002600d41988023167e11542b78ab1117e1a8c40e84f3034221d4407889b14a22c5460e858f17c22adc3598473158a202408989e310861dcc45a8863004a03d421b8451089e316c45782e71032332c4518a43126a0a2c1d98c9b00a6032c57e8a31005a025c3a78587070a017c4d48bd715d2309406e8cbf10461f9c4e283fb01d100b601a80130662008c22a856f15621a8c40e84f3158a22c42278451004a278c4048113101e290c49a8b151032332c62d8be1167e163c60e8ab70d6611cc45f81a110ea226c528828b11460ecc64d805309ee019445184f7002600d4198845501961dbc351881d1012044c4f188430ee622d443180f5086e22c41068031005a12e4389807d080e14ac29a85330a72214c1ff886103a5019622788b501ea1154351881d10c6228c3b788af05ce029c192840708021bc4027806f00f6186c18a80650259029e35188b5103a218c07a8437115e20bc2c38385014e228c3b788af05ce22d41048229044a013c13f831509ce01043bc825c814f0a44287408f979601245ea862f184a30fc54386c31062174c5378c9b01ba32f465f83a10fce24144d48afd146101f6351881d0b0e033437c86b7138501960418ac680bf1214124890480a7307440c8afd00a6031c5948b2b0bf22f5c574860b184a21e406e4053945e307445788b5018e2f5c5748c25187e2a1c06e86c3106232f465f88230ba60e8405382e0804b2a444544023804a0cc445788b5086e22c41738023115a0ae444840258bb622a2011c023156222fc4348be1116200d41988c1d116a20642c789e30c6e211456281a110ea1a4c0298437167e290c49a8a330b2a29441ae86b308e6203c14580250e9e2242012cb15002600d419888b1167e22d407a84370d4622bc40c8ccb0286023c012858b02ea17ac154402597c230741d988b518b622bc6578ced004a326c57e8bcb17aa0ccc3178cbd197e30941d087e7120a0192029c5db11510096173820d05721ac2011c8b1066222bc17388b5004622b4012843705722242012c5db1151008e01a856f0b26207c2b1862311620cc43518af10a9a18dc07880f900fa22d407a8437115e0b9c2738a8503061d3c192817102861bf432a8023004a05440b0812102460dfc02f805303921b5c05e828680fb130c332807c81e3176c454407d8c3a124c4c34015915a2f2c00a4035916200d42298330806b21341988013114600d4458832b065a0c8445a807d0d12043441e80f0821b0cd441488ac81b3228c3b787d101b219ea085c8a30ab6158448e8a090c2e06a201ac03515020cc201ac10b006a228c0098689107a03c40178330821722d42f388b081ff085401c40f18ede106a074c315009d00d645188b1002622b401a820501e222d4082893f130d00d645888ad04160bac45180e9002622bc088836100760f240788205038e06e419783bf116a01f4198877f0c6e1a243b78ab305ea050c3738a3f012a025c1f9816f006903e609f835e81e3099c19840c5915a1a941ff83d9018903a62ed88a881871cfc26b892107d900be0b9802e814f029c1cb80c2816312e402e40898e2a2a7a032cc3f0d8622bc54389090cbe33b464d88eb0f562bf43ef8a31133a174a01cc8b50de207741034029915a00ec4b388a9066220f43d78029062a10941288245049624ac316822e80532f84456803b103230744578ced1486228c2be8ac5159a282c43a889b1152004c1988b1519962f344278b3f0f5e294418a85d108e600a4558836b05162f541d98be906d2309461f8a870d8620c42e98afd04d100a645480f512ce04c441e84370c6e27044a180650e46296424d889d023604742c38385019a02241108029007209ec05840df8ad6180206dc5d3187e2a1c3ef836d0d860c4206cc8a303ee155c26f8528816f0b9418e87f1121d013e454843701ea1bf450180b700561bc402780aa81af22a40b7849b01e1035645682e51075034e5628575056e2ca4595802113f2182c3cf4061915209b442a826f09360aec030404387d2010c4ca8425062a05aa068c0450849033e2f1893f05522a543578966819b1f2437681e3105d032e3b384e48193168c1d281f4818b12342f840c18b2217f2053c0c3073a032a03ec01d06bd01a652f891c8017002c3498afd067101265e588ad17c2163c47840138bca004a00acbd50c5d004e45b8013009200541f0816d1161005645888b7115a0124009807d0a7e228c459881d01ea0c8421a83e1002a00444868413150a12d43a587e30d460f1c1e0884d0542154418182fb014e1dfc034883d018222cc3bf8069107a172c3de841a8183106c45787bd14da) (ReplayFast.packedGroup 6 0x1ac16e8153045e1144122824304b600ac2504053806a28440054033916200944578881117100c641e8336805700c4457402598b6008c45788a30016004c2408035142220f44568a65066200bc22a8a43183a03cc5e68b3f10321dfc51c881f15620ff452885d108e617946768c9b158a0dac5f08ccb15fa018c5ea83b317d2176c58a8269049e309c06d40238bb622a2005c00b0bc600cc01288a309ee004c198802b0016178c45a80f5086e24fc3b782a9005a250c2598023050100ce009893f0d5e00b64ad821a8057203c45440258026002c43588b5006a0cc4458802b042a0fa401688ad103a00cc07a80250dfa228c2f1805f00aa115402b81b700a60a2202ac00b005600b445680331146178c02f8065110e015c02a40538b4616941d288b5086e169415489450ff60324029868700f61bc2032c00b005a22b42f1805f00aa0cc445a8033116200ac10a80250dfa1d3c347405f8d561aa40e1855b13fd0156009802d115a002c4588331005600cc36480c3042a009437e866d103a22d41f4886b00be0bc43c980550e46161c1e287470165017e3cc802a80ab071442c40338bb622a2016c02b005a00cc451805500af004c00585e31162085419880250dfa22d407a843710d6025404c874f066a075c32a8047008624ac11c889f01ce078c3c1822100ae1ebc2d282a903860e9433381090fea130a02bc31506b501564bf802a80a70aa433385a5038607d44bc8a92809f01540bd40338bb622a2016c8b10056080c44088488057004c00588b5006a0cc449f802b005a228c2f182a90bb6013c0058013127e00cc3578986809f22b440e86a310120fac2aa8723129e089c28187af062a013a019c013006a0cc4005893f005600b42f188b10bb60aa44b388b50066025c04c874f0f5e20bc18a804e8067004c005893f0056228c2f182a900660c543d78503130d00ce4588013006a0cc4019800b127e00ac01685e30842176c154896705d622d407a843701ae001c327829305220d24203882e809f0a540ef86fd069100ce00980350662002c49f802b005a178c45884210bb60aa44b388b501ea10dc01980990e9e1ebc18a80d707f60cd2019c5e5066222c42ed804e805b176c454402b916222041af85db114600ac45680131152002c45a886b005a21f407e402d915a19b440e876f127e156c2b08a05018a137c55a402b8026228c00583311162176c440835f127e22d4015802d01321d3c01986af130d00ce32180130ede149c04188b511520cc44e381e3129e05244a18a02805b228c01588b105d6176c44088fd00261dbc00588a91162220445a8331138e078c01680530292253c391832700660f0a029c0130662280c04184ed128100b6175827108b500ae52180f30026228c3b78035066222c42ed88a9167e22d458a8c5b110e33b4440835f110a220c5f08a2f0afa002c2d5886b195e20646658ac5159a293c43a889b14a200ac00988a30ede002c2f185db115222c4440835f127e21ac45a8331103a19b4351802d0e9e033436086f30882042c3c484c2805b0cc445885db11520bac45a8881110e00b2015cbcd0ba2013c04b80990e9e00ac45a88a9110e2204052402b983611cc57e8b07163a00ac5ea83b317d21af41278c25034a1bfc61f8079193609c41fd806d146e09a40e381cb15621cd412a86af0dc9013e17588a9116a00b616b8271034900ae4be8101015d00a623986bc8047142c295400b80461c8c00585e90bb622a2005c02b006a008c3c28ced0f121e1c62d8c1d115e20646658be10bb622a458a8b3f15fa228c48e8047158a002c19c8029115a2f2c2c78089089a1acc55881a108e6226c5838a510092290c49a83e317aa18bc6128c3f150e1b0c41885d314de031c1a089868053008c01a8785116a176c4548afd0026228c01587890f0e24740238ac506721dbc59f8b1518b620645218aef159a293c44d8a510052008c3c38057183a20644588023006a1e1445788b515fa0cc43c48787123a011c5628aef159a293c5838b3f01122ac449a83e3076603cc5f0858f0d6611cc64d8ced18b6332c052844f08a2014a014c02d009e00a2016cbcd00461e1457e881914862bbc5668a4f160e2cfc558893507c600b2014c035116222bc1738593153e1abc01440578682261a027c593153e1ebc3578597018100ae0118723116222d4440880f01fa22a2012c8b5064a0772011c023004a22d41f488b1042a00d419888af05ce176c45484370056004c01a83311162176c4518023004a22bc173803b009e167457887d9090e02641ea882a809f22bc45a8201040600ec45483e900ca085445488af116a080437e820301ea10dc451876f07d20b9c40e86a30f66053c2438113128a013c18a819f00be025404c874f066a075c293892b0b0e039c0bc824d047a094430f822102a6128402b830f00e1019603280950e9e0cd432a892b113e08f4128807d11dd00ae456881d0d461ecc27984870226251403780950e9e03fc0eb892b02de039c0158221049a08f41238251033e015c16a84a1089e0af4038406f916a03d41f488af05ce1b242278451011a22d407a843707d2085445782e70422092c12386fd094224ac378806f00f602ac36b408d8c9e0bf4129824d0dde12840c8819d069e01c203ec11f0941019601d88af05ce1b24415845107aa)))) (q (q (ReplayFast.packedGroup 6 0x2c1a03cc8a71156037403c4063914222b445388ab00162294031862509fa1694083803f0891018e45688a7115622cc45080630036228a031c8ad103a1a8c1ec892d0cca261a005c8ab115a22cc005807f00c611b445a400b914a22b406e88a1114e018c4558025010a021c49d800a810f007453588a2810b018c23688b480f322b4459893f051e261a031c8a11156009445686a319960374453858f17c22f2c2be88b319361ddc0608a11103a0ab44528ac5116a32bc40c807d11b210d443a872315fa015c06586d501b62c1c34d8ab10d660dac62d82d3073226644eb8b3f00c62f5400a80bf019e24cc03c88b3115a1d7c3c980e680f3307461280d700f2242465e8cbf010a0e843f3866f120a29bc4d480871461037645588a71142004c452859d01c2228a065cafd0fb501fe2ce84da804b229c4c188b100fe22d44568025116619b4453886b11562284312875f09b22074286877f0726006c451407f914222b445380cb115622cc06e8025114613dc2f1807e81bb037422983cc81cf22cc31284d904b20cec4ad82ee819722a43d388a680ff22b4336886b11421d7c26c881d00fe032c26181c50ab60ebc35487290bea12441d240e5963a0fc2012c025116101fe45688a1092e061423a4025914e00942f288aa804b039c072802508a6229c45683cd116a22cc3bf881d1156178403f881281cf039c55388a681cf039c45140e99166228418984390efa216c1c940e79142229c4568025116622ac0728453079a006c315881d116a1dfc10980e711562284452801d020e22cc45a8013001220743bf87670eb6268c2a8871308d218243328a9481cf1df41c9843910b5039645387a71151009601288aa81bf1bc43474025914e2aac01240dd8026229406e88a2804b228445688a7004a2294459859d023218944c3810309fa041c35581b70b620e6a012c8b3004a28444564025914222b445380e5115e228445688b101be22d464d8caf103228b42be8afd018e0b8c6658c1d114e2f2c2c9859d1562068456288a31486268401287db0a76006c169869b0346316c1cc8bd509aa17444cf80ed019e24cc3d38b1501ce309445e8b3f056d039e06b8909135e1b3c02a8347008615ec66182a310f1039645184f70c4a0e6c2f085e3007e1aa4083855481bf229c3d388a880f3035c48488b5195e1b2c64d807881bb20742f0859f0bc624da042c92714c21b3c02a8347008615ec0428c9a81b71694355880881b319bc53f40d7855a233a067c2ad0d79033645a87d11391032e456875f0f0e1e2410d86a91591009645088a30a76290c5168b0700660092064c0c50565031e1718056817b28b405e88a0815728b445088a3148602aa062ca2d15ce2282061c8a50976026c18d40c18d46108200fc01f003208ea05ec8a3148614ec3b840b797c229444cc836711c625f40108892816707bc612400380062a62055c53b06a9021666184bd0109029e5f0836f06a9028e45289bd1145027e2be80e4812f24a444d4071935e332c03840798f5211b403c808f999615ea046cc9b100101e60298078811322d407a84370b0e0e141ca4085995e22d46618cc5197a32fc4118cb1074603aa03ec81915b501ee021834680db0594001806c80f3010c1a84033903200ca038c055198601c41a84073842e1d2c39d40718af6010a032cca100c901be5f086b3139a1742036cc45188e0b0c16382bf02c501ae47586cc80cb23ac65b4061987a1afa02fcc3d18a5015e434869280ab33b433b405399da107a021cced08d500ee0a388a4806b010c452403184ba22ca017c2cf114500b621288a4805713f4060402580e6228a011c04b10cd001600288b28017176c4544005802600d40058005004620f406740239162008c4568025040622044244025802600d40058005107a033c0028013127e009435785e3005900960058013066222c4440802f107a29944514023806a28440054005800a17842f184d0800b00d4002800b142222b2002c0350016008c02988b100aa00143bf89c1115e0b9c1988095004a028c01580351422002a015c203007622bc173883d006201ac16e8153045e04a4228825b0055015600288b1115e0b9c47f4053916200d4002800b00a6220403a4053942222b2002c0050d5a1abc4c34005806a002c3bf8053142222b401d80130d1220f44588331115e0b9c0118a3900d613d44b3881b022616942f288a3001213dc53289610ede12e400e802f0b2e113c2288943101e22a44c38055115203d421b876f115a00ec45782e7000a0c9c44f8779056229643c184e7039e071c030822a80ab08b411781c704da15943bc82b10ca600ac273846514b1014e01a800b1422004c344883d11620cc445782e700461dfc4408883005e014c04c809f114629943b7820f0fde1b9c06c80df0c1215840e381eb04661c1c54c40538016004c01a8331116222040178a11016e22b2019c34b149d008e01186ad0d5e261a011c00b002600d401184330066178c154883d12cd00ce45880331102014c45682031091014e0058035107a08d2019c035001620f40098023066200cc22a81d112ce16942154033801620f40098331005e29944514023801600d40118a11115900962d08655101206e4042402380a600d4005877f006613d44588025040600ec19888af05ce008c41e83d70062) (q (ReplayFast.packedGroup 6 0x39c00a88b5144e064c5f08bcd07d21b1c40e824d006100562bc8109183a16ac49f80150d6a03745588bcd12661b2c02a8351008603a44d7890901ae034445c80a6807f0adc4d48039956207b4479402d8af2289407c80d700a5000e07f8a2d1142228c29d8a43006615f459f88cd10ea226c52888a9114a2c5456280c501522064057869d020e229c45584f718b622c403f8caf116a000c22a802b15620adc0738039145a15f445088a30a76290c019887501fe226c59f8a511152229458a8ac5018a02a440c80af00fe229c458800300562ac415b80e708aa1dbc45a843701ea126c0be88cd0d3a041c45584f718b632bc0058c9b005a2f84513803f0b56178c49f82a914c60a3c35784a909662f34043852b01b614cc06e897b126627e436580d500f500fe59f88a510322b145218a2d01fe2c5445488a1114614ec03f88a71162000c0158ab1056e031405480af001622ac27b88b501ea10dc0be849b08aa00b45f08a27020e326c2be803310ea226c52880e708a2113c3b788cd0d3a316c6578c1d06ce2bf407c8933008a12e401f813100ba1ebc0b5877907b6178c23d897b00da028451288cf179a029c079404598b622d408388b100fe000c07f88a9193628b452188a1114614ec4528b15158a03140548b3f103202bc2be803310ea226c52888a700562ac415b80e706ce233434e800b115613dc07a843702fa126c22a802d17c2289c07c89330ede32bc29585350a66021c4bd80ee807322bc60d87770b56178c49f836700522f341548a6315fa064c20186af0952233c484837b011a249c33780a706aa00d40c5402d916222d445488a501ea10dc1f48203005a00d4022825301121bc4028850e800701fc07f88b5114a280c45480f5086e041c45588a70016042c516857d1142228c29d8a43006621d407f889b167e294445488a5162a2b1406280a9103202bc0588ab1056e1dbc03f88b51406233434e8107114e22ac27b8c5b116203d421b8caf00160b9432b8c9b064e000c01c8be1144e042460e85e3127e256c10d8227019e0144081410b915e178c49f895b0436089c1c086f100a2040a084c0e706ce03e449986cb00aa0d4402180e9135e242406b8a25139a100a058c8a71156228c450810901fe22a4452800b00fe22d421b88b1020e280c1728657064e02c2084c8af0bc6256c00a41079156179445340b182060a4c522893c800722a445280f5197a000c1b180b0807322d445488a501ea10dc01c80510f31040e149851a815300cc054410189a2211445184b713ce245a07fc80f114d00c6018819081f30ab401440f1926603c2038c6cb00e103c636580f080a724cc484805281e7242406c808c81df1b2c512807b80aa035c03d408d94c21b3c02a834700860234047407b921203bc1a34053935e01ac02980e900f503c602a890906a203be4d780e9008503b60d189cf17ae0b32075c0e315de0c7a047ccc5011d014e661805281d3330c04740e797ae267a02acccb00a90186239806081cb275c35d40df8d721aea06ec6b90d79008e011859481b703bc3eb40d581de309a068ca47184d033e06f88b68193032405e40cd85661dc2037c35d00dd02fe52889df00dd00ae22988ab0b2611544ba856f0f0e13ec2f189870f5e134401f802a816b22bc43589dc814f2f8415b8181014d02161018084810f32f465f88230fce2a6200ac93f0815000e65e8cbf104600543f38002810b28f406a80b4806700cc04f407f916e260c453400b9286002a03ec9a712f900e645288b501a200e2031cc31055a1eda024ca2d1142228c521853b0ae1002e453800b155622da012c0d900c9007e2be804b10ea008c2ca8a5109aa238c00f8a6680372c54516804b1142290c4d0802301c9005665e89f706ca126a005c8ad114e0054455800b08aa006c45688b3114e00542b0800b0e46009419088b50fa22534278843d019a10e4454401b82660454443840d09ce1dec45a868f0035009639188ad1166228445380151156002c22a881d142222d40c1885f130e0d04451401b8bb622a200ac8b1001622ac4438063115a229c00584551156012400a83cd003622d445088a308fe229400e8a6a803722ac45688a1114e002c02489e500c6228c00d88a308aa22cc45083cd116a10e41d4831309e21c8c3be80e90e1e254c4c540158356229c45580130016018c21c84f1009211541d4807d0e46229445688a10c4a228c00d8015100600941dd87c1134501f645588f71141018e454880f114d012603188ab0016221c22a88b300921c8c3bf8794809322b4453800b1156018c03e88a11166251c22a807f14222bc445a88a5086e060c07a88a3115a1a8c459881d1142229c455801b0ede012429a84ad0a5501fe27b88a280fb22cc4a3888708aa004c48688a50e462bc203cc3010872078419389890b921f5416e4063914e203c4544049916622b438c82230cd207c2012c8ad116620745098864804326a418382b68017002c45385e51155005645086f307b21374269400b916222ac456800b08a6005406088b2802b00945f088ad0b1e002c59f8bcb0afa2294562807d10ea015c22686b300f2307423988af1156114c0318021114e316c66588b3193628444118caf0f4e2c5404b8a510092033c49986cb00aa0d1c021857b198626bc48480d7184a00544be8b1d15fa) (ReplayFast.packedGroup 6 0x14403087610055008e45788b310d6000c3bf80091142136431285df13d21c141be802309ba14e4049870f0bfe098c44c406380062284247855f13d9018600188b30efe002445088af09b218942ef89e90e0a0df4264853901261cf444c405f95fa031a02ecb151562206415b405b80662064145402f915600544ad802e808b326c0148044805f22bc459886b0006228c2f1849d114213dc00484d90c4a0e9410d80fb005e199c3b182f50c8a13741d783ad02ee06640cd84c50382122202bc61d0c32178427440538f1e1412028c8ab002a22bc4518003020a178c459804f927e256c10d404991460fe423b402f914222bc26c80b515c1008e457886b00b500864b388b2803f228c3b7803a80370fe42684015915600844558013114a1674450801513e6038445140159156004c45288b1009e203c454805111062214450800b0d4e005445c88af09b2189401582f113d2177c59f8a2d013e15f453d8a5108722a7460d88cd162a080c1808c5b0b3a000c41f8ac31862228c521853b0c86250c176837d0a72030c01b84f10ef601044598c9b1562006c5e688990d3a079c00f8cad0f5a1d544cd85c68043179445b4015809e22ac00988a50b3a000c41f801513e6259c45940159156004c452880f162a28b404f8023116222840278aab11522bf43cb857d10ea015c0658b3f14a201bc21c800b0d4e0b941568be118b61674001883f158630c44518a43017a14ec321894312aa028c306898d006e25dc024855119362f34558893305ba209c010820d012200540318909005e32b41ba83270875008e45088ab002622942ce802313e603844514051800613d44a1878c804722ac00988a5101e22a421c88a1009e2aac59f8c5b0b3a000c41f8ac31146290c062853b01c2190c1fc84b71286221444189bb0bc61e344c68037094622cc64d8bcd156207e425e801b15fa008a027c8ab0d5a1abc4c3404997c2037c07289cd104d0116499803e8033289401c8bf7003202ea020c8b30efe024a01fc7b7121200ba01ccbe1016500c62ee88a8805700ac458402f9166326c25e80708057080c56540239862306c516857d009621d402b844d114214ec0118a510ba213540308933000620fc4578ac30c962c5406680210326100c61c805f121201ac02a8351008603a403289270b12026c31e87b0800701fc001802b08a622c2015c8a7115622d403f8003064203fc45484371121009e1ef80f705fd000e00180270b3a22aa013c8a700fe228400188a3004e115407040279162229c01588ab00262b0c45080031146178c2f08c5b01fe28b429d8a43006615f459f88cd10ea226c52880e1110a220c27b864300fe22d401788a9128623641938c9b1166257c6188437162a32bc00584b7108a26344dd84d1037a2f342e680370ba22ac400d81e7003e306c1728027080201e445840278202154428d82dd004e020460e82770115007e520801f12661edc48489af0d9e01541a8804301d2023c18c8801056e249c0c98403187100be0e688a6805722cc001802b0b3a22aa015c02b115e24fc453886b11421364001884511461dbc25b802f1156190c27b844b0bc617844c384d10a8626c4397872b0c7100be45188a1000612dc3b788b501fe22c4453802b005e111c2708083115222bc49f84d9115613dc2f0898709a226c409b8733099100be32188aa8057229c00180ff00fe22d445080450006228401580030b3a22aa015c02b022a045c4ed88aa8057229c00188a300fe228402088b5007e03fc454807f1162228400188a31286326c005820304c20b94422876f096e229c21b8a2d0afa14ec521803310ea226c58a8057195e09644af885b131a2bf45e687970d3600c422384df09c2222c4558b3f01c213dc0178a510072316c3638883110a178429c85d103ce090426882331472163413e881515623074242804911c600aa022c0450b3a22aa022c8a3008222a445189430ede10dc12c885b1156038432184f70c4a00bc44285e10bc6040429c854b0ac217fc283852280831154070402b9352064c015403f914e17944554039800603fc45088a30a76006c01c897c8063190c455402b944a03e406b80f0800722cc4528003114e004c45540158af2273406d4003928622ac45088a701fe228c27b88a5116a22a407a807f086e000c18a85e10bc61dbc01888a3114222ac27b8003062a1dbc3bc80411116229c31285e3114a03fc454819f033a28b429d8a43006615f459f88cd10ea226c5288b15158a03140548819015e1a740838c5b116222d403f8437195e002c1728c9b002a1154227802b08922ac415482b7127e039c60e803f1156229c4508625114613dc00183150bc601fc458801508920aa449f8c1d145a15f429d8a43006621d407f889b167e294445488a5162a2b1406280a9103202bc0158ab1056e039c22a88b5020e326c3b787790082222c466869d18b632bc0058261006a00b40c58afd01d900fe5f08a27005a25ec4988419058a06240278282806322bc49f8987088212cc0a0852b0e5a1ccc2844015916a041c03f80ff1152326c45188a1115613dc00183150ede1de4020888b114e178c2f088a5033e0674516853b148600cc2be8b3f119a21d444d8a51162a2b1406280a9103202bc34e8c5b01ea10dc657800b04b2216c4af8afd083a10640648931007e))) (q (q (ReplayFast.packedGroup 6 0x114c07e401d901e22a200dc8a1003a228c001800b107a004c532800b0026000c08286ad130d002e4558009003622c4229800b0026228400f800900362614005401f915e228c27b80230ec200aa00dc8b70bca22aa00cc67d003d0056458845302861d2c49d40079156001c2ed88a8800f22b40038015151a01d200ac8ab000a22b400388a51146190c2ce87af013225fa003c027115600144528033107e167445688b118b600845e68ac3167e2f8400d88b71146190c4b683f9003226ec58a8039151a220c442802d041e09c40038035090232b461884390f1a00bc4868a43006e019c51c88b3193601dc071802515620f54547812b012e24d457e816914a202fc3cb889313320fc40728827002900b64558005114a009c01988a307f200e454684b70c8620fc2ce88ad11620bac010845b05ba02642a888c7005a06b40d387ef008100e645586430b3a1ebc40b850100a5006e4558005114a16744438aaf1146011c280801a806722ac01985e5116d00ce45a88ab000a22b445882eb004200cc01d8a8d110e00d422d82dd0e9e154442e8301007100ee01988ab000a22942ce87d9114500e645288a30c86167442284b7005a00ec3f787ff0a9d00d61388007064e0e02019c8a3004e22cc45585030a02070c00288a5108a015a013c8ab006a009c4558005114a20fc2ce88ad006622c410582eb08a60b742a888a30c86011c4018075014500d62f288b6806722c410582eb1156026422d84531271009e4558035006622ac00288a50b3a22c4456820b05d6114c16e85511146190c02387fd1006009c05140358bca22da019c8ab116222b410582eb0132116c22985e5116d0086456802100662a3403a40339156001445288ad114616743ec809912fd008645688af183a2f34455800515862cfc0198035151a00e44438c5b004200d44558005114a2a3401988ad115e00fc1078481114500fe4558005063a0264024402198620ab405288a3148632b457e801901c600943ed80bf162a1e5c0108044807300d445788b1007e22dc0088038807f221c4554035806600d44558005114a167445985e10efe178c2824035915e22b44558005114a00fc01a88b6807f17944554033915e22b445588b500662a3444380a4807322b4458818f03720d82019c8ab000a229401988b308421ab43578986806700cc45b88ad115e22ac00288a5006b22ac1c8859d0fd500ce2f288aa805f229425d85cd095d00b645288a30c86028a014c8a3096e211c38d8a5f13f9004e4538013005222da010ca51004100a62f288aa80430ecc03e80b68027002c0048013130a22bc458845300561d8410583010862008400188a1114e1364455862513d200a439188a305da1fcc0494029914e22ac458800908a61832012c0eb1251004e01288a7002622aa012c8ab0042002440288030fe6228c45388a10c4a22c4005800908a61a9c00188a5108e082c32184b7014602742a882dd05ca0bc445785df0a6a0102010c8ab0042004c45340219156228445388a50d4e011c4514019914a16743a24015926615e401f4009914e203c45588a1001213dc4514009967e28b42be8a431142228c29d803314f62944455800913e6011c56280c5005e016c010859300ba039c55888cd0d3a002c00c82610006005445985e50efe12f464d8b15115200a462d883d13c62f340c98579004a307407c8a25005a24cc06b890900d601541a3804301d201946568c5b183a03645e68ac5103222c40058035010a2bf405540258b4a168c2f18428804322ac00489f3000622cc3bf883d0f4a201a00ccbe11166000c3bf883d1156278c5e68b3f145a15f400489f301722ac40258a7b14a2017c037802f1032228400a85e5097a326c58a802918b6228c52189a10a760144027828b158a307441382b70766100c07c80d7126624240358055068e010c074806501b22bf40694009801200a445c800a801322cc017881917c22cfc516857d14862284451853b006629ec52888ab002a014456280c500b625dc02f806f000620f40148c5b097a1dfc4f18bcd104e013c60e884b01f200242c989471562017401c80d71212197c2f28b15115228b464d806b00aa0d1c0218afd01d2029c0124009802a228c0018105005e00a462d802117c22cfc516857d14862284451853b006629ec52888ab002a014456280c500b625dc02f806f00061dfc41e89e3179a209c0278c1d109603e464d893311062a9c25e8819020a002458a8afd0192006406b890900d601541a8804301d2019406c80d315621f2c3568986809f000c08285e3009d0086001883d00421ab454a40518006041438b8480805f229445588a11146002c014802f09ee011c4f988b8805f22ac00a80031142228c27b80488053203c62d8b3f00a200bc455806d13e6228427e88a31486166c5168ac5114a14ec062805b114222ac31288af09fa018429d828f179a002c1308015000617942d58c1b145a22cc64d84bd0efe21ac01481ed00c500a62be805f089a00cc53d8a510ba213540148933158a229458a88a9156201740c98a25119e24240358055068e010c07489af00ca32b449380350cde062c57e857480c3228424589ee804722bc0308963004501b645588af005e228445184fd0016014400a806d12c6008c3b0802a80db00bc45088ab002a22bc45184fd0016) (ReplayFast.packedGroup 4 0x19b426589130aa211bc4c883b9076208dc00786830dd60f6402c853e801f22ac451800507f22294001800f0e722824016803d015a049a007c8a3000a22ac45284b71152003c018830c80230004457802b0e46009a006c321002a22d2000c8ab009a00bc45580010bb622a2000c005114a211400288a51162000c00888b5114612dc45586430026114c010801f05421544293808306420034012800100461d2c00d8437000e106c0f181b304ea0a6c0d880188023004c458800308a600344558005114a001c42388a3096e190c21c801105b215042a882d1012a106c33c84cd03c62a0c00d82750365004e458800308a60b9c45580990286004c326820f116a15442f088a31156001403488a4805f00bc4528005114d00be4a18033006a22ac2ce88b3005e211400e843515c500d645588b3005e2a340604033914e0134455402f800e229a016c01100e6002a015c60d1155003600688b0804f280400340158a62001e00380028027004c00a401180260042012c0130d61008e009868e8043004c25a401f802618fa00ec0131319006e00988fa801f145c452400d801a003c10c86848027229c2f288aa800b000c00288aa8017229c001c8a10006228c27b88aa800722ac00185e5116d000e009801b0006002c024401b803a0024458801b0642)) (q (ReplayFast.packedGroup 3 0x22945468947108a0d1401540018002229a006c4530016229c4268000800f001400380c1114900260048a8d1091000e00188a5000a229a001c8a71162000441f8003001a22ca001c8a71156167400080071146002400188490f221e3c5468816801b1dac45540038012212454685d51155000645580010006005c0264003800a000454688ab114a001c06088b28003000c00088ab000a22942ce8845000e250c00e8439101e22a2001c04d1155000600386a3000201344554001800a229442280110f0622c400288a51156228c32184b7000222bc0038003037600ac190832b065a003445a88b3066a11fc1fc802910d6) (ReplayFast.packedGroup 1 0x1156229c02688b1114e0034000800304060024000800b0006001445288a3008e02644bf40039166003445588ad000622d44538005000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x80004008000000800000000000000000010008400000410200040000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x80004008000000800000000000000000010008400000410200040000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x80004008000000800000000000000000010008400000410200040000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [30, 45, 52, 58, 82, 87, 100, 179, 207, 218, 235] 0x80004008000000800000000000000000010008400000410200040000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 50 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 89 ≠ false
    have hv : Q7.OrbitH7.ext p d 89 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 24) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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

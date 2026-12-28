import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1f22e45a899)) (.fork (leaf 0xc217c2d84f) (leaf 0xcf597242))) (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x3dc3f8780ef1cc3385706e)) (.fork (leaf 0x14224447889) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1c23646a859)) (.fork (leaf 0xfe1bc3384f) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xba14426845) (leaf 0x7e0dc17827)) (.fork (leaf 0x1d22a452889) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x38c358670c818e30843046)) (.fork (leaf 0x1ce19c31827) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x14227c4b88f) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0xfa1ec3983b) (leaf 0x11862926c))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1ea3cc728e3)) (.fork (leaf 0x1e22c457831) (leaf 0x63e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1822fc5d89f)) (.fork (leaf 0x1c61ac33863) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1722644b889) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1da3a4728c5)) (.fork (leaf 0xfa1d439855) (leaf 0x10d613424))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x2023e440879)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1ba35462855)) (.fork (leaf 0x1d61bc3582b) (leaf 0x12d82a))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x16a2a4528a3) (leaf 0x1596ab292)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1de3ac5586b)) (.fork (leaf 0x18622c41803) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xc05792f0)) (leaf 0x3d05e0b816a2c84a034))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 59] (by decide)),(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(low h 99 [100, 97, 103, 107, 67, 35] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(finish h)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(prev h 4 5 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1021842e851) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1e638c69873)) (.fork (leaf 0x16a2744c895) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0x1ce394718a3)) (.fork (leaf 0x1e61d439863) (leaf 0x1328b4))) (.fork (.fork (leaf 0xde14427847) (leaf 0xde19c27847)) (.fork (leaf 0x1d62ec578ab) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1121cb)) (.fork (leaf 0x1d21a433865) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x87)) (.fork (leaf 0x1c22844f89d) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1d239464869)) (.fork (leaf 0x104a07) (leaf 0x139842))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x11b806)) (leaf 0x1e62ec5b8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x18e31461883)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x2782f03e04007a0d01601c) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1422744d895) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xfe1dc33837) (leaf 0x1358ba))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1be35c698c7)) (.fork (leaf 0xda1942682d) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x13a2540e815)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1962ac45883) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xc758730c)) (leaf 0x3d85f0b816e2984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(bitC h 36 1 2 (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(low h 30 [32, 26, 22, 14, 62, 94] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 6 5 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x17e2ec5583b)) (.fork (leaf 0x1be17c2d84f) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1f63dc79873)) (.fork (leaf 0x1a626c49883) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1ba3544e85d)) (.fork (leaf 0x1021c437851) (leaf 0x105603262))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1d62bc568ab) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1d232462889)) (.fork (leaf 0x398370680ce18823026) (leaf 0xeadce252))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1e23a473869)) (.fork (leaf 0xf61cc3585b) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xee15c29817) (leaf 0xb355f2bc)) (leaf 0x1e62dc5a8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10410f) (leaf 0x17e2dc5789f)) (.fork (leaf 0xca18c22825) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x13e2744d88b) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1da39452865)) (.fork (leaf 0xf21dc2b837) (leaf 0x110619268))) (.fork (.fork (leaf 0xae15429813) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1de2c45782f) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xfa1b43584d) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xb212423809) (leaf 0x15222414809)) (.fork (leaf 0x16a2b452825) (leaf 0x15ceb2294)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1d632c5586b)) (.fork (leaf 0x19226444809) (leaf 0x12be50278))) (.fork (.fork (leaf 0xf616c2984b) (leaf 0xc3d802fe)) (leaf 0x1ee2e45b897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 93 [95, 85, 29] (by decide))⟩,⟨(up h 47 [45, 39, 111] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(prev h 0 7 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 1 (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(prev h 5 5 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1822f45a89d)) (.fork (leaf 0xd619431843) (leaf 0x12581a))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1ae27c4c897) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1d639c718c3)) (.fork (leaf 0x1e61ec39833) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xba16c2a853)) (.fork (leaf 0x1da2c45682d) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1e635469893)) (.fork (leaf 0xf21a432829) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x6a054)) (.fork (leaf 0x1422744c821) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1f63b4758cb)) (.fork (leaf 0x1021fc3785f) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xbc5712e0)) (leaf 0x17a2e45a8a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ca354628c3)) (.fork (leaf 0xde1a433827) (leaf 0x128820))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x3ec3f87c0f71cc3585b076)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x1021e43b839) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x1f63cc5d8b3)) (.fork (leaf 0x1622bc56831) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xe21bc2782f) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x13a26c0e81b)) (.fork (leaf 0x34c2d8570a814e28843026) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1e23bc758e7)) (.fork (leaf 0x10e18d) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xcb58f240)) (leaf 0x1722dc5a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 117 [118, 125, 101] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(prev h 3 4 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 83 [84, 81, 87, 91, 67, 19] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 7 6 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x17a2ec5583b)) (.fork (leaf 0xfe17c2d857) (leaf 0xd159b244))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x2023c4748b1)) (.fork (leaf 0x1a224446889) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1f23646a859)) (.fork (leaf 0xfe1bc2782f) (leaf 0x103e00260))) (.fork (.fork (leaf 0xda17426845) (leaf 0x7a0ec1682b)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x14d86a))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1b232463889)) (.fork (leaf 0x1ce1dc33827) (leaf 0x1298a2))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x10ea1b)) (.fork (leaf 0x17e2844f81f) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x1d239c728a9)) (.fork (leaf 0xfe1ec3983b) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xee1642b853) (leaf 0xb155b2b4)) (leaf 0x1e22c456831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xe61ac31823) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1b22844c889) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1d239452865)) (.fork (leaf 0xf21dc39857) (leaf 0x10e615428))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1622bc558a7) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xe21b435865) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x14620c11803)) (.fork (leaf 0x16a2b4548a5) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1d638c5586b)) (.fork (leaf 0x13224444809) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xf61742d853) (leaf 0x11e88c)) (leaf 0x1ee2fc5c8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 93 [94, 85, 29] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(prev h 0 3 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x17a2ec5a83d)) (.fork (leaf 0xe619c32863) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x16a2744a815) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1d6394718a3)) (.fork (leaf 0x1e61dc39863) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xbe16c2784b)) (.fork (leaf 0x1d62ec5588b) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1d21a433849) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x5a034)) (.fork (leaf 0x1822844f891) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x1111e9)) (.fork (leaf 0x1021f43683d) (leaf 0x12263d272))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xb956b236)) (leaf 0x1e62ec59893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1a632c61883)) (.fork (leaf 0xd219c31847) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1ba2f45089d) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1ee1dc33837) (leaf 0x11462126a))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x1f63ac5d8ab)) (.fork (leaf 0x1622bc568a9) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1ee37c6b857)) (.fork (leaf 0xe21bc3584f) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xee15c1b817)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x160eba572)))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x13a2344580d) (leaf 0x13e84c))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x120890)) (leaf 0x2f85c0b71642984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(bitC h 51 1 2 (by decide))⟩,⟨(up h 62 [64, 54, 30] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(inc h 2 5 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 70 [69, 78, 6] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(pinD h 7 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1f62ec5989b)) (.fork (leaf 0x1be17c2b84f) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1f63cc71873)) (.fork (leaf 0x1aa2644a893) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x2023846c8a1)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x106e06262))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xba15426845)) (.fork (leaf 0x1d62b45588b) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xe21a433865) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x2023fc7c881)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x14f69752c)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1d239c64869)) (.fork (leaf 0xf61ac2d83b) (leaf 0x11e635270))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xb5563234)) (leaf 0x1e62ec5a8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x2023045f8a1)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1762744d88b) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0xee1cc33857) (leaf 0x11161b268))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1de2bc4782f) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1b235c63857)) (.fork (leaf 0xe21b43284d) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xd212422809) (leaf 0xda1341680d)) (.fork (leaf 0x15e2a4538a3) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x15623445883) (leaf 0x12de54278))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x11f88e)) (leaf 0x1ee2fc5b837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 93 [89, 77, 125] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 128 [127, 124, 64] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 1 4 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1fa2f45a89d)) (.fork (leaf 0xe619431823) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x10c611266))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x20238440861)) (.fork (leaf 0x1da2f45682d) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1b2354698c5)) (.fork (leaf 0x1d61bc3686b) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xae12423843) (leaf 0x2102202402803004)) (.fork (leaf 0x1822844e821) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1da3ac6586b)) (.fork (leaf 0x2022043c841) (leaf 0x125e44274))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x11d80a)) (leaf 0x1ea2e45a895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x10f1c5)) (.fork (leaf 0x1ce1bc33863) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x2023e47b8b9)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1021e434839) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x1ea3cc6a8d3)) (.fork (leaf 0x1822c457891) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1b235c64859)) (.fork (leaf 0xfe1bc3584f) (leaf 0x1308b0))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x1422741081d)) (.fork (leaf 0x1722a453889) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1de3ac7386f)) (.fork (leaf 0x15e27c4780f) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xcd593242)) (leaf 0x1822e45a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 8 3 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1f22e45a839)) (.fork (leaf 0xc217c2b84f) (leaf 0x122894))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1121ef)) (.fork (leaf 0x14224446889) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1b235464859)) (.fork (leaf 0x1de1bc3384f) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xda1742884d) (leaf 0xee19c1b827)) (.fork (leaf 0x1d22c454889) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x19231c62889)) (.fork (leaf 0x1ce1bc33847) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1f63cc7587b)) (.fork (leaf 0x1be2844f88f) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1f23a4738e5)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x13783e))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1f63cc758e3)) (leaf 0x1822c456831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1822fc5789f)) (.fork (leaf 0xe619c31823) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1722644a889) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1d2394628a5)) (.fork (leaf 0xfa1d432855) (leaf 0x10de14426))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x2023fc4087f)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1d61ac3184b) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x11620c05803)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x159eac556)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1d638c658ab)) (.fork (leaf 0x18624c41803) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x102159) (leaf 0xc157b2f4)) (leaf 0x2f05c0b51642904a034))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 92 [90, 124, 28] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(bitC h 54 1 2 (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 125 [121, 117, 61] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(bitC h 43 0 0 (by decide)),(prev h 4 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x124898))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1aa2d44c895) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1e63ac728e3)) (.fork (leaf 0x1e61d439833) (leaf 0x10960b264))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xa213c2684b)) (.fork (leaf 0x1d62bc5582b) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1121d1)) (.fork (leaf 0xf21a433829) (leaf 0x12b826))) (.fork (.fork (leaf 0xca13422843) (leaf 0x5602c)) (.fork (leaf 0x1822844f899) (leaf 0x15269d28e)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x3d03e0780e91cc32054068)) (.fork (leaf 0x1021f43a85d) (leaf 0x12163b272))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xb8569236)) (leaf 0x1e62dc59893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1a631461883)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1de3a4738c7)) (.fork (leaf 0xee19c2b837) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x1da3ac568ab)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1ae34c63857)) (.fork (leaf 0xfa1b42682d) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xbe15c0f817)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x13a2444688b) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xc8589310)) (leaf 0x3d85f0b816e2c84b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(bitC h 39 1 2 (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(low h 116 [115, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 2 3 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(prev h 6 7 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1f62fc5d83b)) (.fork (leaf 0xfe17c2b84f) (leaf 0x123896))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1ee3cc69873)) (.fork (leaf 0x13a2644a893) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1021c434831) (leaf 0x105e04406))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1722dc1c837)) (.fork (leaf 0x1d62b4558a3) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x1d234464889)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x12a824))) (.fork (.fork (leaf 0xc611421803) (leaf 0x2023fc778bf)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x14ee9628c)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1f23a4738a9)) (.fork (leaf 0xf61cc2d83b) (leaf 0x1388c0))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0xb4561234)) (leaf 0x1762d4598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1fe2fc5789f)) (.fork (leaf 0xd219422825) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1ea3545a875)) (.fork (leaf 0x13e2744d81b) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0xfe1dc39857) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x14227c4e89b)) (.fork (leaf 0x1de2bc5582f) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1be3646b857)) (.fork (leaf 0xda1ac2682d) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xa212422809) (leaf 0xba1340e80d)) (.fork (leaf 0x348390560a814a28842024) (leaf 0x15d6b3564)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x11e23445883) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xc4d82302)) (leaf 0x16e2cc53837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 93 [95, 125, 29] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(inc h 1 2 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(low h 82 [81, 84, 86, 66, 114, 18] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(prev h 5 7 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x17a2d45689d)) (.fork (leaf 0x1c61ac32863) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1ae27c4b893) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1e639c718c3)) (.fork (leaf 0x1e61cc31833) (leaf 0x133836))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xf61cc2d853)) (.fork (leaf 0x15a2944682d) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1e635c698c3)) (.fork (leaf 0x1d21a432849) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x2883103205409812022804) (leaf 0x72064)) (.fork (leaf 0x1c22844e891) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1f63b47586b)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x125643274))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xbd5732e4)) (leaf 0x1722d452895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1ca35462845)) (.fork (leaf 0xee1bc33863) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x112a23)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1021e43a859) (leaf 0x13683c))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x1e22c4578a9) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1b235c6a899)) (.fork (leaf 0xde1ac3384f) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x13e26c0f81b)) (.fork (leaf 0x15229c52889) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x101133) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x15e27c4888f) (leaf 0x133e604be))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x121812)) (leaf 0x1722dc5a839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(low h 34 [36, 38, 42, 50, 2, 98] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(prev h 3 6 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(conC h 8 (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 24 0 0 (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1f62f45d83b)) (.fork (leaf 0xfe17c2d84f) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1f63dc798d3)) (.fork (leaf 0x1a228448889) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1c23746a89d)) (.fork (leaf 0x108a0f) (leaf 0x131832))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1622b41882d)) (.fork (leaf 0x1762bc568ab) (leaf 0x1686c9590))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1a232462889)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x10210418821) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1e23a4738c9)) (.fork (leaf 0xfe1ec3583b) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xb255d2b8)) (leaf 0x16e2d4598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0x1ca1b432863) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1da394628a5)) (.fork (leaf 0xf21dc33857) (leaf 0x1348b8))) (.fork (.fork (leaf 0xae15429843) (leaf 0x1ba3544e895)) (.fork (leaf 0x1de2fc588af) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xda1ac3284d) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x12222408809)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1f63ac6586b)) (.fork (leaf 0x19224444809) (leaf 0x13c848))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0xc357f23c)) (leaf 0x1ee2e45b8a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 93 [94, 125, 29] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(prev h 0 5 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(inc h 5 4 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1fa2f45d89d)) (.fork (leaf 0xce19431823) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1ae2644b893) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1e6394718a3)) (.fork (leaf 0x1e61ec39863) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1622b45288d) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ae35469853)) (.fork (leaf 0x1d21c434865) (leaf 0xf15db256))) (.fork (.fork (leaf 0xca15424845) (leaf 0x6604c)) (.fork (leaf 0x1822844e899) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1de3b4758cb)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x12363f272))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xba56d236)) (leaf 0x1722d4598a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xee1bc34867) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1ba2744681d) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1d239c638a7)) (.fork (leaf 0x106a0b) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1622bc56891) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1ee35c4b857)) (.fork (leaf 0xe21bc3384f) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1ce2bc53827) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x15a2744680d) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xca58d240)) (leaf 0x1822e45b8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 117 [118, 119, 101] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 2 7 (by decide))⟩,(up h 90 [89, 92, 82] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 7 4 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1f62ec5983b)) (.fork (leaf 0x1021842f851) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1f63cc69873)) (.fork (leaf 0x1aa2744a893) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1e639c728e3)) (.fork (leaf 0x1e61dc3a873) (leaf 0x10760740c))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xea1942a845)) (.fork (leaf 0x1d62bc558a3) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x10d1cb)) (.fork (leaf 0xd219c32849) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x85)) (.fork (leaf 0x14227c4e891) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1e23a472869)) (.fork (leaf 0x1f61ec2d83b) (leaf 0x11f637270))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xb6565234)) (leaf 0x1e62d459893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x202304588a1)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x12789e))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1f23dc738d7)) (.fork (leaf 0x17627c4d88b) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0xee1cc2b837) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1ee3646b857)) (.fork (leaf 0xfa1b43284d) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xd214424809) (leaf 0xbe13c0f80f)) (.fork (leaf 0x16e2bc548a7) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x19623c45883) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xc6d8623e)) (leaf 0x1ee2dc53837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 93 [89, 125, 29] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(bitC h 36 1 0 (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 1 6 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 6 4 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1fa2f45689d)) (.fork (leaf 0xd619c31843) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x13225c4a889) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1e63ac71863)) (.fork (leaf 0xf21d439855) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xde1ac33863)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1ba354698c5)) (.fork (leaf 0x1d61ec3786b) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x2402803004003004)) (.fork (leaf 0x14e29451883) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1de3ac718cb)) (.fork (leaf 0x12622c41803) (leaf 0x126e46274))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xbf57723a)) (leaf 0x3d05e0b51642904a034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x105115) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1ce1dc33863) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x11762744c))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1d239c728e3)) (.fork (leaf 0x1e22c457891) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1c23646a8c9)) (.fork (leaf 0xde1ac2782f) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xda19416825)) (.fork (leaf 0x1622a452889) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1de3ac5786f)) (.fork (leaf 0x11018f) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x10215d) (leaf 0xce595242)) (leaf 0x1f22e45a8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(inc h 4 3 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 2 (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 119 [117, 87, 55] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(bitC h 45 0 0 (by decide)),(inc h 8 5 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1722d44c839)) (.fork (leaf 0xc217c2d81f) (leaf 0x122814))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1101ef)) (.fork (leaf 0x16224447889) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1f23646a8c9)) (.fork (leaf 0xde19c2782f) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xa21342280d) (leaf 0xde19c17827)) (.fork (leaf 0x1722c454889) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1111c7)) (.fork (leaf 0x1ce1dc37867) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1f63cc758bb)) (.fork (leaf 0x14227c4b81f) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1e23a4738e5)) (.fork (leaf 0xfa1ec3585b) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1ee3cc738e3)) (leaf 0x1622b454831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1822fc5b89f)) (.fork (leaf 0xe619c31843) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1b22644b889) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1da3a4728a5)) (.fork (leaf 0xea1cc32855) (leaf 0x10de14266))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x2023f44087d)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1ea3746a855)) (.fork (leaf 0x1d61ec35863) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x16a2b4528a3) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1f63ac718ab)) (.fork (leaf 0x14624c41803) (leaf 0x128649276))) (.fork (.fork (leaf 0x2b03603c0600b215024018) (leaf 0xc0d7a2f2)) (leaf 0x3d05e0b816a2c852034))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(bitC h 54 1 1 (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(bitC h 34 1 2 (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(low h 44 [42, 48, 36, 60, 12, 108] (by decide)),(prev h 4 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1822f45d89d)) (.fork (leaf 0x1021842e821) (leaf 0x124818))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1e634c59873)) (.fork (leaf 0x1aa2744c895) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1ce39471863)) (.fork (leaf 0x1e61d439853) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xee19c2b847)) (.fork (leaf 0x1d62bc5588b) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x3a03c0700d119c33048050)) (.fork (leaf 0x1d21c434867) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x4f01e)) (.fork (leaf 0x14227c4e821) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1d239454869)) (.fork (leaf 0x1021f43d83d) (leaf 0x1398c2))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xb7d68236)) (leaf 0x1e62dc598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x19631461883)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x10613d) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1ba2744d88d) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1ee3bc748e7)) (.fork (leaf 0xfe1dc2b837) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x1622bc568ab)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1ae34c63897)) (.fork (leaf 0x1da1b43284d) (leaf 0x12f82e))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x7e0dc0f817)) (.fork (leaf 0x16e2bc538a3) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1e23b4758ad)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x13065927a))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xc7d8830e)) (leaf 0x3d85c0b71642984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(low h 104 [103, 102, 112, 120, 72, 40] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 2 2 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(bitC h 29 0 2 (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(prev h 6 6 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1f62fc5d89b)) (.fork (leaf 0xfe17c2d81f) (leaf 0x123816))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1021c437831) (leaf 0x105e04262))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xf61cc1d833)) (.fork (leaf 0x15e2b45582b) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1b234464889)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xa611421803) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1f23a4738c9)) (.fork (leaf 0xf61cc3583b) (leaf 0x138840))) (.fork (.fork (leaf 0x1ae1dc2b853) (leaf 0x11a804)) (leaf 0x16e2d459833))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x17e2dc4f83f)) (.fork (leaf 0x1ca19431845) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1ea3945a875)) (.fork (leaf 0x17627c4e89b) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1ca31452865)) (.fork (leaf 0xfe1dc39867) (leaf 0x110619430))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1be35c4f897)) (.fork (leaf 0x15e2ac5382f) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xfa1b43582d) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xd212423809) (leaf 0x19222424809)) (.fork (leaf 0x1ca2d452825) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1922a444809) (leaf 0x12c651278))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0xc4581300)) (leaf 0x1ee2e45b837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 93 [95, 77, 125] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 107] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(prev h 5 6 (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1822f45689d)) (.fork (leaf 0xd619431823) (leaf 0x12589a))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x1f23d4798e5)) (.fork (leaf 0x16e27c4b893) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1d639c718a3)) (.fork (leaf 0x1e61cc31853) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xbe16c2b853)) (.fork (leaf 0x1da2b45288d) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1e635469853)) (.fork (leaf 0x1d21e434865) (leaf 0x12c828))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x6d05a)) (.fork (leaf 0x1822844e891) (leaf 0x155ea4290)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1f63b4758ab)) (.fork (leaf 0x1021fc3783f) (leaf 0x124e42274))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xbcd722e2)) (leaf 0x1ea2f45c8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1ca354648c5)) (.fork (leaf 0x1ce1bc34867) (leaf 0x1288a0))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1101f7)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1ee39c53867)) (.fork (leaf 0x1021e43a869) (leaf 0x115623444))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x1822c4578a9) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1f23646b8d5)) (.fork (leaf 0xfe1bc35867) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1111a7) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x2642c8390360680cc11012) (leaf 0x1e23bc758af)) (.fork (leaf 0x13e2444788b) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xcbd9031e)) (leaf 0x1f22e45b8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 105 [106, 121, 41] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(filled h 44 (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 117 [118, 125, 85] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(prev h 3 5 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(bitC h 58 1 1 (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 25 [26, 27, 17, 9, 57, 89] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(prev h 7 7 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x17a2ec4d83b)) (.fork (leaf 0xbe16c2b81f) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x16228448889) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1b23544c859)) (.fork (leaf 0x1de1bc2782f) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x7e0ec1782b)) (.fork (leaf 0x15e2b4558a3) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1d232463889)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x110a1f)) (.fork (leaf 0x13e26c4b88f) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1d239c72869)) (.fork (leaf 0xfe1ec3585b) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xb215c29817) (leaf 0xb1d5c2b6)) (leaf 0x1762dc5a8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x17e2ec5789f)) (.fork (leaf 0xd219431845) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1b22e44c889) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ea3b472865)) (.fork (leaf 0xf21dc39837) (leaf 0x134838))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x17a2d44e895)) (.fork (leaf 0x1de2c4578ab) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xe21b43582d) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x18620c21803)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1f63ac658ab)) (.fork (leaf 0x15224444809) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0xc2d7e23c)) (leaf 0x17e2e45b837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 93 [94, 77, 29] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(prev h 0 4 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 87 [88, 85, 119] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(inc h 5 3 (by decide))⟩,(up h 91 [92, 95, 27] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x17a2ec5689d)) (.fork (leaf 0xce19431843) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x7a0ec1981b) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x13e2644b893) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1e6394718c3)) (.fork (leaf 0x1e61dc39833) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xde13c25847) (leaf 0xde1ac2784b)) (.fork (leaf 0x15a2ac5288d) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ae35469893)) (.fork (leaf 0x1d21a433829) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xca13424845) (leaf 0x5b036)) (.fork (leaf 0x1c22844f891) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1f63bc768eb)) (.fork (leaf 0x1021f42e83d) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xb9d6c236)) (leaf 0x17a2e45a8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1c634c61883)) (.fork (leaf 0x1ce1a433863) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1ba2844e81d) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1ee3a473867)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x114621440))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x1822c4578ad) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1ae31c4b857)) (.fork (leaf 0xe21bc3582f) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xb613425843) (leaf 0x4207c0e81b)) (.fork (leaf 0x16e2bc53827) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1da3ac5686d)) (.fork (leaf 0x15a2744888d) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xc9d8c240)) (leaf 0x3d85f0b816e2c853096))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 13] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 2 6 (by decide))⟩,(up h 90 [89, 92, 94] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 51 [52, 49, 115] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 7 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1762cc4d83b)) (.fork (leaf 0xfe17c2781f) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1f63cc698b3)) (.fork (leaf 0x16a2744a893) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1d639c728e3)) (.fork (leaf 0xee1d439863) (leaf 0x107607262))) (.fork (.fork (leaf 0xa213c25847) (leaf 0xda19426845)) (.fork (leaf 0x1762bc558a3) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x394368670cc1963084504a)) (.fork (leaf 0xf21a433865) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x5)) (.fork (leaf 0x14227c4e899) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1d239c54869)) (.fork (leaf 0x1f61ec3583b) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xb5d64234)) (leaf 0x1e62d4598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x2023045c8b1)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x12781e))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1f23dc798b7)) (.fork (leaf 0x17627c4d893) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0xee1cc33837) (leaf 0x11161b434))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1da394568a5)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x1ee3646b897)) (.fork (leaf 0xe21b42682d) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xb214424809) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x19623445883) (leaf 0x13d84a))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xc658523e)) (leaf 0x16e29c4b837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 35] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(low h 101 [102, 103, 97, 109, 69, 37] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 1 5 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 96 [92, 88, 128] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 6 3 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x17a2d44e83d)) (.fork (leaf 0xe61ac33863) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x16e27c4b817) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1e63ac718a3)) (.fork (leaf 0xf21d439865) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xd219c32863)) (.fork (leaf 0x1da2b44682d) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1b235469895)) (.fork (leaf 0x1d61bc35863) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x610a212422843084)) (.fork (leaf 0x1c22844e821) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1da3ac5586b)) (.fork (leaf 0x20220438861) (leaf 0x126645274))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x11d88a)) (leaf 0x3d05e0b816a2904a034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a03403805409004) (leaf 0x1ce324638c3)) (.fork (leaf 0xee19c31827) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1021e42c839) (leaf 0x11762726c))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1ee3cc6b8d3)) (.fork (leaf 0x1822c457831) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1b235c4c859)) (.fork (leaf 0xfe1bc3582f) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x14227c1081f)) (.fork (leaf 0x1d22a453889) (leaf 0x1646c1298)))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1fe3bc758af)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x2b83703e0600ba1502601c) (leaf 0xcdd94242)) (leaf 0x1822e45a839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 94 [90, 78, 30] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 14, 2, 26, 42, 74] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(low h 46 [48, 42, 38, 62, 14, 110] (by decide)),(inc h 8 4 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x17a2ec5983b)) (.fork (leaf 0xbe16c2b84f) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x2023c4778b1)) (.fork (leaf 0x16224446889) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1f23646a899)) (.fork (leaf 0x1de1bc3382f) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x620bc1682b)) (.fork (leaf 0x1d22e454889) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1a232463889)) (.fork (leaf 0x1ce1bc33827) (leaf 0x129822))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x1f63cc5d87b)) (.fork (leaf 0x1be2fc5089f) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x1d239c728c9)) (.fork (leaf 0xfe1ec3985b) (leaf 0x1378be))) (.fork (.fork (leaf 0xb215c29847) (leaf 0xb0d5a2b2)) (leaf 0x1622b448831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xe61ac31843) (leaf 0x12681c))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1722844c889) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1d239462865)) (.fork (leaf 0x1ea1d432855) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x17a2b44e88d)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x12620c09803)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1d638c6586b)) (.fork (leaf 0x18628c41803) (leaf 0x12964b276))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0x11e80c)) (leaf 0x3d05e0b816a2c852094))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 93 [94, 89, 29] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 125 [121, 93, 61] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(prev h 0 2 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xd619c32863) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1aa2d44e895) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1d6394718c3)) (.fork (leaf 0x1e61ec3b873) (leaf 0x10960b414))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0xba16c2684b)) (.fork (leaf 0x1d62ec558a3) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ae354698c3)) (.fork (leaf 0x1d21e434867) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xca15422843) (leaf 0x5702e)) (.fork (leaf 0x1c22844f899) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1101e9)) (.fork (leaf 0x1021f43a83d) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xb8d6a236)) (leaf 0x1e62ec598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1a631c61883)) (.fork (leaf 0xde1a433863) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1ba2744d81d) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1ee1dc33857) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x1de3ac578ab)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1be35c63857)) (.fork (leaf 0x1da1b42682d) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x13e25c0f817)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1da3ac728ad)) (.fork (leaf 0x15a2744688b) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x120810)) (leaf 0x3d85f0b816e2c853036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 13] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(bitC h 51 1 1 (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 2 4 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(pinD h 7 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1762cc5583b)) (.fork (leaf 0xbe15c2781f) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1ee3cc59873)) (.fork (leaf 0x16a2644a893) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x2023846f8d9)) (.fork (leaf 0x1021c428831) (leaf 0x106605262))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x20230440841)) (.fork (leaf 0x1d62ec568ab) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1d236464889)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1f23a473869)) (.fork (leaf 0x1f61ec3985b) (leaf 0x11de34270))) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0xb4d62234)) (leaf 0x1762d459893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x17e2bc4f83f)) (.fork (leaf 0x1ca1d432845) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1762744d893) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0xfe1dc39837) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xb615429813) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x15e29c4782f) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x1da1b43584d) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xb212422809) (leaf 0x13a2340e80d)) (.fork (leaf 0x10f1a5) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x13623445883) (leaf 0x12d653278))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x11f80e)) (leaf 0x1ee2fc5b8a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(inc h 1 3 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 95 [87, 79, 31] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xe619431843) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1e639c718a3)) (.fork (leaf 0x1e61cc29833) (leaf 0x1338b6))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x1b235c2c857)) (.fork (leaf 0x1da2b45282d) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1e635c69893)) (.fork (leaf 0x1d21a432829) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x103145) (leaf 0x73066)) (.fork (leaf 0x14227448821) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1da3ac658ab)) (.fork (leaf 0x2022043c861) (leaf 0x125643484))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xbdd742e6)) (leaf 0x1ea2e45a8a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x388350660c818a30842044)) (.fork (leaf 0xde19c31847) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x2023e47b8e9)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1021e43a839) (leaf 0x1368bc))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x1b235c6a8d3)) (.fork (leaf 0x1622bc54831) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1b235c6a859)) (.fork (leaf 0xde1ac3382f) (leaf 0x130830))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xf616c1d81b)) (.fork (leaf 0x1622a453889) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1de3ac738af)) (.fork (leaf 0x15e27c4788b) (leaf 0x13466127c))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x121892)) (leaf 0x1822e45a8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(filled h 50 (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(prev h 3 7 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x17e2ec5983b)) (.fork (leaf 0xbe16c2781f) (leaf 0xd259d338))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1f63dc798b3)) (.fork (leaf 0x340580a012223846010) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1021c437869) (leaf 0x1318b2))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1622bc1882f)) (.fork (leaf 0x15e2b45588b) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1b232462889)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x2023fc7d8f7)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1e23a4738a9)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xae14c23817) (leaf 0xb2d5e2ba)) (leaf 0x16e2d459893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xea19431845) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x13e2744d893) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1da39462865)) (.fork (leaf 0xf21dc33837) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x1ea3545a895)) (.fork (leaf 0x1de2c45788f) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xda1ac3282d) (leaf 0x12e82c))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1322240c809)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1f63ac5586b)) (.fork (leaf 0x15226444809) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0xc357f2fc)) (leaf 0x1722dc53837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 121 [123, 125, 89] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 127 [128, 125, 123] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(prev h 0 6 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(prev h 5 4 (by decide))⟩,(up h 91 [92, 83, 27] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1822f45a8ad)) (.fork (leaf 0xe61ac32863) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xf60f41d82b) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x16e27c4c897) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1e63ac738e3)) (.fork (leaf 0x1e61ec39853) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0xb215c2a853)) (.fork (leaf 0x1622b45282d) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1e6354698c3)) (.fork (leaf 0xf21a432849) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xca15426845) (leaf 0x6704e)) (.fork (leaf 0x1c22844e899) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1da3ac718cb)) (.fork (leaf 0x1021fc3d86f) (leaf 0x13a844))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xbbd702de)) (leaf 0x17a2d4598a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1aa324628c3)) (.fork (leaf 0xde1a433847) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1d239c63867)) (.fork (leaf 0x1021e43b859) (leaf 0x114e22442))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x1e22c4578ad) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1c23646b8d5)) (.fork (leaf 0xe21bc3382f) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xba16c0e81b)) (.fork (leaf 0x1ce2dc53827) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1da3945686d)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xcad8e240)) (leaf 0x1722dc5a8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 61] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(prev h 3 3 (by decide))⟩,(up h 90 [89, 94, 82] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 7 5 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1f62ec4d83b)) (.fork (leaf 0x1021842e859) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1f63cc59873)) (.fork (leaf 0x1aa2d44a893) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1ce394718c3)) (.fork (leaf 0x1e61ec3a873) (leaf 0x132834))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xbe15c27847)) (.fork (leaf 0x1762bc5588b) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x10f1cb)) (.fork (leaf 0xd219c32829) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x7)) (.fork (leaf 0x1822844f89d) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1f23a472869)) (.fork (leaf 0x102a03) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xb6d66234)) (leaf 0x1762dc59893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x390360680ca18822024) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x17627c4d81b) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0xfe1dc33857) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x1de39c578a7)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1b235c4b857)) (.fork (leaf 0xfa1b43282d) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xd216424809) (leaf 0xde13c1780f)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x19626c45883) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xc758723e)) (leaf 0x3d85f0b71642984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 93 [77, 125, 29] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(bitC h 36 1 1 (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 1 7 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 6 5 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1822fc5d8af)) (.fork (leaf 0xd619c31823) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1422644b889) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1ea3b4748e5)) (.fork (leaf 0xfa1d439865) (leaf 0x10d613266))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x2023c440871)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x1d61bc3584b) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x640a813024043084)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1f63bc7586b)) (.fork (leaf 0x14622c41803) (leaf 0x13b846))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xbfd782ee)) (leaf 0x3d05c0b51642904a034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1ce19c31847) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x14227c4d897) (leaf 0x14b68f28a)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0xfa1ec3985b) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1da3ac728e3)) (.fork (leaf 0x1622bc48831) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1c23646a899)) (.fork (leaf 0x1de1bc3584f) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x15a29416825)) (.fork (leaf 0x1722a452889) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1de39c5786f)) (.fork (leaf 0x12223c46889) (leaf 0x13f84e))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0xced96242)) (leaf 0x1722d454839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(prev h 4 4 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(inc h 8 6 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x276a19cc339155d0de6128857c86ef09cc12942e385d20b8c1164373954e04e427b81ae86e3090c3cd86c30d7d0db63cd8a43144d0dae1d683a9046506ce0d98aa686d3290c523837c86cf24d449b823086cb1e6c5b68231126a28ba1a6c8f106990d6e0f588cb069b23d411b4349954e1d945af875e820303fc0808232865f21cc4c3895886572aac1098b05041d07ae55888c703d6232a193c35706a608b2190c33f068a08ca18ecf711f010a361468dac86370a346d54309851a36a2183c28d1b4d097612e8cbe860b097465e430384ba32ea17fc25d19710bf612e8cb6827b04f465842fb827a32ba17ac13d19590bce09e8caa85db04f4654413f827e324a16fc13f19210b7609f8c8e85b704fc64642d9827e322a16bc00b19050b561478c2c85a70a3c61542d1851e30a2167c28f184d0b360a28c0a85130a245fd42cb85122fe2145c28b17d90a4e1458bea84ff2f74149827f179d0b161498bca85732a7436a42b787e62aca159c2b310ea2ad215acaa3011a105c07842a386c208b2150c2c906610a763b486c90e850a6e003882f0ff6217a14cc6a90d562b0a14bcdbf1b820a461658aae851b36840008da2850f32543688c96835f06bc5534027954603c401380f6850b24e449d823085032ab41878051062d09ee5528743168e1d02131cc03180a18a455440918c760244555413f990e090c644413d994a329c09dc13b0dd61bb4555813f156d04ee553813b027a2aac3778ab684c3325457f8c9682d33304661816902ea2a943898aa684bb32cc1258cb481d731cc6388af9188d03a662d80e918b9002e0058c6d18b631740a3800b05060a3c63680eb183a30b461f800b051e051463680eb18de314c62a8c47187630ac14b8c1a828f30c457a8c3281d7317462d8c1315ce3052005c29901d60a3c617828318420a3460882891802051c130826304f60a0412e800b1efe3df45c8400b80162e7a12ec25d17590a061428bb684f70a045e2426384f62f52130c26117c9051e1438bf281d70a3c141814505120a2c6218c45186230cc6168c1d183e304c60a8c0d17f62fb4075827f04c62f345e78bc9177a051c5dd40eb97ba2f5c5ec80eb05210a661478283028a315c62c8c47052a30fc6168c1f052f302c6018ae118090a566238c3115e230ca149c293177208ec5dd429384c62ef2148c68b15450a3e611824918490a0e0a2828d181d05161478291050609fc1318bdf17c22f645e68bcf17922ef40a28bba85230a2c5f7428f85122ff2146c28d05160a1c5f8428d85122ffa145cbe700062fa2144cbf5047e2fda143c26105062f8a130c27b04c22f4a13dc28104f62f0a140c28505022ed2142c285050e3df47bd8b8e850f002c5ce428584ba2eaa141c26104fe2f42130c27b04c22f0213dc28104f62eca140c28105063dec7bc8b8c8507002c5cd428184ba2ea213fc26104c62efa130c27b04c22ec213dc27b04fe3de47bb8b8a84ff002c5cc427b84ba2e9a131c261175e098c13d8f751ee62e1a13dc00b1729098e12e8ba284c309841318f771eea2e22131c00b172d09865d2825d953e2e82005ca9b172500260048b45001509560048b43001509460048b410015093e0048b3f001509360048b390015001e0048b17001500160028ad3000d092e0028ad1000d09260028acf000d000e0028acd000d00060008acb0005090e0008ac9000508fe0008ac7000508ee0008ac5000508de5508a9d157d08ce54f8a9b157908c654e8aa1157508b654d8a9f157108ae0058a990011089e54a800a842b2a4c00542079522002a102ca790015080e53b800a8403282400541ff940e002a0fbc919001507d644b800683e7225400341ed9122001a0f5c88f000d079e4458006839f222400341cd910e001a0e4c885000d071e4348002835b219400141a590c6000a0d1c85d001506863838006833f1c14003419d8e02001a0cdc6ff000d063637e800683131bec00341878df2001a0c2c6f7000d05ee325800682f31924003416b8c86001a0b3c63f000d058e31e800682bb184400141538c16001a0a8c607000d053e2f08002829b177c001414b8bba000a0a4c5db0005051e2eb8002828b17540014143800e174c0024141800e17440024127800e173c0024121800e1734002411f800e172c00241158006171c00041138006171400041118006170400040e38b5e0022070c5a30011037e2bd800881bb15e400440db8ade002206cc51500110356289800881a7107c00440d185be0012060c2db000902e616c800481570b5c00240a985aa0012053c2d100090296166800481470a7400040a1852e000204fc28d00110276145800881370a240044099850a002204bc153000902560a880048127053c002407d8296001203dc149000901be0a3800480db0514002406b822a0002034c11300010196055800480c702a40024061814e001202fc09f0009017604e800480b7026c00240598132001202bc06500090156031800480a70184002405180be0012027c05d0009010e02d8004807b0164002402780ae0012012c0550009008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x82c555421184222aaa199c333155d0c5e18b8aac862b0c54556431186222ab22bcc95d156915de3a08aa48aeb1d0c55245738e7a2a922b8c95f1569095612a8a8c86770cec557456f86622aba2a5c7bd155103ce0798aa281e303c455142dd847e184a168c69715450a2e3488aa2828f1eac3d98a26816b0b7405a8c7b01d631c46398c7d0d462a8c62e8c6118960a2c61880cb186502d62a582d118ba316c0a382d118b6152c05a828b189a30d4167850d04c60b2c1498529058a2f1c56b8bc8828f311c6258147051502d661880b5186510ce73384331cd106460c88aa48adb299c3d084c48ac32adc2b28ab7027204fa063c0c7018608b22abccf70ee233e207bc0f71545155647f8907158514a62948bda85a30b4463243e387c63d122a9c3e31e85152e1688c6684c7098c603450d8a1a305a2a4c9f113b51516556803500ae0c422a0c2e5155d14fe555808d04f2082229ecaa90fe21f0229dc9e113ca0f5a29bcf211e4614dc2828ab68a7314042768ac08a6f3c844fc8f228a6b38541a38e168a67352c3fa8d4c8a63399c47b8e6881532ab418780a9062114be559832707da0f72296c77f03be08dc295c005046512ee6c381f11b09123e6ac8d5b1a96353469f8b151a6d0f064808ac287571f7c555431386262ab219bcaad062e2b5418942d7955228ac3e487c0836f06dc55342d3947a28dc56142cd956a290c5238ab1055e116a01fcaaf05ca103c01f429591e623bc561428f956a0aac24e845e84ef159410442718e2a1c6411841f184e209dc5558853154507be0f881ef04590a0e1e088f71561098619b8aae84bb1c9c3948230828b123c55b413f8a0612ea09ec7230e3a08c2074caa90f8a2d743e040e787560e9c560400b84c214ac12e813d0512328c09f82d3059a002c0a28283051e320c6388c8518620a540738c3318e6198460240e79816307c0748c33186231cc6388c13182a039c33f8aa281d330b460d8c2b1882314c0748c68859b0b3461d82d701d6313a169c2d701d60b4c6298c6b00163212295c169199909866708cdf0a56333c1308cd08a570a2464f82fb060a0b7e0b48cca85130b7c29582d118d60a241698c548a5732041688c6518b6317463f8c7315f631c2168c28918a2313c14a828b84fe30da144c27f059a30f213fc2d10a5614b4144828b0a5209fa296c263181114ae2868c188a532abc295852915462f642fc8bd68a572a9c5ec804d17ad14a65eb804b17b114966c980071b29148e6e680051b9d14865578ddb15660be46ee451b9d4210447514517955a146c28b8ab51e2e27bc78c451b954a3c5c2738f188a2f3c5c2248f1887c70f8c7a084991e7d0f8e1f18ab48a2b3d8412a8f6285ab3da40048f6a85a70b3462082d50a1a0a0c60e42cd85a6145413182cc8a2b143460d420984122aaa289caa91482144636787bc8a1f04bc0de81b68a1b304c0478c1489ff31c463986b70d6208da27ec249046513ee5208791145913e62f5874489df000417584ee89e729f44f489d489df0a9414f44eb9dee12b477c44e98ca2179c2f144e59162187430944e38c9e194411844df9dee128c77c44db9562134c5bc88cc89af2ad44ad8b7312b9134e4628ab089a31eec5544185954e111c0c2875e899f2aac1088209010a08cc10e82171581132e04282328993352c6a688051551131e7338e69075e242455844c5944a2de451642a386ba0a8a109c213155513064ea8b6713b900fe5578321046600fc1c444bf94ca24bc51244bd8732029c1cf44bb8592122a259c927125208c224dc73f154912665298aa8892f1a7411b4489947e247451744819566166223fc3f1056e19e223ec137041111ee24e849f046511ce05b80bb045911ae55784110675037600280df01ba0b82234cab111962dcc466416795461a440b3868c88cb231c558446392ae2ad2230c9e713d62ad4157830e88bb3bdc4c58ef888af0d341cd81f7920a242c11b41a3834607dc561444989c62ab2223c75b154d111655a849f0246117a221c2c9155d11065558131043e082a025c04b155d10ee6a582251a9910e63c28789158510de7a3856b1e910f8e79f8f4107c6291455844358ec62d243b0443391f623e411b4431960206d2217c3cb14490cd619a8aae884f33f468944238d3e1a84204402b80562ab207cc0f9154510864678ab087af296c1eb441f9e56093c79643af9cce0ebc73440fb9dee3be44cc899b046d03d607d8aa281232a8c57180f4811f023c0488aa2883b38e4727441b9d5e093475844159e96105220ccaa304e603d21f0c3e11ea910561f08f5287030e045584413930a260c561441188322aba206c70b0dca0dc2204ca5f14ae2b0a201c97b156d10063498b490d290ffe55b8977170625ea1efc3df15550ff6327861287f71654559438187022c741c143f593b22e144eb43f38ed61dbc56143eb9dee128477c43e39e7e151c7a043e19e9e09447a843d995461d3c3a683d886cf0d9c51243df94ce1ba43ef43cb916e0f2a1edca7f152d0f663468b550d1d0f5e5318ac287ab1e943d1823087a71c5c4ed43cf950a24bc4ee415d82ba08c21e5c8b5046106e60dc8aa6878b1d6c5b1875c878719cc5aa86708437352c10d8d4c872f0d2c1ee435b86b62ac21cac4911646124a1c4caaf06722c8419a437f8b3227dc1bdc59d125e)) (q (ReplayFast.packedGroup 6 0x1abe55b81451642124a356ced71dd51aae04680f08d5321f411b469799ee1dfc67c46958ace156434341f79a4234a20b5ce6703ee39a20b1c16b02c61622349c2f705e208b2348c1e303ca08b2056c08101591a3e36182308d1b33dc3bb8cf88ad329942b48ab68d1704e455b468794562e145144685811e0e6233fc7ed0cfd1a0e3678aa48d0308c4360857a8cff1fcc561467d9cbe39d2338cdaf056236c205ec047017905462b981510ae919a64f189e91585199613889d48cc33b6c7778f0085070a0c119427584ea2b02326c70b0e1e08c216ec61f05b9192e1688b53051518d631a82dc8c93189c41a86728c7b20ac31e46478a7e191409d85928c8b2aac2b281390a7d190e55180c904da03c224cca5509322ac2158c2b305622ac2320c20d1602083a31fc8250c7b1c34410463b954a064c57e819882f71c7c38d823082f305e40bd85a88c6f10b4215822c8c5f0c4458d83148c5b15e40f684628c571c5c4104629930e262411b46239482289a310caab04222ba41094431954e10c40d940bd805a02f40ad857e8c332ab401885468c2f06f40e082328a8f2ab415784e1061d126624c854715691856552803503820652309ca3f124a289a308c92b125a08c2159c2b31559183e73a8e77075e396c306ce3d1c8d0d1e1a38aac86073b0c74b83028c1739b474046099c863972303ce431cad181670d8e308c0737bc70242f39bde382a165c2cb05e518066a88d648bff35446b545fd9a4a34ea291cd251a8105a60b48d12805300a4677452199aa33ba28bc02919d1145666a8ce885fb0bb42918d5285db0b8c2908d3c85c70b8c28b8d2685c705a428a8d1482d302dc17e8cfe816f00a41768cea80530b640b48cd6801f003c006823b008a0b8c0144071847e02dc03b81e500e114b63bb81d70a590ff645b861b047e1e7431a83fc8a1b29d44d444bb951629ca20fca8b14050bee54589a684ff09fc17d429384fe3184149850d18f10b6613f82d90976318a1f1c41f07c5149629283e28bf73bd478345f39de63c1a2f8cef51e0917be7798f048bd33b2c77045e39d963b7a2f0ce8d0611177e7328e7a8bbb398c73d45db9cca39e22ecce631cf1175e71c8e508bab38ec72845d39c22389a2e8ce131c4d173e7098e288b9b0a5c6fd428d9ae20a322e5cd73051917266a48d5c8b8f351c6ae45c59a92357a2e1cd1b1a61170668e8d328017002c68543058016342217dcc6105b109fe17d827f18710bee61a8c4c85ab3d6416a42df9eb23d7205ac0b519e50b1605a8cf0801702d40058cf485130b1466c40b58b820b7c18282fb016a0a2465045c1858a33722a9c2c519b50b567ad82d487c33d341f043e39e760f8a294cf370aa5107e78a841e8a4b3c4c20f431b9e220c6a28dcf0f06350c2674f8308860f3a74183441b9d36106c28d8ea88837106c75b42979b7a0a5a17fcdbb05fd0bd66dc82f485e736d4179428d9b060a3216dcd8105b50b3e6bf82ce859735ec16545239a72148669185179a22145667d82fd99ce0bb60b48cd285b331dc14941698a1a05a417e82ed193231d416c416982d23312286cc5f097730d462442639792098a18ecbc704c50b5618e82d50a2a3d9a16ac2d51edd0c7618e84bb0a2a3d9225dc2d51ed9107e20f8f290a2e3c7a20fc41f1e650c6e18d8f270a2e3c7218dc41f1e610c26184851b1d590c2620d8eba860f0c1c28d8eaa860f106c75c43038606146c753430388363ad214bc303060e0a5c6e543078a463762181c5211bcd0bfe17f8303052e3722181c5231bad0bfe2908de485eb0bd417f82971b8d0bfe2918dd485eb14846f142f385e60bd414b8dc485eb148c6e942f38a423782146c28d05e612ec6c842f38a4a367a16dc31b05b612ec6c742db8a4a3672167c309059e12ec6c642cf8a4a366a165c307059612ec6c542cb8a4a3662162c2c5060602d464e82f4858b05a4664429385260bfc17982db19350a4e0b48cc684c70b3c286826305960a4c16285288b7f1b4c55444c7925a1b1c3cd857a8783399c73484c7078113e64ed8505155d045e121842d023a045a274caa50eda13e2166ca410599139611f864f09c9125611d84e8888727dc55b89fd088612521edc23f011601c2004c00907b516f611f83fc86f716641bd45bb93c627c44ec429d853a2a922dccc730d4631c22dbc675169a19ea2dacaa90f8a2d3c3e141558496127c09781bd0246055207cc62504922004483864c8123024407c440d926e1032056c249015916ce3af8aa68b631d94553448b89162ada2d7c7c1155116b63df8aa88b571f9455545a9800e217a2d3c761154d16963b18aa686fb0df455845a3800221b22d0c9591569167e4bf8ab68b3725e455b425184a229ea2c9c975156d16464be8ab687bb0f74559458d849219322c5c8c915610a7e000829e8b13232c55845878006183a22dc45b156910961218116870b0e14558424d849a10921c1c3831561160e12587088b0308fc038430f861e2ab22bfc23b005106d60da8aa6861b0c3455642e1800a0b8222cc4591569117e22f8ab4891b123455b457d892a2ada249c493156d12462488ab68a33092c0aa424f849e14620d8c1b1154d06660cc8aa48327064c55240678006019a0c7c18f154906560ca8aa4832f065c552457b84861afa106c20d1555083e1078aaa8417) (q (ReplayFast.packedGroup 6 0x293c12a47f195521fc42a547f38fe62ad240cc0cd0b0103de551826d0192103c07b48178966130229bc5370bc5205622e8ab68bf302dc0b48427038a338a026c04d0bf22a9a07acaa301ee2b7407a47939ce2106e3c98e85083510e667b843919f110665518049083119063208aaa902719dc5a386788d8b1db4362481190922082084cc7318e204243a78aa28e7f2ad47668ed71de217ec18e83e10df61054294873f0a35203e52682548c170fac07d8ab68607182c181480d958213c40e181b290173b3c76b45978b2e2aca404caa503322b640cb480787d22ac224cc4991551201655b849f02621aba400caa304da03da3ffc16102ca08b23fcc9f7027a274a3f9c6cf13ce118a3f8cb6b09a10be617c8aae8fdb38b41ac8e2a8183030411947eb955634d429987e99a7e35523f3c5cd1ada174c16d841d05fe17646fb85371c1a178c71185ef1c6e0c7472583e11cbe1bec73a84150cc33a2429483070a361e24330450f8a1e2a9a3f2cab5148215c23f1c85500111f8610e8232815b0404056448f9ab6123c69a8d3e8fbf2adc48e86290b211f6e5578261163e0cd2200c40115451ed653284888e1f08b4239857e8da31c3c24a447d9556159423e43678f220d9a0eecd4b0ec235320ecc1d903ba2b02092c1250da22a922a2c4a1096a2adc11989990f6902a6054854504651f563c48eda8fa702341ce47cf826e1aba3e5cab709ee122a254c4a913162ada079c0f115d603ca1cec39f163e0e72158c2b115591f1e15d82328f8b0ab411943ab90920eaa3e1c2910592166e55b859f16be166a3e0c08d073d1efe3cc8a4314611ef600187bb877208ca3dbc905046d1ed600182368b7f2aac1088ae30419071e13c81ae832b2a940ca8125824a16fc55a415d829a071c0ae47058ab615ac51641e98e0a07a455541df94ce28920ebccf719f2075c0ef82328f63105c3d4c08d0731125e34d849680f7064403d81928f4f2ab41548316820b04ec37481448207040c0828ac08f470344119479f954a1b3c4f385728c7f212c31f404d809a2aba3cbcee50bde0c741f08eef1e02146c2948415150a1bea37ec03102ca06421b3ca6706cd17862ca86128aa7092c11b44219562290c1594289956210842c54287850e33945538aa519a207141448ced1a0114de37e85e0860714dc37e830288371bf420d42fd850e154a165c67105950bd633882f484c70a1c13182fd1ad50bfe33882fe8b9b19c42e642c5850e0b123cac287051100a61318287005102d614380b485db0a1c13182ec8a2f098c14385168b87098c14382fd1ac905a6143826302d102de1438263016d0b66143826305b103ae143826301d50b8e143826305c635022e0c00b0b85149600585c0863b0c7429243e3863a0f8a18dc31d0635146e18e851a8bd314dc2f445e38a6e178a183c6fd060d0c2637e8e8f06111e4e29b8ec68f1314dc76447858cae19641424783904e1d7a3bec16d02e208b23bccab7027208423b8caf704a51d9e3968af68ecb123c68f8d288ec727844f28ac28ec3200c3ff8236849b1cec1268ac08ebf212c39088208ebb22bc458823087772ab4017862e87670ecc1dd8ac08eb72ab41a2803306291d6627c89db13ee2ada177c2eb05de08b23abc7a114d228921c0cab107da0e023a7cc730d4631c23a6cc310caa30ca149cab11c7e0ebc149420b9556159409c820a8e8b247431485788e871844118887112c11d0630886f904611cfe7808f0308ba3b94775473d84c60a1c05b842702d2155c672473b86820d0c560473586420af419d4733954e09ac09c81b68e5b1e443cc8aab03d209ac129472b9c022abc7118e250e3f14d4704871b9bd237ca1cbcab307da0e5a38ac5370dfa3b3c55a8e01155e37d47048e251c6e392c72f8e751d120c1c7648edb0e123b5c763841b1d0a39c472d8e471c6a1c4e70f8e210a6a37a43014709863a3bc436085fb07c6146c383c3e10a52105437d47058f262aa2381c59d0b2a1312380c98b09562ada37ccab5147e0c16438846280170a1c182870119c61bfc37c800a8e030b1400546ff838a333a29bcebd127a3afa143cc950a6e325464b86ff050e2aa237fc125154914de55a85bf192d0c7629b8aae84c71bfc13185ed06391bfe5528aad063a00e413146718ce22ab237ece9307f23a4237dcf5f05a91be614480b48def02c40b286ea8deb155c668402d82ca00b2379cab10c4a242c269413f827e2ada378c9a3134208da0b9c17302ea2752377ca67125e28c2283c50709ee2772353c6a70b211bb6164840707451bae022802d805a15fa370ca690d0d1b6e5348567074519d65a586748c671a7c3508ac285672ac4159862708c910865a684208b7b18cc2de46d98d3e20c433d42a7854e1b52340c231027a1b64340419b8a96066c2d746d585860a7a1fcc6d507f22ab236ac91115611b4e018857e878b0f1455346a783ce164a352c6a70d4a2b0a04ac48b09260afc04a82328d8b1da411b46c19e023c0c1f58ee31dd5074667b81d119f10e5655b812f093e0e522d6c55719ca1452149ce471cb639c213fcaa90b5a2d642d740eb84fe03ac149468384b61a0c55446bf9c3e1af66f98e088d773bdc4d18ef880f32ac403c83ad0701071667b81c519f11ae673383bf1cd11ad6334849a8d6715941648399166e0e92340c2850d01) (ReplayFast.packedGroup 6 0x16fc104822104fa03b43a440db8b3a39f45598ab713ee1a9c374813b1e12238c04086b903d23d240a0812101f63b8c4e98a2f05f22ab46f5887d1be638ac70788bd155e380471b85cf0a6a103c70485d51c3e38d44778ecf130e167c2cd829111820e8406d856300ca21d410980ed07b91d2643a83dc83eb1d2c3a486a6839f073c0fa859a91e32acc2cc4893880e2aba403cab307ba2cb23edcab3081e02ce05983dc8c8f164c55683311565164e475874d0a2a338c47181e9156e27dc353813b0dd214262ae853e866323ac205874d0a2a338c475833100922aba198caaf0e9a145467188eb11c603840f481a683cf21f4454880707b9069e04682e504f22adc064858f0b3a161407e8a2f13ee164c43e86a70c8e21942a8809d0e7615cc3ed84f110e9038613c81e9156e0a440f38aaf080e0124172889306720cc40d3850903561ba4310853f0aa22aa43b380990e760382477cf351c9a176c29b85ef063a0f8437d84150a52146c7808eef0faa215c73a8e5f1cc2394c72388a91c7d23ae0658aa318b61d3c05b474d85b2032e6188c330e9a032c55141ed9a5634fc45641c9839207b42cd48a5811a2292473c82d1c19134e31384d291cb08b4045839891c72adc55586e913ee1a9a16cc2d901d61d3c62e48e195662bdc1ee487587ca21d246fca430f221a522a9c3b9120a154a46bc5650d2a0f5455547a98aca1ea23e2c7c506d6235c11948d9859215943d848d788f60b8246ac2cf1aaa35a2464c8c1119123460498232919f01a410448cd88363b5a465c399165e0e6a464c47b0209230e4618a248a7b0a4c20d43678a7a0d9a463cab10c4e2312338c137022d0b3e33882ce859719c416542db8ce20b6a2e5c6710b950a36338828c918b2ac4521846491872db4517447d88fa078c55545538aa608ca224c44915592166554862710b1200604688008fcf19c469785c51a860a340fb87e691830e8c02f83988ab315642b38a2c917b383c39548bb8ca6209c41046c792521b1a459ce471cc2177c29b85ef063a0f8437d84150a52146c7808eef0faa215c73a860f0a62394a0fbcd59091e14cc0fb47018d7205ac001847a895312a438082328ec31d84554478799ee1e1c67c48ad9aae347c2fe45459dee3be44cd854488b7116c092c1251551187e554861f0f3a152a455caab04da01b6107806d0411229e037857c90ef1f8c2a546a9956223c443b459f8fbe18a436f86a90b3d229613682089147018410747cb956e04e43e548a1810203d2130caaf06762b74130489f8f361e7411847ef8d921fbc3b48582913b2abc28180490add1bbe3c886ee8973142c25c89da8a8721f451244e78932150c51644498892139c55a89e7154919c66bb87e31ae902d633880b5113633b205ac0b51a09226e67b8cf919ca2c3c67148999c5a21f471545459dee151477c450b8a162aba44bcaa91482152a44acaa90f32290c3138125104e152a28ec4990a3a28b2012c03d004a06621c1c9251569029e05280a70705197606880b90705196e32d865d0461224e5578049081e15ba0dfc1c3037e2b02448c9dd16ca274a13fcaa914861e4413f40279546102c013488f956e04fc28182c916761232446caad07d20abc14048599552290c41a879b10b1222e39b87390a9522267808e5f1dde39d442b87d4910f33442908aa51a02340c0e28ce30a2922162c48883856e2ab21b3c19b046d07be000811303de1a441b38aaa91032a9c09e84468c572a0c42486530c5521fe541825d1092194c41048439ce239cc2988e530c0d013655287690d9615d2025c04d00962a8a2c9cab70dd227dc2c9469f9546210c34f82d090fb0d8c559487790e60a2243ac3ef158121be51f87888ccb279c33245c9949209422e2c5c90b8a352c6a68d431a6e2c5469a486d956a2904231484b8022005c15182c1080e0e623c4ca2716de28ba2f4c65b0cba0a122f1caa318b61d340754197956a117c0cb8191009e11ea184c3090bd10bd618485e2859f0b3c17a42c5858a3412338c0b51a0d17a63c485e885ff1e2476e429785fe19c414b8dfc90770bfc6fc482d85fe37da183ce8b060d208e066882c8a17141455b89f70a162a9a32ac0cb0caa2a8a282c505155d1f8e41d8aa88cbf032c32f8aa28e8728fc3a14095812a2ada198caaf156e25f44bc89ff05220cc23c1c11f104512ce259884a815b008405647458e8a2ad23a0c74115691de6329878285e3101c55942a785e20d4c15346eb93f61f8a2f0c59d0bc115a65348aab14ca15a43bc4683815e1baa2b9cab3080e0b941ee425f84b6097c3418572865f0cbc55a46d18bee1b422a2c4b70a8900b605d802c87b70794066836107b513be215835d058e13ba317c62f155921ae1588a9d10ed148617e852090d30d2c376486790e22342432c13b0dd2084c1368aaa89bb299451744d989ba13645604863948628aa430ca69145510fe21e843f0459217e3cc8a2690bb0524118485b94d229941958ab690b31b0c2a5463d908e1e8431e45139552189c41a851290af3a24183436d92760db20c2caa713ee0612411c8231569214e0b8884f808e15fa425c231027a1b8c3c686c69083249451f8a2e905f22a452187910dc120b6067822c905317b418748238c521b342d0481f954a179c3cf46c78d8e15ea40ec92f0e05206e39d831684ab)))) (q (q (ReplayFast.packedGroup 6 0xecc1904923880e2aba490ce671cd21ae42a9491f9dc62adc55a8ecd08ba24420d3ca3f034d24666fa8e088aa7242c2a94917929e231c554459b86962382106c59b0419244e70f87071c8d1fb638987068913380455b8f351dc63c2455a8ecd091211745338d3703da35a4167883b1c1a173c395868f0bae244438387130596347c3f6416395461a6c0b182d08eef0ce402a839a8cc32abc15d833f067110562ec882d0a6e38342f78e23063a1a3c1f08e4b05be397c16a8e750cc21052124ccf719f2075c12487768dfb1bf455249119ca6393447949039cb61e4a265c3a3073e0aec26548fd9ad20b3a47dc4271a5634fa3d1c3a311821e8a47ccaad006a0d1418948f5811a22aa479ce5f0bbe183c29b88570bde1f54478ceef1e020f8e28d83e2821f043c56040f181e22ab214fc2c1053d16d655682e50b6923be460832091c71afc38340f1862e2b6418a40c3818602240784843896a12dc119474b9c92396c421874b1ce11bbe52186ee801f00bc00740f3811a03ca466c5351bd11efe4978a8314ca1efa302c6030c0922ce55683f1061d217e521885e8a232aa452885109133352c2308d4c9127295c51746b5954a0fcc35a487b914a2aaa315c7a10c5515ee371857a90cb18cc2db481b954a1c444f3804c8ff71fec56148078d9e1fc224dcaa50eda17ac24d47bd99c61ef455347ed8bfa180235fce01155e2ab46f585350d7d1b1e38e86e30d8d1ef628b87bc86370c6c1f147e988c208ca3f3c6b904661f6e73383b91cd11ef621386f501951c4e7008aaf1bea3824389461d9cce39a435c87bd02d516f630e85bc8e8b2ad408f81270d9a1d120f9cab510e607ca3e5c56b0aba12223bfc87108c91dde3bb877f046d156e2b5855b145d1e5e6a58d548f1f125c33b46ab88161aaa212c4250ced1d963c88a670d0d139604784e4807700ac01d47559cce0ed473447538f1e16f22bfcaad006215fc19483128e970ebc71e45298a5210522fcc56509a62ada21bc4371165073e44c84370fcd032e0e780cb0bf11cfe21b873e8e9310dc3cb4709886e1c2238ac43711321c5239ec1cf01961cf2302c8990c09098e06581cf04c5175e44c85d6883b226420e4029819600a2176c0cb039e0bb228bc0cb0a2d170e06581cf0b8505a606581cf02d103ae06580ea884f073c21342e3839e032c17145c1839e1702005c1cf0016346c69943e1886e0f8220ac43708291c1e44c8e348df7073c68c46a7839e345a347c8991c6d069e4a78464833b2ab40d3831681d303a40ce403b807615fa0d3c3f9034d16d643a881a88b700c4007442587f20c3a201c11d084906762d785b50932116a094c1290849061e55b86df030e100c0ce84d0830f061c0d0840287c710dc1f187068c8f12a412486f08bff001c56045ed8892064a2eac4a90919168e2b287ca8b3f17fc167459b8276111a0c8caa5006e06422b6c92f0ad9164e520885e83232a9408e80c189c2064202ac06300aa03022b1c3210c5d0466095811908490c3655684e1061910de21b8563156e3d1c5378f48886f10dc55545639e8e159c7a44525839e3464292448f9a8a123a284c13b0ace25cc35744d3950624bc51644618fea088c555415f8e4a057c55342d98bce1a3a0e7cd0d03d2343a0e4caab1a6e350c3b240b7816e2ab2070ce71119902de070887d156602dc55885411126073c0e488e1056e134c55441f58196178c0908c4705b1048655983f10fb5038605b81cf03920a2205bcab30fda0d2c23080b707d22ab205bcab31126142473e80e11c2e073c73488e303d234340e48f490282048455b80fb1dc6201c1ee8f0905f227dc2ce87f913a62244353887b0b4607d439087250ea62a9466886e90b362abc67c8d6119c61e5469b86290ae6165467682c51d9e37a479a8d011a3222d44578d170a4a394c71f8d2f0b8a350c14687650b9a35b416d882d0ba210742ec85370bde0c741f086fb082a14a428d8f011dde1f5442b8e751cbe392c71b8e231c1e37cc1678d6903da158c05b85e3188e09b412d87708a131e74554446195662bda22cc59d0b2a28ba1a8c7d51ddd03b655487ad01d90cc6017846083e72ad44c38570839b180416540398bda00e4552407181160d4403841a7807219ca037c06f012e1882070c1cd03e6166a06dc2af08b102de3ca80b511c607a46868d190a4a34bc2e2828d1a861d946b682db052e036c1678d69019607a46868005156602dc0708aa5156607a46868557084e069c0f48d0d0aae164c21340b798ba167c0658c5d15461d344718ab7000a145405b8ce318e631c4084810b046604b42ea8ab70dd214241988aac8bab27dc353459f884e155c55281d7021217e2284c74d0a2a338c47181e90a11158e0fa8cf9084e145467187550ea61a9a13ecd4b043e35320d3c3311559038606581e91a1a158c55988e30e9a07a4686800501c22adc4fb86a711c607a404081e110c903860eb84270a2a338c13e8aad155e03842078049034d158e62d874f0bf10e8605f815904b61cb213ec74d0a2a338c55b89f70d4e1ba409d88e303d214220f0c22301db347c6a68d290fd1036e06581e91a1a001441d8647084e33dc67c8557161e2a9467181d703c2076c084816918ba316c0fa88f11566036c5598ab713ee1a9c374813b11c607a45568541156602042ae840b06be) (q (ReplayFast.packedGroup 6 0x39c5528aaf0a0213b44988503154e2ab41728407059234dc2b28479090e25ac45285e3110e1a9c6948d3f1aaa35a416786bf0e0e026c27084ef12be19c436a409b955a2abc29a8cd10f2a02d429286fb1a5a17141468deb0b9a38042e98d371a8635646b682db105a3834711868f0bae39347298e5f0bbe183c42b83090b3a2a942858f091d9a1f5439f841b0e96181416586010bfa026c2248957079e1f940d2813c81cf039c5568aa5110e0dd468085e3056e33dc67c808d115603c40ed89290735039e77286a7096a3b3455682e50a0213b42b28e4d122210dc77b8e3d08e2039c43444b59a521c1c69f88d50d7d11be20382c9155a159427084ef12be19c44a488e488b724945598aa90f220e821d4ccf719f2075c0ed83b1076e14e2140c49709c619e2124cd6115522aac2998cd10f2a02d437d8d1f1a5a34d46a18d591ada0b6c6f5882d155a0ea429285c5051a0a5c0f0879104923cd406a8e53154a3c2422d8ab30bc20d2c1e883c9156a3b3c73e8e3d07d61384222895d0502311c3f3874d110e1a9c69487eb1ad20b3c6f988bd1c1e1a3c2e785d71c9611ba22dc0d515522aac3c88ab30bc20ea45528aad156a13842228af71486237c313845b155d11be2ec8e5f08dd116e55682c9080e1bb4172857311f223041b587ba88af0b2447743a995522aac3c8893d15660e821d3c7ff155a10b42708637104615fa0f0cab30b290016213800503c2075a1bac8871a02178c3468697011a232c22b846881cf039c1328aad06ea0ea41d380f1068a133a087c0c508b50436638810d021d1226541885e874316742ca8a43144d09265218764843f24dc55141ab8a6634da07dcef71df203ec25b84b509f9069e31d8199024a118a079c0f31545035606a8ab315522a0c55b892f0b2a217a076cd4b1a9a087c3f440d59566167473e859715562aa45218ab7125e0e84517856b144e07a479a8deb19a21e5405a85250df6347c69685c51ac20a342e68e01155a2abc29a85d3154a2acc07684e105ca2574623874d110e1a9c0e48d6d05b620b47068e230d1e175c69b8d291a7e101c7718e531e12026c2fe88ad01aa35a415b82cf11c203c435f834b12ea1c1c71e86011c9a0b2c72f86050a8a177c307874b08ba23c206aca43156e24bc517856b1e6a189c2858f090bfa22b46b482cf01aa39f45568aaf05ca06ac1a583c91c7a069c078854512ea07320d5ce7d155a138455782e511f2101c12488e10c020fa41658e3d034e151206ac3cf1cfa290c55b892f145e15ac5138f35155a2abc172850b1e1212241a583c91c7a231c07881a512ea227c300814f0596276c48b8544813716140718aa5155a0b944ae8c470e9a23e42038aab19a21ddc0f9808d04da2294455820f0356338c28a842719ee035404d85b501be08843e3839a891339f455684e1155e0b9431388f9080e2adc4978a431e120924470860107d20b2c71e88c70a8a06940d3889f029e276a1d0cab30b2909265568d4b1a9a25d4389821f01e208cc265837512e503b655980ed0b3907ce6238cd1154a2a8c62d874f019503b62cb8aab156e2ad43e58ab31bd633443ca80b50a4a1bec68f8d2d0b8a358414685cd125e2aa45218d371a862ab4552850b1e122abc17280ed15661652076cf35144e07a473e80ed07e2096c4ae83a101e211244ab8aa719c60cfc4ba81f302be33b41248d590ee234046b6826d0d4e0b6c2f18715091103b60f48deb19a21e5405a85250df634b42e28d61051a17347008aad155e14d42e98d3715562adc623874d110e1a9c0e48d291ada34fc16d882d1c1a388c34785d7123e1c1c35f82cf1ad222b40768777065e25c428a88eb19c606ac45240b3881602ca3e0c40b0f8124c655682e5043610ec4ba893091e3215c20d830905fe17bc478497780620c4a4b8cd371aaa22b44b881dc8447352c6a681dd0446087c29549759a963534111821f064125ce1dc85888ddf0bfc7774597956e2aa43778a430eca165a302cdeb155a2abc70085350c0925c634b842692df266c4a6496d929608ca4b4c77b0b511dde6688aa5154e33940e2871481832a9412d80c0812315945578805154602342058565155e0b2442588e5018e011417b87770121259e7048942926b102c49a47499cce39a41dac3b5077a2b02060caa5006e0302341c5e30e9a1a0c62346f785ee1bda1eac93907aa16f4142446f9cea14dc42b87d50e9111b6237846d093e1e8a134c26904a51bf655284e10df925966b682da92c33bdc2548ef892bf05940b088e48aa70efc2a9495d955a00dc459495b9a021a9a4acc9d716fe274a4abc44909c20e0c4ed4955880e2aba4a9c1610ce1239615188e48f4f0cfc3d3486f924a21ba21bcecd1ca6397c2ef8537156a391c3078e5b10ae3b3421b87d51dee3be435d873f0956253630e87929297020c1df839a8dab1b544a4c0cf0afd1b5616482a30daa23924a3c52d19f11eee3dd8884928b074c39d49439c3e1c1a49fca430f3a289a49bc27905691c5628a84268e270174032839c8aff2ab4174857e85f30be455941d99cce39a43f383bd076a0762170c33f05c11516767872b0d1e392c7298e5f0bbe14dc7718ab70e261c543838e671cd21ae4488890b0a8924d604483989087210c77c4933884e34aa498c87501e124b64a7894b08c924ae21385fc9253) (ReplayFast.packedGroup 6 0x5ee3a6817a8137026c14f8503155d0a7e5598ab715562aa43c8845e84c7388c28041ed8fc60d9a0d1c1cd0a662aa20bdc52112b5046631d819510ed026e04d8aab0f222aa2071c5991565026e5598aab01362adc22f409b81361654559409b954e2aac0d188470a0a026c668879519c633b469a80b500162a9479a88b110fa22bc559817b155a2abc27a853505ca101c0fa8a830a2a255c12384c90ae6076c69783ef1c7a350c2e281f7048a15fc6f588f90a4a0e9c27a8aab0f422a9c42388a910fa2acc20382df1dca2a0c78484ed1642038c45888af02f6394c73e8d35023224f423a84670eb21c0c376893511823bdc53183a90c6e380455a8ecd13c2279410284270ba607b420e82db0829046627a8aa70482091454188a91566101c59088b1115e05ec43e8505053e098c4548ab3080e22bc43e88b116f224944ac85590e0624d4116824302321d743d1814b0a122202131c26315690e9e55185b51551081673483bd0409098e44a82628347068c5558791155107ce1f885728347068c5598594839f2ab417489768347068c7668ab5013622a473e8ab3115e21f44588b791e6a35842828cd10f2a338c6768aa71a6a2aac05a800b154a2ab46f5859915ee16142ce8f09027a249422f83c10a8215647728c470e9a14542648d2f1a8617140fb83e112ca20b40f98deb1ac233443ca8ce319da311c3a6851509922aac69a80b51a5e350c0fb8965105a002c2e283e115662ab42a082cb1e12394c73e8aa50816076c71e8aaf164214d447c86ed118217444b083a9083a109c0f68e0111fa38346f9872b039d07ce4aa81f303b607b471e88fd155e37cc29a88bd07be17442688501086d073e1ef85968347026c4548e531cfa2acc457887d11623cd46b0850519a21e546718ced154e34d455580b500162a941f581a31d9e120409e8f09039e11dc23c8475085610b47728823155a37ac2ce83c10a82311c3a68515099234bc6a185c5155e38040fb83e1078e0e9c29a89650ba6076c49a882d1c7a07cc706841d03da388c47e846d0b2d073e2408f0903463b3c1f5809b1152394c73e8ab310fa3cd46b08cd10f2a338c6768d35155602d45528af70b3a2ab46f584e1088a117c7728aaf078e0b9429a88f903b607d43f38e3d0a2a132470081ce88db37cc1ef445f94ce20720d1c09b156622bc43e88b1115214145538aab154a068c49e8477167a11d409e859d0e0625644ed8a6314b627944f089510af61d740ae823b02962abc31b83c7126a0e64551808f10a2117a0d1c09b15662de45558aa50b322bdc2ce89250e0615645318a5b1552249428288b1154e22bc09e8aad13b6253c4f089e512b20be416588a9156621f42578627096605740a58149155e0f1c590857311f2076c1fc847f1192136c0d185a688bf18cc168409b8ad6026c555882f15510f7e5578e010a6a259a04dc48101350b7e24283df09061a1216ac2df05a9098e236845e821b043463941ab8b3e06ac131430785260c1a2f1c83b1c19177e0038ac2800b00143cb45d78fd623f22e6c7730eea2b0a2e5c0eb0a29170e71184d08b6b1e2c45d45a381a20aec1cd459789fa23ca2c1ce611ce9001669b8aab12e2001445643c7955a0b9419283c701e115ae2ca8ab28acf251c67b43e385fe1cfc77783eb1e0217ec1f145458d9a160a29cc82b0c550a5e2e58296851b0a3414b45258b9617321f0c28d0b990b7e1f082de8a031a3c2eb44fd8d1e3932268c68f1c950b1616286fa816b02d437d42db9ade0b6a264cd030d4d131e2b38ab714de15ac55541cf8016073a048c091156d07be08881ee8977227c34040c381862a8a25cc5a3156d12de0938782896b0eb42b2834b080e021416483a4815b007c056412182422aca12ac83904a912c62ca8ab2895f1e3436340af8c361d4a007c0af001d0b2e22484b8854f10ac15342938e960a4a087c165021d0a1e14382ca890f1b9c1d5caab0c720eaa238c90f101d056e0ad8157045911be2e182ca82430b940908b3488c312c4257823288b7210c77b4255921e0952214c84707ab1e2c41043cf84120174108419d833a0c4a124c24903d90b3e4868ac284c7098c16743c1955a15044ab895c85bb1b9426342d79a96353426487fa8573109c29142879a3e170a10ac44909c212e448d8ab484170be447042058eaa17fc1e0419b850e1a9a0afc4070d6503a644386a681ab3884383409b81362a0c556809b01aa0f3c5548489124a24f45528ab509c211143cc8a430d0e24bc49c869506da189c4138785112a03a42a5819b051e0ae410286d70976057c41082d7042a29c20afcaa50e42057c12e8aa70c2a0b74119808f0fa21184555826b04150f3e559859486eb0a1424442b7927a10a42444191954a096c0b08190849306ac6aa422587aa1e2204dc0d5155a2a941248ab301362ad427784e1044a07940f186910ffe208c2bf8aae844b035455282491566026c55a846f155d078611284d083b72acc1a580e787d20f7204dc45b124a39f45598aa90c4e039c0f4879d0135039e5598aa90741026e55280d504922abc2378aad0a6a33443ca80b50a4a1bec68f8d2d0b8a35841468deb0b9a38042e98d371a86140427689311ab235b416d882d1c1a388c34785d70a06338c6768aa705ca101c16481e1124a15945548a431e6a3c2422c85850b3a))) (q (ReplayFast.packedGroup 6 0x9f423b414f8292053c2bb46a78d4e17f202ecaab010a0174107464b837a2a9a30dcaa70c362aaa31ac4c70c69190669b8d3e8b9f173c7008e0c8a2b1d3428a44b38cb2195c25940ff81fe020c07e41c7954e04e40e34005800a23f22c0cced12b50aa647a8aaa804701dc2c04021955e0084011864a803b008c00e82a8841b1904106426f84ca09bc56046cd9546102c40045b38b661f5c2d341a1956a1b340d087fd0fee1d8c2bc45878eda161a347cd431ab10e7e422885515850cce36e87ee80bb0174032839e85cf2abc19c83330a160b9a326ccf719f21dec3c08ac2890b101c242464b880e14721e9c9e707a50aa61b582a905c118d6533887a85cf0be417389588c230d2c1af836315622a0c437457b898e157451641bd825a06f40db4547808207040dd42c3955e0b0c44e41af954e140c0d74477955e0c8428184770e55024e04981b68a5b1b3c3a341ab9a3e06aa295c64b1545147655782e50d1d13de263851c899b197431041dd84fa14ac0ee4315889213344ed404f809e0c52212c93b050a0f2c31a42c787fa0a120dccaad07ee00dc2a341b38cf61092094caa7038206ca028c92f09b90096012838900ae014208dc11b0251064e67c8cf71a96353444c88030a5905be326857a815322640dc4095954e2adc09c84f7058e02140b7809480632a9455680310dce02a40c94513811609da071c0e3115e22c449286110cca286c2894611915e2acc43e82f90a26227c0a68149155e2ab420388e107e20fe432441b98a660774555800304fa08ca05dcaa70bea1db41a4402f817600bc30841b7954e06dc56f81b88e971e84408473f8e2224bc4fb89da8a3f1c441bf8ab28867249428f42838866000c141473d9566102c0ed45af9552290c31385ae8e6b1974097823281e709b4079434f869e289a2cbc8af0b2d147e52082f68933126428f8a2c8e672ad436789e70c591cae39a82328e2b299426e8b6d14491c4e49284fa8e131594472470784f201240dd467b8cf600e601c8aac8d4f1d3435340cb8e7a032c552456f859215ba37dc88311c11ba644282b1061d1b9e552803100f50b161628cf7016a1e546688ccf161a33e214fc7a1053d040e0818aa6835706ac55442498f4221fa0b4c169049118460088610812f2adc55581310b7e025c357463b82d218ea0ccc79903311a163428ab48b5b29942d64485890a2aba2dac8490b69135626a89568dcb22a43df46d78a16280217bca2d16f6289a05ec2f7017911c641e847085070a0c73346818d02109a1e0c3c101d110be55683e90c310456088811514ca10ba00cc01d003202e236ac023003e02e22b7c56507350b3655381590e65036e24c8a43059a2ac459d80da80870cec021856e804f2a8c04680268d8f2ab401a86c68b2724942c942059cce278410246cb80d6233a229caa90d9e227c41a8896889b114c22688288d8f0d1431746bf8d7e2aba13dc6cb04f51afe22b82c906751ace28589da8d4f1ef4245468f8642128a32ec1b7007a2342251caaf06722b7c19d419995061de2028c05103310c6e77e8f3506350a0e73486b9050506ce02081b288cf2a9441a879e814f1974053849086fb2ac41f6807706f910c6559840f08cd040e21881b70082128a01ec1b7007a06ba080c101043a040a0d8cb070361185655785030092185444e4427884e03a2342c6cf148215e21f1cf3507c60bfc22f880b0e110dce49e892f06e511ae557841108d62b7c19c468192b6155c074448b99c62a9c5528ccf0aae1c521b9c8a7091502561b981b7007a02522cfcab70b3e08ca31dc24911f918ae739841a8c3704b40db80930c410986555808d0c81067619b819c843308cc19082bd04c102b6056821904422b0214ac83f109a0a5230acb25066518463be884e884f0bf45538ce519da109a0fbcd29039235140fb460182761ba410445ff955220d440344b985461ea221ec407059223021c1c2e515590b8e3d1847b07061562124c74d05fa33b44ad8d2b05c6092455442c7956e0b1c21e84b88bf7279c4ea45df9dee3be435d84ab0c391746771896b1dc916de48083b51212177a237c2051ccd075e151893483570bb40d541d19a6e11ba05cccf719f2075c5528557154e074405c453f955604b429f41df8f42077a2d6ca67098e2aac04684bc86ab16142c78ac085a70d542a1417785a605da1f1cee507c62ada01fc0190036007401f459f88f60af42be4597947e165a13bcaab027209da2cbc611144d0f5642483d48aff247455b456b944e28bc0f485688a1302241044485867e121213acab513ce246c13a4505883a1762238c9ed08e113d615e833f0679128e0968232890f0af42464275956a1b2c4c484d684cf099c13a448585760cea241c8710fe505460a886468903101c024808d04f2031c07e44798f32290c1b341cb8f42218205cc1cb0465029605c80a488ef010419a4475956a118e4f3892508c511b625384a315810296052848c88cf031c1ee44618f32218a22fc8a90f6910de10b873a84a308cc1908041067905de1288ac282df05dc0b744278782105637f895a874f2a8c0248279074d0f1e2f385b6878314844ad85ad09910ea655180ff11410e9e551841701e505be0b7822c86cf28ac5c18a26821b355416d410b98e631c4085810908c2043216fcaab14da121a14fc8b110fd) (q (ReplayFast.packedGroup 6 0x28fc02981e90bc1014e1b1835f0c8a16743c4402b80a600ac1a58ab106c60e84554405383d219143c88aa88057140c49e892f072a00ac447804904e6105c064839101fa0e4c2af893d125e140c1ae83610efa0b240dd849101b2027c029847b020e1612015c50305920d840248417026a00ac041c693067900ae2ce813505460d74063869310a600ac139823b06be0d8c09c8aab0a060b24024841701060d2c5588a431551020e3c4893d050a24e449787a511ae167c37080830736015407e42fd85fa256c264889b0a29157668f8aa911aa0ddc2998d371255046655284e1023100ce019862e8507106c1418e70890b2a8c62d874f0a2d076e20382e503b50ede49586ff06a50ec655782e5090906fe30b83b1076e06fa2a5cab114a2162a223c049088d149e2aa86c48a4b0dc40e445238a2a24aa290caa90c4e29442ff41fb83f62ada075c0eb12b6132444d85ca8143028467684c90aee33442e5417b954a333c2ab817a89af0ce44998cd10aae135c66740b18b8202c20cdc00b06e217140ef819a8a03002c1b885c50392066a014c0a10051134671284d089fb389427e44f99c4a1402245ce2309f9109e41d85ce879720ec70743c1905a173a16dcd5705b50dde6ab88fc858b0b1469740b5816a34b21b8c0b51a5d002e05a800a8197032c2914353819617f219cc0cb1a550bf63a68520842b1d3417e40eb81d614820d5c127042905be44f816e82d313e43ac409582d206aa045c08b01290cde3958aae866b1cd4553429f915e0a7a150cb03155e0a8409a869285d31ffc33840db81b62ad216cc55d05b10a3e385837084c31e9c55641138226165a079c0f3154500be174802e82af131c130411782ae045a146c8b10b79007615d801c84fb047c3a942158d8a1b243a341fd8eba0e820fac59d156500466f5801083ab2a0c2c941c7955e0b9415040b18b8a02c20d8c87d03e5066e4b2828c8163149c14640af927a249414740a181d60bf2008caa9155e2acc1f880b1048e00443ca80b503fa028400880b10f2a02d410a83c103aa34bc2928d1f03ed028655380af15660b9412383c1033603ac0fa8c5d18b621f42078245150614e455581c7014102be0ea8d2f0a4a123c0ef81c91a560cd4541879915660b9407581f518ba21f40d885b5015e09f219ac777043e1c5c54185b484fb24e412e421581d6066462e41fd8b2a2aca0fdc139111d077e5558d350a661a3a0eec89900321e1c0ee412185560cda058c0110f2a02d40584011955e00441728ab28023334400882fd016a002c09085771a5e17142928d1f03ed07560058d2f0b89048600882fd016a002c0fd8ab302422a0c6688717199e0564557824700220bf405a800b04b6109c0ea85951552347c412872d1a5a171429281df07e22a0c01b8aaf12ea07f4024840f04fa0cd455b8215062107f60cc8aa283bf35646a18d3708521e140ef41fb9a5e17142928d1f03ed077e55983f1036207ca0ecc3cb0ead06c6541887d0a8606c43458ab3098e15cc308888f1569075600882fd016a2aac69a81d90a4a07542998aa883ab35646a18d1f1a5906c6541892f03bd048600882fd016a002c6b083e10b8a347c69640b19ac2122c1f04011955e03ac62d80b118ba333c6688ab303ea0484207859d10fa004467282c500162aa468f8d2d0b8a0f846b08539155606c4050cab708f2076c558401195662abc0758c5b03ea04842a58c5d199e096c5548aaf081e02c400881991ac20f8424582c519c601241bb8d1f0b82028429985c71a6a1a440fe81fb06a6075442540a1955634dc34885c7014225d419c448b8016122c2e2454b999e00440b08ab3054607d20eac82f156105be142816e80230ba4008879505fa333c0b28682802300341748011005e338c2928ab30a9633b40ea81650d061a046978d1f03ed075600682e900220f840178aa71ac21494559854b154a07542bb870d01d634bc0fb81c918ba34842da859c81d31c342ca8375050a0dc43ae40119566152c00582e9001a1714697857f0bf20ba42bf854b001617146978011001a02f42bb87ff01d117e6552802f0aed15fe008800d0f2a0bf466787ff0d05152e05a82c50f2a1d84671448b9a3e34b20eccd351556002c2e385c50a66348469641d585fa02d4005800d199e0f0469785c50a4a123c017848b1a55074e0ec81d303aa1d22176c57b0aca15fa16cc4c70bf1045e09a811683470bb40d141d1955220d4313864905b2152a0d1c1a303a115264f1854883e707cc559421f9546012410f45a980ba08ca055c2bb01560e6a03ac07500fe0d5c0f2881887532a8c058826d075109e641985a883632a9c2818139038e09e402481b089af0714553418d831a067c26b40639546023420b80f500c615ba0b7c2310d8605ba06ac0d51c02180a0e3caa70092140c0e34761817a333a3acc9d505f20a822dec7a50b7903a6552868301d1051655b8131093e0512338c6910ce208b233ac6750cf11b8e285804b05410dc637183708eab0be41ee475382861d822a6ce67120239a2230c8a908c1041e04183b301fa0e6c083854d15811b9e7008aaf0b9e174c466882c8dbb0b9455642a1955e101c1504509898e29a428442c3955e103c1614577954e338c2ab85808a4f07dc4b241bd954e05640de4477898e149c5124189833e06242d3427d9132) (ReplayFast.packedGroup 6 0x2c2e241559e6a0c7208bcf350a5104564068aa68077131c01d4113828606aa045cae90115039e0738ab281b70b9427a40d99482036a010c021155d032e2fc8aa28167173c55140a784422aaa041c05f019500be0888112801b0034017407783f62aba02fc2fd0671008e557801500461b9455880828047008c1718ab502b62aba011c2eb15061e6400a8aab14d202cc42486390b56008c269892f097e045416f87b3116e09741524023802a2acc1758aab016629a43cc8639109216ac011882f156229a4541879906b20b4c06c81cb0bd21ca43d9874a80471fd41d5813b105e2a0c1718ab5155e091c11c82450482008c55580b30a722a92011cab1156e0a9c28183ed017a05542a38117045a01dc011838100be08cc15680a706d224f417b40d9905e2ac45348a830f320d6416981cb0bd21ee421240b395662a8c00a82eb155620bc55883ed069602cc06c8aae85d72acc05f8aaf15660d7c0f98aac805300a44ad42e3802a106c559859485b710742ed42d989c20e92152c65b07a90a7e21586370d221422073c2e501cd005600a8ab30b3104fe09a813e83a324d41164057842a33b420a851700ae13420dfc437064106de1648708825b394c09640a99cce39a43ed81cd120a02a20a8c1bf036d04b630780931cbd034672985dd0bb2397c1d78e3d035d024e1c984fc80cf0bac152401595061e6400a8aaf00ce2a94412871715660544497812d00ce2a945598aaf002a209438b815101b2024c0688083156104b655a8a4107a61b3c4f3857912c6134c2ca40d1950624bc2038799148606ec2ca824710be0b6c10f83dd115e194c44181d08127034454180d9080e20943cc83a7012616543af855d053e2ac2049c26b155a00842ca855d0c0604b41208245012618820a8c407154a2adc0ad85610a060b2409c8565156a24f42468a4107061b3c4f3804302a215e2124c085075a0e72033caaf1566019c1a58407155a0b941f488e081870e3c2514067955a2a0c3cc8015155e0924171882702b2194c13581990c962ac43138ab30376101c0618a4305b20b941cb802111c2220c12086770786017435180390642019c119439795662abc1728a8304922ac40dd840707e22382152c03709c20a94459402185760082171c247043d092600a87991562290c16c8aaf15062adc0ad8503059204e455a848d049206640ac826b007a143c559840704e610f417142499546092455941db83b62ab214fc65f072d09ce1af83630c2509262b282c900561ec20ddc35f06c611e2059c0b3156500565558aaf002a034654180c31562020e12384811559005655b8015155614e45518417155900565578aab150600540618ab1048e12045564015802a2abc1238481155900565598827155e2aac5588083127200541468248802b2a0c41387850c2a2a9455b8aa3009209cc00a40839562290c5558aaf1566101c55b82c90a062a943cc8a830bda17542ac86db118205640418ab1104e1e64541884911760a7c39484e481072a8c024827301a20b24281812f026a101c5518419009224d402a808281a306ec24680d10c2d18563908428869f0d641a745ed86be0d8c3c441a78bda069a308cdf507bd13965218799150608e42ca824106ea089427282768c072ac41f6834b00f214fa2aeca83017e11e443e81f3155910ce55b82bf093a123213ecd4d04fa352a20dc7990865105620a82fc85270a4c20d430d955a00dc1fb82af03722c9418642b9857215722b6c0d51c8d10ce541843281eb34dc07a405786721bfc4994033955a0b941a28032809f015c02742798fee09e2268cd3f03b910161ab82e883b30a140ec41ff83fe1b5a0fdc5e309a1077646a81dd0ab906be6f9840481eb24cc07a415b956e15940fd40c3896215b200acaa30816030c0d7801502b510161e5840485b722c423c42a19a6e34fc555810d05b6077468f892a835f2abc15081ae882f2abc16484170c2917fe1728aae8bfb22bc51f886682c707ac0b182368bf302842e745d5898a12c22e7cce3154e316c623874f0a2e027a2e0caa91a3e1e4469486408b7b35343d68aa885070a0c76b44d18b861c7c26840f59a7e1572040caa31556020407a43a5855e0c621acc35915650dae1b5834b0749019e0e0804100cd10661238418888f012c22340f5914603d22dccaab0642088439d459f8d562a8a2cbc90d0b11164e0e681dd050d11961fc83e908c915fe6fa82f28abf0d4c49581090acd13d62818049081e13d204fcaa318b616e404f42939ca60a4a2a8caad0a6a2aba27cc39309f114fe5568233064200ca248cab7093e1242264c2fd0aee3342019c3f100651246098848c8903076c55940a199c60282202c4d1072738047044391805e08b215acaa3008a0ad2090caad067e048219ecaad0e760c4a110c0850aa2088410742c39566166204fc9330dea0ce200bcaaf0682101419d4015955e005c00a8693058500ee4b585d480570d7c1b1802b156e24bc04f859d00762aa40f4879111862aac099863480770d7c0158ab7013e07a41ae83610efa2ab415183d1019200ec2ce892f06c6012420b8aa90f22230c55584c702ae120429f80610cc208ca083c2ab01e103661728aac818f2a0c2b6409f80562adc1af892f06962ac41b1859d144e290c554405380720f0a015c34b15620d8c0158ab5124a))))) (q (q (q (ReplayFast.packedGroup 6 0x97c009816c84bf101c0dbc4ef036d096645484dc84a311943634249915214c40288ee5045739f429a848b0672391c2408e3c844f00e43174207860e0c72085cecf042a02d408881f712ca02c46948d3f11aa109c20e8e0100ee07ec29b8ab50cfa215c1a885f3040e055476b82d50f26045c72d851b1c8e3c0408587ec806b0d1401a42078be61b041c142038dc616c200ec093003a18341ac4201881e0b2425c41ff90fa22a446c41db946a224a0a0cce3154e311c5528cd10a2a050201ac03505b107266238484835b098c27c85350e35033606680cf02d9042e77b84eb039a042c353419f9c7a10720a0c92b0dea050207dc45f1dca14c43c983e30dde3b342f982830705008e7718ecf06a22adc55a892101f61e4c7808ed71d9e2ad455b8ee301f6008a0c6c9250295009e551826d0192009a0b6c4ef05d10506623892b0d1a0d4c2af814109fd059e76c82ac803f006c00f896082a70b7c17f414b93ce1c444ed4135854a17cc22e8ee482370fac40a4111842a132205ec11b046501a6534811080770b140e4400d801a2aca011ceeb00750036011806904d6003412d8159017e1dc40f18aaf017a0a8c0f98aac822322a45154069874e2aac0348a6702222ad438981f4822301a44978aab03ea01e45588aaf061a0032034caaf155601a40a58aaf156e04444478135001a2acc05e82a3017e07cc556414b956a249455980bf082a2ab2088cab7155601a45218aaf0f221a5443e8ab3017e07cc556406b9dd60b5478182e280d32abc5588ab3017e1204556403b854a0c6a010c19105dd007672983af070100360fa8aaf0296044401d801d00422ab45598407017e0e9c49e807904d600340f982a306c616142c7806b00d2230c31084c70d960f3c1c784a3073a14720a5c03b003a008449e8aab00f207d2088cab3155e0b9455640798f22299c2ea403b95622abc55980bf03b50076010893d154a0e9c55b81f5155e007455a86cf1482279c2bc862d08ea0ac401d8aad01c60c14461886f06da24fc51384c704062aac138823103d209ac09c83cf00f20be40a78ab3031a08041f885990eb6276c2548751040e26941cb81fe80f3007455a81f500760e9c55280e31482008449e8a2713ce1b3c18281ac807700741d38ab514822a9436784750562008449e89e70af22adc557850303ea2ac403c8139155a0fdc08882f90eb600ec00e8ab514822a94367847513ce008449e862d022206944358879083e0bec17c8aaf155a0034558857903ea1e7444f8271029a05240a5814f04be2acc0cf8201017e1d9c2cc816d13b614bc3a881ff0822103c11582270516059c4d281530de100ee17b8623145a1c1443e8249059200ea088caaf155a003455b8079027209ac558801d004224f45528ab513ce290436785790a0607d40b98251154a007455a89e7004224f40fa8173156e04e413583a714821b3c2bc8aaf0a060bdc0f487910f3a06b408888b50986205c461856b0ab600f41e7803b057a0cd2128c2c90aca01c4246843f098200f42548085049209dc1a741ad927a1e74261866480f300741d38ab5148207d4010893d15561e245568aaf10fa2acc05f81f2803b2abc00e815b155500761d3801d1486008455b842d085611cc55781f5127a1e2443e81f3155900765598aaf02b62aac3c88aad15620d2c1f68079155e101c55b82c900422cec215842d0a0607d449e8aa505ca0e4400e83ad04a20df409784f7111d05c621984cc80432a940b88021156a0e9c49289e714821b3c2bc847504b22acc0fa8aaf06ce1e743b3859907aa258c46181ad072a227a1eac25d06f606941384367956602fc1b3887d03e62ab212cc25915650e5613886650292097a12cc259017e21f455781f3155909660fa8021156a290455286cf08ea0ac449289e70af205c455983a7124a188c0f488c3098e29043c48aab04d62adc09c83cf0ece163c2c28259155e1abc254846d0dba0f9c3ad402180422aca15fc9250bf509de0f4879104ed00860108aac8267176c4a18537026509762cc859d1121008605f83f1004224bc12e8a43155e101c00682e50ac22aac3c883dd027f2adc1b182a30d2a04fa12ec021125e0fc45588079155e101c1728394826717bc72381550b06097208dc2bf0f8900860b88aaf074e02fc1ea8415155609ac00681f306c60d74151859d11861a440998033098e046c1e780210465105652181f30b3a17b21eac0bf09022ac21cacab70592140c1ca8251093a007203ccab1069601e203ac07504650f4e53086ea82e305b40b88aad156602fc15181f3155d0eb615882af156a1b3c5208462870317641c0425d85aa215c12e438382aa0e0a1d5c11705a90e9e2ca8ab28107020c46a4299853208da175c2eb05f90e96784851a873b08740df43978a1a2812182cab5124e0c12141cee5156e3c047818ef71df21aec77584ab05050e0629b83808727296423043398bb6160c17a833885ff055417f438385c60b52175c6ff0b0103ae72d8551122500a607586ff005109761a882ea81c3038412e43818cfa0ce21b4c5f3054a0fac771435f9dae09721acc1fb1cb614dc0e583398bde215c18ec15506a20bfe16a82eb9e020b8e28d811685bf0bfc2f842ad85fe3bc2152c7d50be109763ea8ef08443398473b41fb9cbe17720e5ce5f1ced002e00585c68357) (ReplayFast.packedGroup 6 0x74204fc16103ae1ffa041c1f5188e085462d8aa30e9e00a41b881ab1ac2007c554804104122adc55a83eb1d9e3c247298ee5155a2abc70085350136334404f848f12ca0a5c3738deb11ce098c73e83351c7a170c1ac8e4711c6347c04140779c7a39f470085d700ee0d644718e468137101c55682e502e20a3455487910082290c3138711013624f449c893b050a138c11d85e70bee1b4432486d9137a0fe4486890f11c221f409f8a2b0b661dbc1eb409b851a290c3c485ed051e22bc470823109c60fe4017c5e70c91007e5598aaf01362adc00f8aab011a09b423e8041005e082455289e70e222494100804502d207d204dc02f154a14840b8406b8ed61dbc293402f956e2ab400f804102e201ac55782c91506043c04a87a1005e2aa441384b30c2901ae5548aad155e05c41048ab7003e0b240878095066a38f473e8c47042a105c08883710a6a38040648d610816249451f8f0900823b943c88533095e347c2908d2903ee02c44b285d3083a07d42f081fd0bda15640ff87230ae60e6469a85d7013603bc6f588e31be6178c0688c5d025a050403581cd04ed026e55782c9038e0b9c180809a812b102c555808d04da11f425c401f80822a8c00f81991551007e554801f155d023e094816c803f35846238c5b15461d3c0148215156e01040b88209011e14944b28501003e0254373819e803f01040b8820915462adc0478aab03ea025473e8e3d1a6e38042038aad05ca35843a78c5b1e12394c7728c47042a347c05a80cb091e34fc4b280a91c7a380455b82c904123c240b88e531dca2ab40ad84a312ea23542f1807703f6007a054c6a706ee178c03b81fb1bd6238c6f9812d1c8e01ac72d82930f2602a430240298052044204ac31d1559007e71e8ecd1bd6238c6f9801e811f101c16481f51546249451f8851051a21bc2f68791095e13ec457855903fa138c047401f812a007c00e420384061692047c399027a17dc047869f05a21a8429d89db04aa27cc1eb42238592101c3844209956616620b9c131091a133c252826e82e32abc5598ab1063a2ab2097cd371a7e2aac07a88d51552006434b822282531a4428940d38eda17ac296404180822a9c00a8aa88083010455440959ca604b4723801d00d6396c35d894c81171c6440f406f83d21442020c1f5154e034c3c88aab00822ad40ad8aae8083034c0f4879115562adc2b28aa704d604e4104808b1e1204bc3228aa30e9e311c10a8ce505d60dc40d58d611bd60f8401d896507820f3c62d879d1dca2ab473e8aaf1c0214d4281815b05de239c131806f064204a45528cd1038a0564020809512c237cc4718ecd003904a65538ab7155e140c09482f9051504a649286cf0cca279c09486f8825f034c3c88aa7155604bc55a815b155d04be06981e90f222aac55b8565154e09ac09c820901163c2455883af1ca6311c10a8ce505d60dc40d58d611bd60f8401d8965078238fc20e85d91a6e191462d81c915461d3c26b8d3f1dca2ab468f82b506ee37cc0d7831b1cfa01ac1ef853c82532a9c555826b156e159409c83cf0a0e05cc0b8408b954e09ac04584c281ab2494071862281a72a9c0698ab7082e2ab2069cab3154e034c2cc8f09188e085467282eb06e206ac6b08deb07c2316c0e48aa30e9e135c247896507820d1c71e841d15622abc55b83eb1bd63b940ad85d71be60f2c73e80d5124a3b3c471801c81ab056c5558407155a0b9455b8503148615642f6888f025e1afa069cc47042a2a9c67282eb06e206ac6b08deb07c2316c0e48aa30e9e135c247896507820d1c71e841d1562290c7728ab7155a2ad476689250c4609cc07185591cfa2a9466881a3038a18ec6f980d107960bcc06a8339154e056473e8ee5156e140c17284070dda10f447080d307de1664784801d1dee3be426f8961094e04a219ccdff0b323c2400e85df06710d1e5598aad063a2aba19ccd61188e08545538ce505d60dc466885151266123c4b28e53155a316c0d1863b1bea18442f1812d1c8e240c035433595660c7657b8480855b2a0c30a4267954e33941564083988e0bf46948c5b11d6020a0d1caa5154e07146728aa30e9e316c6688d61188e347c0d140c5818a2a8a00ece530039086e10d843b0229027e62382fd11d6027a094c26702510c6e72983af0cf90c1e6238aa318b61d3c1a942ff99ca2a9c551874f05690ab60e2852283b30c1c51241538c6e110a08dca830b6a0ff4393872903b101ae42b82ff0612046c766806a826b2aac205826d004e0aa42d4406b9dae0ab40a9813508ba0554772806a860f2e0451543058d3a0d1c2c342ff90ae0c2437781f502a504266238108857315442e141098106042415c41c19546103c55b82c90aca009c046814506d5017e69b8c4705fa316c475805f03810bee07a86bc85e3136c37987b6807b2a9c55b8503007a197423d848685bb1c7416e41338b8604ca177cab70592140c24641938d4219d20c4c1890b21020e15c85570326334404142e38da208c216cc29112d904266398c7102121ac42b341c19a7e00120dacce30a29010655381c1008206d2065caa30e9e316c6238d290052032a15acc4718b607241db428b955e0b24178833a84330c9c07340cf84322aba023c15905ca011c06786d285070fa42cd42778c0a0a4a138c40f01cd031606282b48027)) (q (ReplayFast.packedGroup 6 0xf2c0d68093066a2ab2049ce3d01262a9c6718557050e0bcc0998f090b31024e0ad8ab480ab015455740918dd2162a02acaad156e006402a8035011e20bc4548a43156a189c031caab00c6043c13682e5011a13bc0b6836102be11f4442843080ab00d455a8ab70b323c245568535011e00644178aab07d63b3c2988d611dca311c10a8aa318b61d3c01485250a02259402a8deb078238044738263012200d455a815b1555024667180b3039204bc47180cd045501560478019105e00d455a8aab02b62a9a01acaaf011e00d400c88a90c261e7455682e50c4e2a9400c88a9106a01bc367847114862adc1b686131082279c5308a5901161d0444f874310e2128423280550e2213a440d8575069a0fcc48685fc80ab2adc02a8aab124a156c5528aa704d604e4281856b079e00f40ba8493089a119a045caa5106a022a01acaaf0032023c4548a43156e01545558aad124a156c30981e91082189c17280350192103c136810f0b0a163c052840f05ca2aac1f4827104320dbc09b80f10b7e0f3c1a2833f0fc206fa01acaad0032023c4548a4300aa2adc3098925012214d44208a5914c22aac2ad81e91cfa34dc31385311ac2311c10a8aa318b61d3c0148deb0a4a14044b283c11c02239c131809312a6166478480351c7a170c2ed809911522a8c492884114b229843138471106a279c388814b13e618cc47488ed11ba10041ec84690cc614b204cccd100be238c723858310ae0c2407d86090c0a056c46e8ce308d20a1c486890f0c99024e55685351ac2311c10a8019011e22a402a8c5b15461d3c0148501124a290c30980911bd614944b283c106da1e744208a6114b2380447382631cfa14c47728ecd01261664784809b19a2017c6f98e09013238f435481330d76125c04f40a5955609b404688dd08fa0a8c44288e0806b0fa41728ab7006a0abc21780f1064e2384192831f0921027e47488ed11ba1004144887109c5026e4928471106a1b3c4f3814b0e8227cc0a6814910c9024e7668aad0a6a358462382150032023c454805518b62a8c3a780290a0224945218613012237ac292896507820db43ce88411c02239c1318e7d0c4e14c4772809319a2166402f8f09098237cc70480991c7a04cc77c894111ba162a04cc3351559024e36789e70da21d02048c2e5156e2aac2ad81e9154e09ac09c850302b215ac2c781bd079e0b343b3865d01320c840e181830302029415e80dd10ea0c62047cab1155a0cd455740779a3e34a203ac3fd05c5018e06482a7021e1014138403589c20fa417282a704c200d403a861905d10156534879103b101062fa8304803b13bc555826b011d00665598041155200740cc8aa302e22adc00c8aa5155e0b2402a8a830c7a195c32c80e880ab2aac00fc26d018a025200ecab303ea2abc2038aad05ca2adc1648aa900322a9441a817100ee032402a8aad156e01dc01f80c9155e358400c8aa502e2007c5548a43156a026c00e856504da07fc06280630f12097c23d893d0f9d007600f8aa90a66311c10a804102f60dc45528557199e2adc556841719c61454499848f0356259414b86e7155e380455a83eb1d9e08247848ee51a6a175c2f181ad1a3e24ac0e68df50fda39f400e4055955602542b2808d04da01142b7838901fa0154154844103d216ba03bce01155e35840208019154a155c623817b199e2adc00f8ab507d62aa476782091e12394c77282151546316c475874f013624cc0978deb11c62aac69b85250a020a842138df30bc6024c096815b09f207ec67182f5050e17bc3028206803307d455b80191556159400f8aa9156a05c4020807703322a8c046826d010611f415b809081072aac551808d081621f425e8241026901de00c8ab7155a2abc1648077021e025203bcaad155e14d47008019188e08546b08aab003e2ad40ad81110a02174c671803b12ca2adc1f58ecf04123c240208ee50166072409785e3035a38042f18deb11c637cc73e801c80332adc556801f156a13bc0b88aa9148601043c8801915061c84413819908522a8c32b86590f0a0dd43ae85ed0ab2090c0548aae803307d45568083155e043c00f8aa90f222adc55a84ef02e2290c03b86950032047415180a880332ab45578ab702e2007c04180b100ee2aa452187910d2a1e2449e83351a3e105c6718c4719a2145455a84e10c4e02bc04f8361003101de55b8aad082e311c10a811106e22abc29a8e011ac2007c55a83eb15523b3c1048f0902e2394c77281ff066a066c0ef8e3d0ba6259420e80771a3e34a2058caad155e0b9455b8083082e2aa43c8804102e2290c3138711106a02c4557809b18ba007c5548ab7155a020c20b8041041203246b081711ca63b9443e88b1115e07fc2b98e7d066a05bc2c2858f1a6a0fe471e85e70c9205343888aa90a661e4452186271e12311c68f827f1116042c12a89d70a9a27cc4fd867e816328ac13f87f10f921f343978202803338f473e801f15522adc1048d61188e085466882fd06e207dc4b28d290162020c2998ab507d63b3c7848e531dca2ab429a810f02da34d42eb8427083a37ac6f980d1035e0f2c00e8537128617bc1798155039a0b54495811700321b5428d87e71111027e0648aa90f222ab455a84e109de0b240878573087a027c1fc842103d611141198197000607b2054c2c9021e) (q (ReplayFast.packedGroup 6 0x39c08b41078d8e25d408380ec8253334417e8d610b822352029caad1a9a25d40a380530625047627082e511f2394c0e5811b10ae399c35c861d03a60ef422d8123054a02cc16a8117019a0d44771809f09de04c424f82230a3206fc0e7411b8396215c3c9835f06d202cc16a8117019a034477c85d10d59036e69b8cd11ac2036a074c0e9022d042e0f5878e81f329f44f28254806b033408b400995662aac5588a43003224bc4fb8627155a2ad416e803511521d74457887d1162194439185f70b3a2bdc1bf87f90a8227944f08aaf0292101c2b986d908fe0fe434e869b0d42108c33986290e061f0c3d787ab065e168424b88b904961b7c0bb87df10aa00242b2845708d60612077c9131c021af2028c7230ca2006449789f7141a295c3fc89db0ec605240c94035956a2acc55884b11486006449780f90212014401a8745096e27944f08871097603bc2ce84590ff2108c0a4867481df2ad400c8a430e8a27944c4892f096e1b7c48688bf034203bc52b85c880a300642588ab1148604246b08c4719a20bf410a85010a4a259455a8deb07820b7422e8ecd1cfa2acc552892f0e9e189c71e8aad0caa138c0478871121a220c4878aaf1c0214d417288e70b8616742c7858508b201440ed8e530c9a15cc20380b10a6e042a01ac01909622ac4521810901f235846238cd105fa0854280852512ca2ad46f583c108ba3b3473e8ab3154a24bc3a786271c7a2ab42ce858f0b0a2bdc22c805103b6394c5578e010a6a0b9420388e70b8602c429b8035027a023c438890d1106243c326810b07b900d655980191562290c2ce8051156a0b745578407155a0b94729892f03b6116457b83a10b0a163c084845d1d9a39f455289f70c4e0dfc4e984d513ca2784319803507f211fc047885c806b0f741ae83610ffe00d44868763073e001c418867b03660c4415883430e9219f442b82a501660b5408b80cd06a217442d087ad12d20652085c10b1cb6244c35e805f01ea00ac0da410b955e3b3455a81cb10ae0a9405982d5022e03341a8835f1dc617443c982c900aa08142b840359562290c313808f084207ac01a8280821324bc53f8a5f145d03ee00c82dd1562290c4fb862708d2023c0f58281027a08c424b85f70bca052433b823702c60fd441c883110aa27842aa40f9803212c4558892f127e2acc2ce40ef956a17340d0854481d3033406883eb1dc61ab203bce3d0396396c48980770d79039e0b380cc81b7073468f830680330fec00c4069810a0efc2b74055955e13b41a1833a809b29043548ab101362a944f38711106a1b3c06c80690aea013406d80550ed61dbc24b863101f20b3a06ecaa513ce036e55286c504f608da06cca7d08e101062f5804081a70854175811081a33c0c1d240cd9e020e92065cdf5079502ce7848154816310740fd406380c62aca057c135154502a61418ab2814b1654559409f83c6254a04dc91507a5019e0338aac813307d424c40978272140c2a3409384ae09a2047cab114a21dfa03ec8270f0a185203bcd1f188e334417e8d29154a04245544055954a2ac44f38a5100a900fe438854a807b28cc52c8a2e80330064554403580720c3a00ccab3003200d401e803f08362ad40fa8ab108c22984263804f1152217c1c98247048208e455788270f321e143908821107e066449e8aab1562290c31388a9156e2ab4172880501020c8403b8aad06420b943c284e1112a067405782b104a208ca03bcaa500ee27a44f18669052a165a03bcab100aa09541fc890d044e1ad201fcab3155e01dc01e803f003200d420d8ab51556066449e81c0807f006401a8799007a1c841238aad05ca0664551840f03ce01dc20d8ab503ea0bdc461879903ea0b94551840f03ce11dc1f48aab156e090411c85850b1e020403e840f05ca2aac55b82cb007e0cdc098809704220a7c10b821d008a023a03ec0d904c22234119813100fa0842047c73b071101de00c8a69007a07d401a88270f322ab40cc82ad1546091c55987850a8609c4557403d954e01dc55a81f5006a006455b808f156220bc2308aab098e04e41358245048215a41e7803d155d023e0478aad15660b94557408f806a023c55682470e79023e01a8019154e2a8c08d8077156a2aac0ad8aae80ef00d420d801880d320d40694035806a07d202acab10c4e0a7424d835a806b2acc01a8aa8809f290c3c88068806b2abc00c808f0a6235846238215105e015466782fd0a0214944b28ab7006a024c6f583c1009e38f420e8aa500ee155c04c8ce30a2a03d46f983cb01922ab455a83eb1d9e3b94471822b1e120b0a04cc019011e20bc01a8aab02b62ad203bcaab156a056c553404f9ac2311c10a808f003220bc02a8ccf05fa14042928965156e00d40498deb078203245568aa5156a0fac76785311dca1664784804f154e338c2ab851501ea37cc1e584f911c608aa027cab7155a024c06d8503011e00644178aab0272103c0648035156a166478482a7055e0fa46b08c47042a015466782fd0a0214944b28deb07820b9429a8d3707d63b3c52180e706ae1df4383804f01da380447382630492238c46a80771a7d024e55685351ac2023c00c882f188e085402a8ccf05fa14944b28501154a34dc5558ab7006a2ad41f58ecf0a623b945518c5b11d61d3c26b8e7d1bd634fc1e081dd1be6) (ReplayFast.packedGroup 6 0x45c3f380e10199017e5538159080e290c135872d0ee20bb413986910582212c1d188c103f2054202ecab51d9a1174028c351054a014a01ac35f06d202cc07482d4805320d455886270786023c2f38028805f290c41a8019156a09d43998051092e00a432883c68053189c22940098dde00d2001cab100060064559892f148622a4532845880072ac400c892f000601e40fa400380062a8c559840b003200a4206892f13ee2ac4004887d0eba09740a6802f0415002625880290032000c5598aa301922aac136859f009602345588a43125e1c444fb810900122434487859d074211640ed81e9098e18d41f986010352169a004c003156600644978009155d00be1fc802e80532a940018aa315620064556892f148612c4557802911062acc17280c9081e1674470825900f221f455583a1145e009c046826d03d2131c04082a9064208cc05580f080532acc55680031546043c5588a43003224bc4fb86270192103c2ce825900f22aac04686cd043e190c0258009115e21f445881ff0ff204f4014801914261e6c44f80b702ba052433c86b70d6208dc36f8188805315ec014884b0d2100a6555859d125e2a8c40e857b0b5a02ba004caa300322ac42ce8079155609b40468027081e03245218627155a10842c484590742131c0f48081055208cc15d83b90b460b82001cab100322ab4001840d155e0024457887d0eba2acc271840705ca1bec0174009800600242588ab1005224344878ab30ed21c445218019125e167422c854903b61024211839f04f100a65588003106a0024364800b118e006420688351562189c1e185e70462069455989f7125e0972005ca430c3d0026557800309622ab4004888315660b94005887d080e2382005caad155e2ac4258800300122acc1728e7d121e220c48685351bd600643888a43125e1d3c4fb8e3d1ac2311c10a8765021234dc700859d0a3e2bdc22c83a104b2052c2a481db0cd2131c0f48e53156a3b3c16b8423073e0fcc14d84070ae6002c1f085d31a3e02d4347896511ce170c0588537005200642fa80410176030c106402982d6046c72d89130d7a23542e08029022200ac62d405189062ad2004c019081a20d43888ab1148624bc31383c30bd6179c3ae810903d6231c2c4810b046e138c47f8907034a13cc2dd806b15860e7c0bc400395620064497800300f22acc2ce400395562ac400c892f13ee189c5568ab30b3a2bdc00186df155e101c02888af10fa22c409e84bb0ff215cc328814907f219e4351800904da0234344806280132ab45528aab1566002400c8ab10962290c497859d04b22abc0018051116222bc25d823b00263b8c7298e3d1ac2311c66882fd042a140429289651bd60f0429a8e0111ce170c058811f024e182c13e8e7d0e9e316c475805f01b601dc35e86050ada215c3048607061218ac02e4063888e03f202ec5ef0dde014e05980cd075501465558ab30012006455884b1148624bc2ce8259154a2abc2038aad05ca000c13e824b023e2bdc2c2858f13ee189c1d0845903d2131c02888830ae61b1c1ae836112421ffc073809304da018c2dc877101e21f8c15882ab030e0b641444051803212c44978ab31562290c22c84c7074207a455580090b3a09645528aaf080e2ab4172800304fa092c08f8af70b0a163c27086270842162447c89210aa6039c265826d07920d741b083170ffe024c2dc400380322ac42588a43125e2acc2ce825915ee2a94556800909c22aac3138aaf05ca101c02988af10fa22c43fc857307f201b426380030032297c45888af0c4e0b743ae84e300a2052436c40039d9e027c136808d021e1f042d6884b0d220aa402e8233000623e415882f0813f006455884b1148624bc559859d04b2394c71e8d61188e334417e82150a0214944b28aab00122a945578deb07821d3c02f81af016239f429b8af7155a014c43e85730a6a189c509809f1cb6244c70086bc813f394c2c2858f0b3a2a94270811b1cd218740e9811d02460c2c08c822f031d01b62038a430c4e2ab4381879b113e08ec0a48281016e027c0db405395562acc0048019156212c4521892f0b3a09645528aaf080e2ab41728af70b0a163c27089f70c4e0e8422c81e9098e014c44185730d8e0d741b087ff014e2a94733861d03a60e2c0918809045201b2053c10701ce09b404680630552024c300820f04a616e431780f103020ac415582890466252c1df80a700c20a4412680fd07fe12b4196824e80a70064258892f15662ac45218459098e0e840f4859d127e35846238cd105fa0854280852512ca2aac0048259154a2abc6f583c1155a0b9429a8e5309c239f43138e3d0842014c07d82a90c3a141409481af0cfa215c184812d13ee24b4047813d06f504b6767811b1cb6244c70086bc81f72ab45528ab30012163c2c28019156212c4521892f0b3a09645578aab0c4e10842c484e105ca014c49f836d08b235846238cd105fa0854280852512ca37ac1e085351ca639f43a78e3d00be04b4558862701f6023c271412d81b606bc767857f016214dc4898e5b0239039e5588ab30b3a0064258892f148611646b08c4719a20bf410a85010a4a25940048259154a37ac1e08aad0a6a394c73e874f1c7a017c0d780b10cfa215c18480db0afe244c72d811b0f263b3c22e82df0c0a02cc30382d50606)))) (q (q (ReplayFast.packedGroup 6 0x7cc35986850eb6227c11d814f05461db409b86470919009e0388ab3155a0fc455b859503ea02fc0278aab155e0b942b2802709de01145568ab3156e01c4557802709de07d42ca804f1556159417283f1009a09b4046847d001e0a8c218404d9bd62acc2ca8aad002200346718ccf0f2a2a9c55285570b0201c40fa804f007622a40298d6112ca0f042cc871115562abc55b80270066012471e85350a62316c01781af05b639f470086bd1226160c42b8309007e0134767404595461b341d4802904da0234348847d055208b419083db01ae18ba007caab04da101c55682e507e202fc0078045077608f407f833f055214fa024c2e507e22adc25a806d064202f2013c1f5156616540278aab0aca2ab417288a9001a2a9c55287110b322ad402485e1124a279c5518027075207a435982a9019d01265598595001a2a9c04d88a9154a1c44521859903ea2ad403180570bc224940c682bf13ce1b3c01e887310e2227c4f9814f02921db4362879f069a18943188837028e01242c64071955e2ac419a8aac80df0cd4556406d956e0b240388565100a017c198863680d72ab41f8803705ca158a031caa5001a2a9c0a18127023e1c4406e8ab4803f2aac164801f1545017e4028491127a1aca02bcab50d9e11d2029c799150618fc2f4848880931a9414c40479ca600ec4b288e70b8602c4001853710ae00fa001ce530cfa072c35c87db1cb602e4001403f956e3b941f5805080732a9c42887dd078900be69b8aab19c62a9466780190b96077200dcaa70e22399c734802f1216241422181050d8a006a01ace3d035e1af471e80eb039500be25083330e0100660508ce3154e2a9466785570b9623ea000c0011566166200ac0850add00065548001014a2a0c00c80150f3224bc5328ab3155a1b9455883e908362ad427382d3055e0e1412385ff071a0f72015c03f1561005600080a51566005455381991546102c00c892f155a2a0c2ff879901522ac406384c508f2131c041402984da0312011cee300a100761ce8210803710d4553400b93ee246c0a54007956a3b3422e82a506be014a000cab300022ab418e8aae80070bec48940019562000455980191152290c4978a6508b100060008019156224bc03c81f480032acc0018ce5154e2ac43138d6100322ab46238aab1a6e09ac497859d0b2a163c2c28af7155e0b94203821f0e9e018c41a802f10b2000402b8c5b00560234024857301fa0f941fc86a30786204c01c85e70c9e138c42981fd0eba07bc1b28421098e055c3e9809d01be001a000cab100062a9c5558019156624bc2ca80631ac2311c67280d3042a140429289651bd60f0457b8aaf043e00bc41a8aad0a6a16747298e7d0c4e38f40d78001001602c4767802b11b214dc2b983f9078617ac00d80ef1cb5006e7718ecf1ca6072c03b88570036008a005cab11c7a000c5538ab315562ab4557853515ee087c0318d61188e339406982150a4a25946f581af00023b3c7298501078202c473e853700160074667874f1a6e316c2c98d1f05fd002e5598595003237ac497802f0b3a394c73e857f1226396c0e588570c0a181c3158034800f136419e4001803a333c6b08c470006339406982150a0214944b2801915662aac497859500c637ac1e08835154e2bdc557821f0e9e2ab429a8ab1148616142c7859d04d634dc7298e7d0c4e38f44f386cf00de038c06c802901aa022c0058109145e076c1b6890d1106227c3a184390ae600044c484130ba20d84015877d000e316c143806b0c3a1d24278861a803b394c71e8d61188e000c67280d3042a1404292896500322acc555892f0b2a018c6f583c1035e02c45588aa704d62bdc557821f005e2ab429a85850b1e167473e81bd008e0074771806d155a2a9c0238aab04d606f4558821f003224bc017883505ca189c03780e30052017c4418257031616e4317406d9d9e14dc03b8e5b1226380435e406380062a9c5558ab300322bdc5578aad0a6a16542c2858f0b3a35846238ce501a60854292896504d6140469b8e531cfa2ac471e8aa519a207140ac81bd008e145407a8d1f084e099c031801d1dc601b47678081005601242b983e50436073406585c30162023c7008918811f14dc4898e5b00ed02060368ecf155a2acc0018aa7154a2abc0238063003a3b8c6b08c4719ca034c10a85010a4a25946688515038a03d42138aab04d606f400c85350b2a16747298e7d1c7a2ac40d180cb0b8602c429b80771cb6244c700891880ef394c0e5885706a20da405982d5022e03340688ef71df225bc356406d955a2acc0018aa7154a2abc0238063003a3b8c6688c471a6e2aac68f82671ac2339406982150a0214944b28515038a03d421381590a6a00642ca8af70b0a163c2ce826b1ca639f471e8ab100be095c03b806d00d7117406585c3016219f442b83090bde02cc16a8117019a1bbc035879280ef2a9c35c87db03a61d24278810280c733446238aa5000634dc5598aa71556347c1338d6119ca034c10a85010a4a259428a81c501ea109c5568aaf008e09ac0de81590a6a00642ca8af70b0a163c2ce8e7d1c7a2ac455a805f04ae018c036c1a3039a00ac024843b0ae60f9408a40639d9a394c06585c3016214dc031806b9cb6244c700891880c72ad422e8ecd1ca6072c42b82a500ba02cc77182d5012e) (q (ReplayFast.packedGroup 6 0x170c0588537000a03b42e088d4800b1af44898e5b0236088473386b908de215c1c3845b00aa008a001cab30b2a2ab40088e01155e14d42e98deb001224bc43e81f50e2a0d2c55883a103d206ec6b08e3d06c20d7472988c314ce39f41e883cd001a2a9c4fb858f0b0a16646718ab51d9a06345528cd104b61ffc3b8826d04ca316c05085cb0076259447382b90162000c29b885700ba001c77182c900aa1d243c98e5b12261af42e0800480272acc55683f1017e15cc557400f955a2a9401081b880132adc559859503ea02fc55683f100e2290c004825b006e189c55782e50026003c417879110de2ad416484070d2a0c342708091002a2acc0048aad155e0b9405f859507e201c400981f5001e21bc55a80370c5e00cc5218791156e1a541648789127a01ac23d83730d5e0ca4095802d054615ca00ac3bf0736016c02c80e4802721f42b9400f95562ab45598aaf05ca00240388a43001a2a9c00787110e4a1c843918013061a1384060895d024a0acc337861f050a0052009c00d154e003c3908d610e461c943888aab155e002412d8ab3155a0fc403880370c4e165452180111bd62adc2c7858503ea338c55a89251082188c2b281e9113e1dc4438826d034e316c050803b12ca0f0420381d30026237419a82888027394c0378e3d005614140348595156a24943888725034e07a476687211ac22ab41728deb1dca2adc2c785850b3207d4009844902fe21b42de8e7d1c0200942e0853712c2235400c4013804e2ab2007caab155e002455b8ab3003e003c55183a90dee004c03386910039004e0078ab3155e2aac1d4801f03ea16545568009006e096c1f88ab7156a2494311856503d2005a007c01f15562ab45598aaf05ca002401b825b00e20fc455b801b09c218bc4ae800f00260b242b286fd005a115422883290af9006e00f807103ea2acc2ca8aab155a2abc1728009006e096c1f88ab70b1e161455a89250c4615940f482c9080e015400b84b5010a006c559859501f207d4420892506da0b9401b862714860034553803d11ba23b447480910056162426a84e3121a19ac4f986e3073e1a6200dc56f07660194132832a801f096c5598aad07e202fc01b8627061a0b94270895d0562231431783410686290c0488aab0b1e16140068aa711ee006c007823f03ca0a142fb801d00e601fc335866701ca02b4295806103e20caa00dcab3155a00dc313830d05ca13844ae82b1118a290c0488aab0b1e16140068aa7074211642b281e911a6236c00d866b0cce100200ecaad006e0fc4172862f09c22aac12d858f0b0a01ac00e81230a9e25140c74017880e2adc1648aad05ca163c2c281f5002e0b2c0134017956e015455580170762010c0b98232804f0c4400ecaab064204c403d82350039007e5558aad15662abc1728009006e01c41f88ab70b1e16140138aab00e207d4559859506da2ab455782e500120fc401b862714862adc0068aa700a6007c18684e10c5e02444ae82b1118a0b242038565002a24f449c814500d60efc0428835008219b42b7834d00ea26bc089402795460ea437b826d004e019c270862f024201ac34882e9068604c404380f70202084a013c25b1566165452181f5017e2ad402b80d503aa0ac40f4895d02fa094a00acab70aca2acc557840705922ab4004803707e20b94317834309c201c4521825b0c4e0c34048858f0b0a0e8422c81e911ba004c0b2802d0ee20ca41328491076a0054035401b955a00dc1f882e50c5e0d0c270812100ce2aac12d80bf0dee09b4174808910b622ac080801b00d5007e5558aad15662abc172800904b616540388a4307e22adc2c785850b3207d405f800d154e2ad402b80d5124a06344f382b110e207a444f85650a161a144ae80f1047605f41a0877104ca11b416481f3091a04dc151401b80e6039200cc051006a215a007cab300ce0ba411d82c680132acc2ca807114862ab40088deb0b3207d405f800d19c62a9c5528ccf0aae1e542c082c5004e394c55780090a661e4406a8ab51d9e007c69a81df001e317400c810d078239f424081f31c7a17b400d81af016214dc01f88571c0200d200dc53303ea003455388d500fa3582007c00d19c6333c3ca8aa7154a155c2c082c5003e077c5568071004e2abc559859500121e4400784c703ea035455a8ecf156e0b2429a8e53148600446f58599017e39f424081f31c7a21f42f68053127a358400d89650782141429b803f10ae19f42e18e0111cd007e5568071004e2abc559859500121e4400781f5154a035455a8033080e2adc164800d154e1c442b287dd0fb2007c0048aad00e22abc55985950f22003c0fa8aa5001a2a9c3888a43017e07cc43e85ed044a17dc24a89bd0071007e55183a901e61ec4014847b088e0d840a9400f9566165452180bf03621a1a004c027156e2abc1648aad0a6a2acc729800d19c6333c3ca8aa7154a155c2c0871100e216540088deb1dca16640fa80bf1556007c01d8565008a0fac01980491c7a39f40f9887d00a635844b283c100122aac2b282c9001e0252004cc5b0b9600bc0d780b11c02011c35e80031d9e244c42b89e71cb60c2402f85ef0fce02cc3c9800905a9011655b8565155e0b245568ab305ca00345538aa50e2216540388a4307e216640fa80bf156a015c06a8925057e279c36782b110e2) (ReplayFast.packedGroup 3 0xd542db81e106f1005655284e10ffe257422880c080272acc55680bf03e62aba003cab30b2a004c0fa8009125e21f438a834b1562290c1b0835d1186131c1e883c9079a02fc5568aaf0006001c0098aaf1566000c0198595155a004470085350ba637ac004892f10fa07d438a834b15620e840f481bb1ac238f41b0835d1ca6230c52f8a671cfa0f441e6800d154e27dc2c785850b321c44005873f0a9227a418a8ecf0242001412d87310ffe00dc3b881f106921694025813b08061c3a003caa50322096c3ff803709c22574116870f0c5e0ac40188323002a0a22002caaf0a6a38046718ccf0f2a15dc01d896511ce))) (q (ReplayFast.packedGroup 2 0x24bc009887d03ea1c541a58ab1074207a40dd8d61148638f41b08aad00222abc29a8e010ba6000c0198e531186297c53384c71cfa001c05183d1079a0fc46f5800d154e27dc2c785850b321c44005873f0a9227a418a8ecf0242001412d87390e6e00dc3ff895d0ee2189c317844f0896099404883430682) (q (ReplayFast.packedGroup 1 0x13ec55a807915620fb43c880990a86003455389f7017e2ab4157837d001e097449187548007001c5598aad00260f44051800306c2005455985950012) (ReplayFast.packedGroup 0 0xaa9000207d40018aab15661654004892f14ce))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x8080004005000000000002000000008000000008000000810000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x8080004005000000000002000000008000000008000000810000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1.H2 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x8080004005000000000002000000008000000008000000810000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 59, 87, 123, 157, 204, 206, 218, 235, 243] 0x8080004005000000000002000000008000000008000000810000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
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
  · change Q7.OrbitH7.ext p d 61 ≠ false
    have hv : Q7.OrbitH7.ext p d 61 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j8.mp hpred)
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
  · change Q7.OrbitH7.ext p d 121 ≠ false
    have hv : Q7.OrbitH7.ext p d 121 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]

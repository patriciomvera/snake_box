import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0x1322240c809)) (leaf 0x2e83d03e0780ea1c832054)) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x103e00260)) (leaf 0x1d63346584b))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0xcd593242)) (leaf 0x1ca2d452885)) (.fork (.fork (leaf 0xc216424819) (leaf 0x14ce9228a)) (leaf 0x1fa3c4768cd)))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a805) (leaf 0xb45612c0)) (leaf 0x1922a44c889)) (.fork (.fork (leaf 0x320340580a012422008) (leaf 0x13b846)) (leaf 0x1fa3846e8cd))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0xe5dc4250)) (leaf 0x1f22e45b8a9)) (.fork (leaf 0xe21a432829) (leaf 0x1181fb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c0680b) (leaf 0x1ce38c33863)) (leaf 0xfa1d43685d)) (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0x13683c)) (leaf 0x1be35c69897))) (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0xd85a9248)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0x1be1fc3085f) (leaf 0x1706d929e)) (leaf 0x1f23dc7a8d9)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0xbfd7823a)) (leaf 0x1c23045089f)) (.fork (.fork (leaf 0x1a615429813) (leaf 0x136e6627e)) (leaf 0x1e23a4738c9))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0xf4de2258)) (leaf 0x37c3f85f8ba16c2b84f03e)) (.fork (leaf 0xfe1c43784f) (leaf 0x2023f47c8c1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,(low h 58 [57, 60, 62, 50, 42, 122] (by decide))⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(inc h 23 7 (by decide))⟩,(up h 101 [102, 117, 37] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(inc h 8 3 (by decide))⟩,(up h 82 [90, 66, 114] (by decide))⟩,⟨⟨(up h 44 [48, 36, 12] (by decide)),(inc h 44 6 (by decide))⟩,(up h 118 [120, 126, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 26] (by decide)),(prev h 1 2 (by decide))⟩,(up h 68 [76, 84, 100] (by decide))⟩,⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 110 [112, 102, 126] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(inc h 15 3 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(bitC h 60 1 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 13] (by decide)),(cycle h [49, 51, 113, 115] (by decide))⟩,(up h 62 [58, 54, 46] (by decide))⟩,⟨⟨(up h 31 [27, 63, 95] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 107 [105, 111, 75] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(inc h 11 4 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 47 [48, 63, 111] (by decide)),(inc h 54 7 (by decide))⟩,(up h 124 [123, 122, 108] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(inc h 4 4 (by decide))⟩,(up h 80 [79, 96, 112] (by decide))⟩,⟨⟨(up h 41 [42, 9, 105] (by decide)),(inc h 38 4 (by decide))⟩,(up h 116 [115, 120, 100] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(inc h 19 5 (by decide))⟩,(low h 95 [93, 91, 87, 79, 127, 31] (by decide))⟩,⟨(up h 55 [56, 63, 39] (by decide)),(up h 128 [126, 124, 96] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0xe21a418829)) (leaf 0xf21d434859)) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x10ce12266)) (leaf 0x1a233464851))) (.fork (.fork (.fork (leaf 0x6a0a412805) (leaf 0x123816)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x14a8e4)) (leaf 0x1fa3e47a8d5)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0c817) (leaf 0x11c808)) (leaf 0x1aa2d44c895)) (.fork (.fork (leaf 0xe21442784d) (leaf 0x12fe584ae)) (leaf 0x1d639c71863))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0xecdd2254)) (leaf 0x1f62ec598ab)) (.fork (leaf 0xfa1c43684d) (leaf 0x1fe3ec7b8bf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x620840880f) (leaf 0x2023e4708d9)) (leaf 0x3f84007f0f41d83705e)) (.fork (.fork (leaf 0xca15424845) (leaf 0x11ee36270)) (leaf 0x1f23846c859))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0xdd5b3364)) (leaf 0x1ee2fc5b837)) (.fork (.fork (leaf 0xd219431845) (leaf 0x15687c)) (leaf 0x3e47b0f41d03605c078)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0xc6585308)) (leaf 0x15229451885)) (.fork (.fork (leaf 0xbe15c29847) (leaf 0x141e7c284)) (leaf 0x1f23a454869))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0xfbdf03de)) (leaf 0x19231442845)) (.fork (leaf 0x3c0400710d81a028030) (leaf 0x7f07e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(cycle h [20, 24, 52, 56] (by decide))⟩,(up h 60 [58, 52, 44] (by decide))⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(inc h 26 4 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 2] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(pinD h 49 1 (by decide))⟩,(up h 122 [124, 126, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 75] (by decide)),(pinD h 3 0 (by decide))⟩,(up h 74 [76, 90, 106] (by decide))⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(prev h 36 4 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(inc h 17 3 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩,⟨(up h 54 [56, 62, 38] (by decide)),(up h 127 [125, 123, 95] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 16, 24] (by decide)),(cycle h [108, 112, 124, 128] (by decide))⟩,(low h 63 [64, 61, 59, 55, 47, 127] (by decide))⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 31 5 (by decide))⟩,(up h 108 [112, 124, 44] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(prev h 12 7 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(pinD h 61 0 (by decide))⟩,(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(prev h 6 3 (by decide))⟩,(up h 82 [81, 84, 66] (by decide))⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(inc h 41 5 (by decide))⟩,(up h 116 [124, 84, 52] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(prev h 21 5 (by decide))⟩,(up h 98 [100, 66, 34] (by decide))⟩,⟨(low h 56 [54, 52, 64, 40, 24, 120] (by decide)),(filled h 62 (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0x1a624c29813)) (leaf 0xfe1dc33837)) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x1328b4)) (leaf 0x3b0680cd1943104604c))) (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0xd0d9a244)) (leaf 0x1d22a4538a5)) (.fork (.fork (leaf 0xba16c2981b) (leaf 0x1478de)) (leaf 0x1fa3b45686d)))) (.fork (.fork (.fork (.fork (leaf 0x12e0640b813) (leaf 0xb7567236)) (leaf 0x1a62cc4a893)) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x12be50278)) (leaf 0x1c237c6e8a1))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1298a2)) (leaf 0x1f23045c8a9)) (.fork (leaf 0xf21a424829) (leaf 0x4007e8f41d83705e07c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1822e450899)) (leaf 0xfe1ec3783f)) (.fork (.fork (leaf 0x3004004107c0f018020) (leaf 0x11a62d26e)) (leaf 0x1f23646b859))) (.fork (.fork (.fork (leaf 0x1520a412809) (leaf 0x12581a)) (leaf 0x1ea2d452895)) (.fork (.fork (leaf 0x380400610b816028020) (leaf 0x153876)) (leaf 0x1f23d474879)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0xc2d7e23c)) (leaf 0x1c62cc538a3)) (.fork (.fork (leaf 0xba15429845) (leaf 0x13b66f280)) (leaf 0x1f23a4728c9))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0xf7de825a)) (leaf 0x400608be1782e058040)) (.fork (leaf 0xe21bc28831) (leaf 0x5d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(cycle h [9, 41, 73, 105] (by decide))⟩,(up h 59 [63, 51, 27] (by decide))⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(pinD h 25 1 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(inc h 9 3 (by decide))⟩,(up h 84 [83, 82, 116] (by decide))⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 118 [126, 86, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 75] (by decide)),(inc h 2 1 (by decide))⟩,(up h 73 [74, 89, 105] (by decide))⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 35 3 (by decide))⟩,(up h 112 [111, 110, 80] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 92 [96, 84, 124] (by decide))⟩,⟨(up h 52 [60, 36, 20] (by decide)),(low h 126 [128, 122, 118, 110, 94, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(cycle h [76, 80, 92, 96] (by decide))⟩,(up h 63 [61, 55, 31] (by decide))⟩,⟨⟨(low h 32 [31, 30, 24, 16, 64, 96] (by decide)),(inc h 30 3 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 84] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩,⟨⟨(low h 48 [46, 44, 40, 64, 16, 112] (by decide)),(pinD h 58 0 (by decide))⟩,(up h 124 [122, 116, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(inc h 5 3 (by decide))⟩,(up h 81 [83, 89, 113] (by decide))⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(inc h 39 6 (by decide))⟩,(up h 116 [114, 124, 100] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(inc h 20 4 (by decide))⟩,(low h 96 [95, 94, 92, 88, 128, 32] (by decide))⟩,⟨(up h 56 [55, 40, 24] (by decide)),(filled h 28 (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206408809) (leaf 0x19a32c2684b)) (leaf 0xfa1ec3583b)) (.fork (.fork (leaf 0xfe1041f81f) (leaf 0x11161b268)) (leaf 0x1ba3646a8d3))) (.fork (.fork (.fork (leaf 0x14a0d412805) (leaf 0xd55a3344)) (leaf 0x3b05e0b015a2a85208c)) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x14d86a)) (leaf 0x1fe3e47b8b7)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640a008) (leaf 0xbcd722e2)) (leaf 0x1b22844c895)) (.fork (.fork (leaf 0xe214426811) (leaf 0x13e8cc)) (leaf 0x1ee3a4738e3))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0xf0dda256)) (leaf 0x1822fc5d83f)) (.fork (leaf 0xfe1c43786b) (leaf 0x4007f8fa1ec3b86f07e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0xb1d5c2b6)) (leaf 0x3105209411021441004)) (.fork (.fork (leaf 0x107145) (leaf 0x12363f272)) (leaf 0x1f637c6d8d3))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0x12789e)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0xee19c31827) (leaf 0x2b7)) (leaf 0x1fe3f47d87b)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0xc9d8c240)) (leaf 0x16a2a452885)) (.fork (.fork (leaf 0xb215c24819) (leaf 0x144858)) (leaf 0x1f63ac718ab))) (.fork (.fork (.fork (leaf 0x16e0dc13817) (leaf 0xff5f725e)) (leaf 0x3a06c0d019231844048)) (.fork (leaf 0xf21d432835) (leaf 0x10a20c02803))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 20] (by decide)),(cycle h [37, 38, 101, 102] (by decide))⟩,(up h 61 [62, 53, 29] (by decide))⟩,⟨⟨(up h 31 [32, 15, 63] (by decide)),(inc h 27 6 (by decide))⟩,(up h 106 [105, 108, 110] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 2, 82] (by decide)),(prev h 10 5 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(pinD h 52 0 (by decide))⟩,(up h 123 [124, 127, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [10, 16, 4, 28, 44, 76] (by decide)),(prev h 3 5 (by decide))⟩,(up h 76 [74, 80, 108] (by decide))⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 115 [116, 113, 123] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(inc h 18 4 (by decide))⟩,(up h 95 [96, 93, 31] (by decide))⟩,⟨(up h 55 [56, 53, 63] (by decide)),(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(prev h 0 4 (by decide))⟩,(low h 66 [65, 68, 74, 82, 98, 2] (by decide))⟩,⟨⟨(bitC h 33 0 3 (by decide)),(inc h 32 7 (by decide))⟩,(up h 109 [111, 105, 125] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(pinD h 14 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(up h 51 [49, 59, 19] (by decide)),(start h 3 (by decide))⟩,(up h 125 [126, 127, 61] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(inc h 7 3 (by decide))⟩,(up h 82 [84, 90, 66] (by decide))⟩,⟨⟨(up h 44 [43, 36, 12] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 117 [113, 125, 85] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 91] (by decide)),(inc h 22 5 (by decide))⟩,(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(cycle h [1, 2, 65, 66] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0x13e23c0f80f)) (leaf 0xfe1e43b837)) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x105e04262)) (leaf 0x1da3446688d))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0xcf597242)) (leaf 0x16e2a453887)) (.fork (.fork (leaf 0xf216424819) (leaf 0x14fe9828c)) (leaf 0x1fa3b4728ad)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0xb65652c8)) (leaf 0x19a2b446885)) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x12964b494)) (leaf 0x1fe3846f8db))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0xe75c738c)) (leaf 0x1f23045c8b5)) (.fork (leaf 0xf21c434829) (leaf 0x2023f47a8ed))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c0780b) (leaf 0x19a31446885)) (leaf 0x2003e87a0e81b02e03c)) (.fork (.fork (leaf 0x1821041f821) (leaf 0x11862926c)) (leaf 0x1f23846c8d7))) (.fork (.fork (.fork (leaf 0x24c2983303605c09c11006) (leaf 0xd95ab248)) (leaf 0x16e2cc51893)) (.fork (.fork (leaf 0x1c21842f85d) (leaf 0x1776e72a2)) (leaf 0x1f23dc6c8b9)))) (.fork (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0x11e80c)) (leaf 0x1c230450891)) (.fork (.fork (leaf 0xba1642a853) (leaf 0x140850)) (leaf 0x1d239c648a9))) (.fork (.fork (.fork (leaf 0xea0d419815) (leaf 0xf5de43c6)) (leaf 0x400608bc1702c050040)) (.fork (leaf 0x108a0f) (leaf 0x2023c4708c1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(cycle h [7, 15, 71, 79] (by decide))⟩,(up h 59 [60, 63, 27] (by decide))⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(inc h 24 4 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(inc h 8 7 (by decide))⟩,(up h 83 [84, 91, 67] (by decide))⟩,⟨⟨(up h 44 [36, 60, 12] (by decide)),(inc h 45 5 (by decide))⟩,(up h 118 [114, 126, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(prev h 1 6 (by decide))⟩,(up h 70 [66, 86, 102] (by decide))⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(prev h 34 5 (by decide))⟩,(up h 111 [112, 109, 127] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(prev h 15 6 (by decide))⟩,(up h 92 [90, 96, 124] (by decide))⟩,⟨(up h 52 [56, 60, 20] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 21] (by decide)),(cycle h [66, 70, 98, 102] (by decide))⟩,(low h 62 [61, 64, 58, 54, 46, 30] (by decide))⟩,⟨⟨(up h 32 [31, 16, 96] (by decide)),(inc h 29 6 (by decide))⟩,(up h 108 [107, 112, 124] (by decide))⟩⟩,⟨⟨⟨(low h 19 [17, 23, 27, 3, 51, 83] (by decide)),(inc h 11 6 (by decide))⟩,(up h 89 [91, 81, 73] (by decide))⟩,⟨⟨(up h 48 [47, 46, 112] (by decide)),(inc h 56 7 (by decide))⟩,(up h 124 [123, 108, 92] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 80 [72, 96, 112] (by decide))⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 116 [115, 100, 84] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 58] (by decide)),(prev h 19 7 (by decide))⟩,(low h 96 [94, 92, 88, 80, 128, 32] (by decide))⟩,⟨(conC h 3 (by decide)),(up h 128 [120, 112, 96] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404805) (leaf 0xfe1dc1f837)) (leaf 0xfe1f43d86b)) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x134838)) (leaf 0x1e234466851))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0xd45a1340)) (leaf 0x1d62b45582b)) (.fork (.fork (leaf 0xfa1842e81d) (leaf 0x1626bd296)) (leaf 0x1f23d46a8b5)))) (.fork (.fork (.fork (.fork (leaf 0x420640b815) (leaf 0xbbd70238)) (leaf 0x16e25c49817)) (.fork (.fork (leaf 0xc214426849) (leaf 0x130e5a4b2)) (leaf 0x1ea3b4728e3))) (.fork (.fork (.fork (leaf 0xe21041882d) (leaf 0xeedd63aa)) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0x1da1c43684d) (leaf 0x4007f8f61dc3785f07e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0a813) (leaf 0x119882)) (leaf 0x14624c42883)) (.fork (.fork (leaf 0x18a13422805) (leaf 0x12163b272)) (leaf 0x1be3746d8d3))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0xdfdb824c)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x158880)) (leaf 0x4007c8f61e83a06c0b8)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0xc8589310)) (leaf 0x16a2b4548a5)) (.fork (.fork (leaf 0xee15c29817) (leaf 0x1438d6)) (leaf 0x1da3ac718ab))) (.fork (.fork (.fork (leaf 0xee0dc19817) (leaf 0x12f82e)) (leaf 0x19a31442845)) (.fork (leaf 0x3c0400710dc1b034050) (leaf 0x790da1ac35061092))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 20] (by decide)),(cycle h [27, 31, 59, 63] (by decide))⟩,(up h 61 [62, 63, 53] (by decide))⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(prev h 10 3 (by decide))⟩,(up h 85 [86, 117, 21] (by decide))⟩,⟨⟨(up h 46 [48, 62, 14] (by decide)),(inc h 50 7 (by decide))⟩,(up h 122 [124, 106, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 16] (by decide)),(inc h 3 3 (by decide))⟩,(up h 75 [73, 91, 11] (by decide))⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(prev h 36 6 (by decide))⟩,(up h 114 [113, 118, 122] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 56] (by decide)),(prev h 17 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 54 [56, 38, 118] (by decide)),(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 25, 41] (by decide)),(pinD h 0 1 (by decide))⟩,(up h 65 [66, 73, 81] (by decide))⟩,⟨⟨(up h 34 [38, 2, 98] (by decide)),(inc h 32 3 (by decide))⟩,(up h 109 [110, 111, 105] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(inc h 13 5 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 63 0 (by decide))⟩,(low h 124 [123, 122, 128, 116, 108, 92] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(prev h 6 7 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(pinD h 42 1 (by decide))⟩,(up h 117 [118, 113, 85] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 59] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 98 [102, 66, 34] (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 40, 120] (by decide)),(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c04807) (leaf 0xc21741081d)) (leaf 0x108177)) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x10a60d264)) (leaf 0x1a233c668c9))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0xd259d244)) (leaf 0x3a0580a914c29044028)) (.fork (.fork (leaf 0xfa1842e85b) (leaf 0x1576a754c)) (leaf 0x1fe3bc7386f)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b807) (leaf 0xb8d6a2d2)) (leaf 0x16a2644a893)) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x12de544a6)) (leaf 0x1c2364688a1))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0xeadce252)) (leaf 0x1f62fc5d8b3)) (.fork (leaf 0xf61ac3182b) (leaf 0x4007e8fa1e83b05e07c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b406805) (leaf 0x1f23dc5c8b7)) (leaf 0x3f84007f0ec1b82f03e)) (.fork (.fork (leaf 0xaa13424845) (leaf 0x11c63126e)) (leaf 0x1b235464899))) (.fork (.fork (.fork (leaf 0x1a01c03005209812008) (leaf 0xdc5b1360)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x181efc2a8)) (leaf 0x1f23a45c879)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0xc458123c)) (leaf 0x1c62cc51883)) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x13ee764ea)) (leaf 0x1f23c4748a9))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xf95eb3d4)) (leaf 0x19a32462885)) (.fork (leaf 0x1e21c436851) (leaf 0x64048))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 19] (by decide)),(cycle h [14, 16, 46, 48] (by decide))⟩,(bitC h 58 0 3 (by decide))⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 25 6 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(inc h 9 6 (by decide))⟩,(low h 84 [83, 82, 88, 68, 116, 20] (by decide))⟩,⟨⟨(up h 46 [45, 48, 62] (by decide)),(prev h 47 6 (by decide))⟩,(up h 119 [115, 127, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 27] (by decide)),(prev h 2 4 (by decide))⟩,(up h 74 [73, 76, 90] (by decide))⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(prev h 35 7 (by decide))⟩,(up h 112 [108, 104, 80] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(inc h 16 6 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(low h 126 [125, 128, 122, 118, 94, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 38] (by decide)),(cycle h [91, 92, 123, 124] (by decide))⟩,(low h 63 [64, 59, 55, 47, 31, 127] (by decide))⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 30 7 (by decide))⟩,(up h 108 [106, 100, 76] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 52] (by decide)),(prev h 12 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 59 7 (by decide))⟩,(up h 124 [116, 92, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(inc h 5 6 (by decide))⟩,(up h 81 [89, 65, 113] (by decide))⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 40 6 (by decide))⟩,(up h 116 [120, 124, 84] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(prev h 20 7 (by decide))⟩,(up h 98 [100, 102, 66] (by decide))⟩,⟨(up h 56 [54, 40, 120] (by decide)),(filled h 35 (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ae34c2b853)) (leaf 0x1f61fc3d83b)) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x113e2026a)) (leaf 0x1b235c698c7))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0xd65a5348)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0x14e8ec)) (leaf 0x1f23dc6b8b7)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0200320580a008) (leaf 0x11d88a)) (leaf 0x1b226444819)) (.fork (.fork (leaf 0x1a21c428849) (leaf 0x134e6227c)) (leaf 0x1ee39c718c7))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0xf25dd3b8)) (leaf 0x1822fc5b83f)) (.fork (leaf 0xfe1c437867) (leaf 0x2023fc7c8c1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a805) (leaf 0x11a804)) (leaf 0x15226444885)) (.fork (.fork (leaf 0xce12423807) (leaf 0x125643274)) (leaf 0x1fa3846e8db))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0xe3dc024e)) (leaf 0x1822e45b8a9)) (.fork (.fork (leaf 0xe21a433829) (leaf 0x2bf)) (leaf 0x1fa3ec5d87b)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0xcbd90240)) (leaf 0x16a2b452885)) (.fork (.fork (leaf 0xc21642a819) (leaf 0x149e8c288)) (leaf 0x1fa3b4758ad))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x101dfc260)) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xfa1d432835) (leaf 0x5a09406805))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(cycle h [41, 43, 105, 107] (by decide))⟩,(up h 61 [63, 29, 125] (by decide))⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(inc h 28 4 (by decide))⟩,(up h 107 [108, 105, 99] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(prev h 10 7 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(pinD h 53 1 (by decide))⟩,(up h 123 [124, 107, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 44, 76] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 76 [68, 108, 12] (by decide))⟩,⟨⟨(up h 40 [36, 56, 104] (by decide)),(inc h 37 7 (by decide))⟩,(up h 115 [113, 123, 99] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(prev h 18 7 (by decide))⟩,(up h 95 [96, 91, 31] (by decide))⟩,⟨(up h 55 [56, 51, 63] (by decide)),(up h 128 [127, 124, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 2] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 68 [66, 76, 84] (by decide))⟩,⟨⟨(up h 35 [36, 51, 3] (by decide)),(inc h 33 4 (by decide))⟩,(up h 110 [109, 112, 126] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(inc h 14 6 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(start h 7 (by decide))⟩,(up h 125 [126, 93, 61] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(inc h 7 7 (by decide))⟩,(up h 82 [86, 90, 66] (by decide))⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 43 7 (by decide))⟩,(up h 118 [117, 126, 86] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(inc h 23 3 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(cycle h [2, 6, 18, 22] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0xba1340e80d)) (leaf 0xfe1e43b867)) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1318b2)) (leaf 0x1da3346588d))) (.fork (.fork (.fork (leaf 0xc21041081d) (leaf 0xce595242)) (leaf 0x15229c51827)) (.fork (.fork (leaf 0xf21842c819) (leaf 0x14685c)) (leaf 0x1fa3c47686d)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a805) (leaf 0xb55632c4)) (leaf 0x1962ac4788b)) (.fork (.fork (leaf 0x3203405809211822008) (leaf 0x128649276)) (leaf 0x1fa3746a8cd))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0xe6dc6250)) (leaf 0x1822e45a8a9)) (.fork (leaf 0xf21a432829) (leaf 0x1fa3ec7a8ed))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0x1f23a43c869)) (leaf 0x1fa1f43a85d)) (.fork (.fork (leaf 0x820fc18821) (leaf 0x11762726c)) (leaf 0x1ae34c63897))) (.fork (.fork (.fork (leaf 0x14e0dc13823) (leaf 0xd8daa248)) (leaf 0x1762dc598a3)) (.fork (.fork (leaf 0xc217c2e859) (leaf 0x173ee02a0)) (leaf 0x1f23dc748d9)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0980b) (leaf 0xc0d7a2f2)) (leaf 0x1c230450899)) (.fork (.fork (leaf 0x1a615c29813) (leaf 0x137e6827e)) (leaf 0x1f23a4738c9))) (.fork (.fork (.fork (leaf 0xea0d419825) (leaf 0xf55e33c4)) (leaf 0x118a2f)) (.fork (leaf 0x1de1fc3886f) (leaf 0x2023f4708c1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,(up h 59 [60, 63, 51] (by decide))⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 102 [101, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 32, 48] (by decide)),(inc h 8 5 (by decide))⟩,(up h 83 [84, 81, 19] (by decide))⟩,⟨⟨(up h 44 [48, 60, 12] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 118 [120, 126, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 26] (by decide)),(prev h 1 4 (by decide))⟩,(up h 69 [71, 85, 101] (by decide))⟩,⟨⟨(low h 36 [35, 34, 44, 52, 4, 100] (by decide)),(inc h 34 3 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(inc h 15 5 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(up h 126 [125, 122, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(cycle h [52, 60, 116, 124] (by decide))⟩,(up h 62 [58, 46, 126] (by decide))⟩,⟨⟨(up h 32 [31, 24, 16] (by decide)),(inc h 29 4 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 83] (by decide)),(inc h 11 5 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨⟨(up h 48 [47, 46, 44] (by decide)),(inc h 55 7 (by decide))⟩,(up h 124 [123, 116, 108] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 5] (by decide)),(prev h 4 6 (by decide))⟩,(up h 80 [76, 96, 112] (by decide))⟩,⟨⟨(up h 41 [43, 9, 105] (by decide)),(inc h 38 6 (by decide))⟩,(up h 116 [115, 124, 100] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 58] (by decide)),(prev h 19 6 (by decide))⟩,(conC h 11 (by decide))⟩,⟨(up h 55 [56, 63, 119] (by decide)),(up h 128 [126, 112, 96] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404807) (leaf 0xe21b41882d)) (leaf 0x1f21e43a859)) (.fork (.fork (leaf 0xfe1041f83b) (leaf 0x10de14266)) (leaf 0x1c234466891))) (.fork (.fork (.fork (leaf 0x6a0b412805) (leaf 0xd3da0246)) (leaf 0x1d62ec568ab)) (.fork (.fork (leaf 0xc21742681d) (leaf 0x14b866)) (leaf 0x1fa3e47a875)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c05c09006) (leaf 0xbad6e238)) (leaf 0x16e2644b893)) (.fork (.fork (leaf 0xe214427849) (leaf 0x1306594b0)) (leaf 0x1da3a4728e3))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0xeddd4254)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0x1da1f43886d) (leaf 0x1fe3ec778bf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c0a813) (leaf 0x2023fc7c8f7)) (leaf 0x14621c42883)) (.fork (.fork (leaf 0x18a12422805) (leaf 0x11fe3846e)) (leaf 0x1f236464859))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0xdedb624c)) (leaf 0x1ee2dc53837)) (.fork (.fork (leaf 0xea19431845) (leaf 0x1578fe)) (leaf 0x4007c8f61e83a05c078)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0xc758730c)) (leaf 0x15a29451885)) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x142e7e284)) (leaf 0x1f63b4758e3))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0xfcdf225c)) (leaf 0x1ca33462885)) (.fork (leaf 0x3c0400710dc1b028030) (leaf 0x670ae13c24045086))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 12, 20] (by decide)),(cycle h [22, 24, 54, 56] (by decide))⟩,(up h 60 [58, 44, 124] (by decide))⟩,⟨⟨(up h 31 [32, 29, 63] (by decide)),(inc h 26 6 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 2] (by decide)),(inc h 10 2 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(pinD h 50 0 (by decide))⟩,(up h 122 [124, 126, 58] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [9, 15, 3, 27, 43, 75] (by decide)),(inc h 3 1 (by decide))⟩,(up h 75 [76, 73, 91] (by decide))⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(prev h 36 5 (by decide))⟩,(up h 114 [113, 116, 118] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(inc h 17 5 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 54 [56, 62, 118] (by decide)),(up h 127 [125, 119, 95] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 41] (by decide)),(cycle h [123, 124, 127, 128] (by decide))⟩,(up h 65 [66, 67, 81] (by decide))⟩,⟨⟨(up h 34 [36, 2, 98] (by decide)),(prev h 31 7 (by decide))⟩,(up h 108 [100, 124, 44] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(inc h 13 3 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩,⟨⟨(up h 50 [49, 58, 34] (by decide)),(pinD h 62 1 (by decide))⟩,(low h 124 [123, 122, 128, 116, 92, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(prev h 6 5 (by decide))⟩,(up h 82 [81, 86, 66] (by decide))⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(inc h 41 7 (by decide))⟩,(up h 117 [118, 113, 125] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(inc h 21 7 (by decide))⟩,(up h 98 [102, 114, 66] (by decide))⟩,⟨(low h 56 [55, 54, 64, 40, 24, 120] (by decide)),(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0x13225c0c817)) (leaf 0x1ee1fc3b837)) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x10960b264)) (leaf 0x3b06e0d019a3286204c))) (.fork (.fork (.fork (leaf 0x2881902a04c09011802) (leaf 0xd1d9c244)) (leaf 0x3a05c0b015229844028)) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x153ea053e)) (leaf 0x1fe3c4778e7)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0xb8569236)) (leaf 0x1a62cc49883)) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x12ce52278)) (leaf 0x1c23746c8a1))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0xe9dcc252)) (leaf 0x1f22e454899)) (.fork (leaf 0xf61bc35863) (leaf 0x4007e8fa1d83705e07c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a07406805) (leaf 0x1f23a45c8a9)) (leaf 0xfe1dc3785f)) (.fork (.fork (leaf 0x3004004107c0f01c030) (leaf 0x11b62f26e)) (leaf 0x1f23846c8d5))) (.fork (.fork (.fork (leaf 0x1520c414809) (leaf 0xdb5af24a)) (leaf 0x1ea2d452835)) (.fork (.fork (leaf 0x380400610bc17028020) (leaf 0x17e6f52a6)) (leaf 0x1f23d46c879)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0xc3d8023c)) (leaf 0x1c62cc558a3)) (.fork (.fork (leaf 0xba15429815) (leaf 0x13be704de)) (leaf 0x1d2394648a9))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0xf8dea25a)) (leaf 0x1aa334648c5)) (.fork (leaf 0x1e21c437831) (leaf 0x43))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(cycle h [11, 12, 75, 76] (by decide))⟩,(up h 59 [63, 27, 123] (by decide))⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(inc h 25 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 1, 81] (by decide)),(inc h 9 5 (by decide))⟩,(low h 84 [83, 88, 92, 68, 116, 20] (by decide))⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(prev h 46 6 (by decide))⟩,(up h 119 [120, 115, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(inc h 2 3 (by decide))⟩,(up h 73 [65, 89, 105] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 35 5 (by decide))⟩,(up h 112 [110, 108, 80] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(inc h 16 4 (by decide))⟩,(up h 92 [84, 76, 124] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(low h 126 [125, 128, 118, 110, 94, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 22] (by decide)),(cycle h [84, 92, 116, 124] (by decide))⟩,(up h 63 [59, 55, 47] (by decide))⟩,⟨⟨(low h 32 [31, 30, 28, 24, 64, 96] (by decide)),(inc h 30 5 (by decide))⟩,(up h 108 [106, 112, 124] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 84] (by decide)),(inc h 12 3 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩,⟨⟨(low h 48 [47, 46, 40, 64, 16, 112] (by decide)),(inc h 58 7 (by decide))⟩,(up h 124 [122, 108, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(inc h 5 5 (by decide))⟩,(up h 81 [85, 89, 113] (by decide))⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(prev h 39 7 (by decide))⟩,(up h 116 [114, 100, 84] (by decide))⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(inc h 20 6 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 56 [55, 24, 120] (by decide)),(forced h 32 0 (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a40c809) (leaf 0xe21b42884d)) (leaf 0xfe1ec3583b)) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1358ba)) (leaf 0x3d06e0d81aa3104a054))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0xd5da4346)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0x1be1842f85b) (leaf 0x1696cb29a)) (leaf 0x1f23dc738d7)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380320580a008) (leaf 0xbdd742e6)) (leaf 0x14226444819)) (.fork (.fork (leaf 0xe218428849) (leaf 0x133e6027c)) (leaf 0x1ee3bc738e3))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0xf1ddc256)) (leaf 0x1822fc5b89f)) (.fork (leaf 0xe21bc3582f) (leaf 0x2023fc7e8c1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a05409805) (leaf 0xb2d5e2ba)) (leaf 0x2904a08c11021441004)) (.fork (.fork (leaf 0xce13c24847) (leaf 0x13a8c4)) (leaf 0x1f636c698cb))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0xe2dbe24e)) (leaf 0x1722dc5a8a9)) (.fork (.fork (leaf 0xf21c434867) (leaf 0x2bb)) (leaf 0x1fa3ec758bb)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0xcad8e240)) (leaf 0x16a2a452825)) (.fork (.fork (leaf 0xc21642a849) (leaf 0x148e8a288)) (leaf 0x1fa3c4768eb))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1005f925e)) (leaf 0x3a0680c918c31044048)) (.fork (leaf 0x1ea1e43a835) (leaf 0x11221404805))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 36] (by decide)),(cycle h [38, 40, 54, 56] (by decide))⟩,(up h 61 [63, 53, 29] (by decide))⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(pinD h 28 1 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(prev h 10 6 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(up h 47 [48, 45, 111] (by decide)),(inc h 52 7 (by decide))⟩,(up h 123 [124, 115, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 4, 28, 44, 76] (by decide)),(prev h 3 7 (by decide))⟩,(up h 76 [80, 68, 12] (by decide))⟩,⟨⟨(up h 40 [36, 48, 56] (by decide)),(inc h 37 5 (by decide))⟩,(up h 115 [113, 119, 123] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(inc h 18 6 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(up h 128 [127, 126, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 2] (by decide)),(prev h 0 6 (by decide))⟩,(low h 66 [65, 68, 70, 74, 82, 2] (by decide))⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 109 [105, 101, 125] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(inc h 14 4 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨⟨(up h 52 [51, 56, 60] (by decide)),(start h 5 (by decide))⟩,(up h 125 [126, 117, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(inc h 7 5 (by decide))⟩,(up h 82 [84, 90, 18] (by decide))⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 43 5 (by decide))⟩,(up h 118 [117, 120, 126] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(inc h 22 7 (by decide))⟩,(low h 100 [99, 98, 104, 116, 68, 36] (by decide))⟩,⟨(up h 58 [60, 26, 122] (by decide)),(cycle h [2, 4, 66, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x108a0f) (leaf 0x19e23c2780f)) (leaf 0xf21dc2b837)) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x106e06262)) (leaf 0x3b06e0cd1943104604c))) (.fork (.fork (.fork (leaf 0xc60ac12823) (leaf 0x122894)) (leaf 0x16e2a453827)) (.fork (.fork (leaf 0xbe1742d853) (leaf 0x150e9a28c)) (leaf 0x1fa3b4668ad)))) (.fork (.fork (.fork (.fork (leaf 0x3205c09807) (leaf 0x11b806)) (leaf 0x1a626c4a893)) (.fork (.fork (leaf 0xb61342580b) (leaf 0x12a64d498)) (leaf 0x1fe37c6d85f))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0xe7dc838e)) (leaf 0x1f22e45a899)) (.fork (leaf 0xe21a424829) (leaf 0x1fa3d47687d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1722d44c895)) (leaf 0x1fe1fc3d877)) (.fork (.fork (leaf 0x300400410780e018020) (leaf 0x13783e)) (leaf 0x1b235c64899))) (.fork (.fork (.fork (leaf 0x1520a413809) (leaf 0xd9dac248)) (leaf 0x1ea2d459895)) (.fork (.fork (leaf 0x1c21842f851) (leaf 0x1528f4)) (leaf 0x1f23dc5c879)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0xc1d7c23c)) (leaf 0x1c62cc528a3)) (.fork (.fork (leaf 0xea1642a853) (leaf 0x13a66d280)) (leaf 0x1e23a4728c9))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x12d8aa)) (leaf 0x400608be1782c050040)) (.fork (leaf 0xe21bc34851) (leaf 0x4e01c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(conC h 3 (by decide)),(cycle h [7, 39, 71, 103] (by decide))⟩,(up h 59 [60, 43, 27] (by decide))⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(inc h 24 6 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 21, 49] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 83 [84, 91, 19] (by decide))⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(inc h 45 7 (by decide))⟩,(up h 118 [126, 102, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 3] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 73 [74, 77, 105] (by decide))⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(prev h 34 7 (by decide))⟩,(up h 111 [109, 127, 47] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(prev h 15 7 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 52 [56, 36, 20] (by decide)),(up h 126 [122, 118, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(cycle h [74, 76, 90, 92] (by decide))⟩,(up h 63 [61, 59, 127] (by decide))⟩,⟨⟨(low h 32 [30, 28, 24, 16, 64, 96] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 108 [107, 100, 76] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 84] (by decide)),(inc h 11 7 (by decide))⟩,(up h 90 [89, 74, 122] (by decide))⟩,⟨⟨(up h 48 [47, 40, 112] (by decide)),(pinD h 57 1 (by decide))⟩,(up h 124 [123, 92, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(inc h 5 1 (by decide))⟩,(up h 81 [82, 89, 113] (by decide))⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(inc h 39 4 (by decide))⟩,(up h 116 [114, 120, 100] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(pinD h 20 1 (by decide))⟩,(low h 96 [95, 94, 88, 80, 128, 32] (by decide))⟩,⟨(up h 56 [55, 52, 40] (by decide)),(filled h 13 (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206404805) (leaf 0xc216428849)) (leaf 0xfe1f43d83b)) (.fork (.fork (leaf 0x17e1041f837) (leaf 0x110619268)) (leaf 0x1c234464851))) (.fork (.fork (.fork (leaf 0x14a0b412805) (leaf 0xd4da2342)) (leaf 0x1d62ec5582b)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x14c8e8)) (leaf 0x1fe3e47b8e7)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0xbc571238)) (leaf 0x1422644b895)) (.fork (.fork (leaf 0xe21842884d) (leaf 0x13165b4b4)) (leaf 0x3d0760e81ca31052064))) (.fork (.fork (.fork (leaf 0xe210418829) (leaf 0x12b8a6)) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xfa1b42682d) (leaf 0x4007f8fa1ec3785f07e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0b813) (leaf 0xb0d5a2b2)) (leaf 0x12a22442883)) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x12263d272)) (leaf 0x1f63746d8d3))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0xe0dba24c)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0xee1bc33863) (leaf 0x2b3)) (leaf 0x1fe3f47d8db)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x120890)) (leaf 0x1ca2b4548a5)) (.fork (.fork (leaf 0xf21842c857) (leaf 0x145e84286)) (leaf 0x1de3ac718ab))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0xfe5f525e)) (leaf 0x1b232462849)) (.fork (leaf 0xfa1e43a835) (leaf 0x790ea1cc390610a2))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 68] (by decide)),(cycle h [36, 40, 44, 48] (by decide))⟩,(up h 61 [62, 63, 29] (by decide))⟩,⟨⟨(up h 31 [32, 27, 95] (by decide)),(inc h 27 4 (by decide))⟩,(up h 104 [100, 112, 40] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 2, 82] (by decide)),(prev h 10 4 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 51 1 (by decide))⟩,(up h 123 [124, 127, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(inc h 3 4 (by decide))⟩,(up h 76 [75, 74, 80] (by decide))⟩,⟨⟨(up h 40 [38, 48, 56] (by decide)),(prev h 36 7 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 24 [20, 32, 56] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 25, 41] (by decide)),(prev h 0 2 (by decide))⟩,(up h 66 [65, 68, 74] (by decide))⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(inc h 32 5 (by decide))⟩,(up h 109 [110, 105, 125] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(inc h 13 7 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(up h 51 [49, 55, 59] (by decide)),(start h 1 (by decide))⟩,(up h 125 [126, 127, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨⟨(up h 44 [43, 48, 60] (by decide)),(inc h 42 6 (by decide))⟩,(up h 117 [119, 113, 85] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(inc h 22 3 (by decide))⟩,(up h 100 [98, 108, 36] (by decide))⟩,⟨(up h 58 [60, 62, 26] (by decide)),(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e05c07807) (leaf 0x620b414825)) (leaf 0xf21dc34859)) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x133836)) (leaf 0x1c2344668c9))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0xd2d9e244)) (leaf 0x2e0580a914c29044028)) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x15b6af55c)) (leaf 0x400788ee1d83a0680b0)))) (.fork (.fork (.fork (.fork (leaf 0x12e0640b807) (leaf 0xb9d6c2d6)) (leaf 0x16a2644a885)) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x13d8ca)) (leaf 0x1c234450861))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x12a824)) (leaf 0x1f62fc5d8ab)) (.fork (leaf 0xe21b43284d) (leaf 0x4007e8fa1e83b06e0bc))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1f23a46c8c9)) (leaf 0x3f84007f0f41d82f03e)) (.fork (.fork (leaf 0x9a12422805) (leaf 0x11de34270)) (leaf 0x1f23846c8c9))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0xdcdb2362)) (leaf 0x1ee2fc5b8a7)) (.fork (.fork (leaf 0x2003085e0b816028020) (leaf 0x1558fa)) (leaf 0x4007c8f41d03605c078)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0xc4d82302)) (leaf 0x15a2a4528a3)) (.fork (.fork (leaf 0xee1642b853) (leaf 0x142854)) (leaf 0x1f23a4648a9))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xfadee25c)) (leaf 0x1aa32462885)) (.fork (leaf 0xe21a428831) (leaf 0x73))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 19] (by decide)),(cycle h [18, 20, 22, 24] (by decide))⟩,(up h 60 [59, 52, 44] (by decide))⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(inc h 9 7 (by decide))⟩,(low h 84 [83, 82, 88, 92, 68, 20] (by decide))⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 48 7 (by decide))⟩,(low h 120 [119, 118, 116, 128, 104, 88] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 75] (by decide)),(prev h 2 6 (by decide))⟩,(up h 74 [76, 66, 90] (by decide))⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 112 [104, 80, 48] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(low h 126 [125, 128, 122, 118, 110, 94] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(cycle h [100, 108, 116, 124] (by decide))⟩,(low h 63 [64, 61, 59, 47, 31, 127] (by decide))⟩,⟨⟨(up h 34 [36, 38, 2] (by decide)),(inc h 31 3 (by decide))⟩,(up h 108 [112, 100, 124] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(prev h 12 6 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 64, 16] (by decide)),(pinD h 60 1 (by decide))⟩,(low h 124 [122, 128, 116, 108, 92, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(prev h 5 7 (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 116 [124, 100, 84] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(inc h 21 3 (by decide))⟩,(up h 98 [100, 106, 66] (by decide))⟩,⟨(up h 56 [52, 40, 24] (by decide)),(forced h 56 0 (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x107109) (leaf 0x1f23643c859)) (leaf 0x1fa1f43d86d)) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x114e2226a)) (leaf 0x1b235c69897))) (.fork (.fork (.fork (leaf 0x6e0a413807) (leaf 0xd7da8248)) (leaf 0x16e2d459833)) (.fork (.fork (leaf 0xfe1842f84f) (leaf 0x14f86e)) (leaf 0x1fe3dc6b8b7)))) (.fork (.fork (.fork (.fork (leaf 0x1601c0200320580a008) (leaf 0xbed7623a)) (leaf 0x1b62ec4d81b)) (.fork (.fork (leaf 0x1a21c430851) (leaf 0x13f84e)) (leaf 0x1ce38c638a7))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0xf3de0258)) (leaf 0x1fe2fc5d83f)) (.fork (leaf 0xe21bc3382f) (leaf 0x2023f47c8f1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0xb3d60234)) (leaf 0x1922a444885)) (.fork (.fork (leaf 0xa212422809) (leaf 0x126645274)) (leaf 0x1c23746a8cd))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x128820)) (leaf 0x1f23045c8b7)) (.fork (leaf 0xf21c434865) (leaf 0x1fe3ec5d87b)))) (.fork (.fork (.fork (.fork (leaf 0x420740c811) (leaf 0x121892)) (leaf 0x1ca2b452885)) (.fork (.fork (leaf 0xf21642a819) (leaf 0x1458da)) (leaf 0x1fa3c4768e5))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x102dfe260)) (leaf 0x1d636c668cb)) (.fork (leaf 0x1ea1f43a835) (leaf 0x11e21c07807))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 3 0 3 (by decide)),(cycle h [44, 60, 108, 124] (by decide))⟩,(up h 62 [61, 54, 126] (by decide))⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(inc h 28 6 (by decide))⟩,(up h 107 [108, 105, 75] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 3] (by decide)),(inc h 11 3 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨⟨(up h 47 [48, 39, 63] (by decide)),(pinD h 54 0 (by decide))⟩,(up h 123 [127, 107, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 44] (by decide)),(inc h 4 2 (by decide))⟩,(up h 77 [93, 109, 13] (by decide))⟩,⟨⟨(up h 40 [48, 56, 104] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 115 [113, 99, 83] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(inc h 19 3 (by decide))⟩,(up h 95 [93, 127, 31] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(up h 128 [126, 124, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(inc h 1 1 (by decide))⟩,(up h 68 [66, 84, 100] (by decide))⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 33 6 (by decide))⟩,(up h 110 [112, 106, 102] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 92 [91, 96, 124] (by decide))⟩,⟨(up h 52 [50, 56, 60] (by decide)),(up h 125 [127, 93, 61] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 8] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 82 [86, 66, 114] (by decide))⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(pinD h 44 1 (by decide))⟩,(up h 118 [120, 114, 126] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(inc h 23 5 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 58 [62, 26, 122] (by decide)),(cycle h [3, 7, 67, 71] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0x11e22c0780b)) (leaf 0x108175)) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x131832)) (leaf 0x1da334658c5))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0xcdd94242)) (leaf 0x16e2a4538a3)) (.fork (.fork (leaf 0x1b21842c849) (leaf 0x14d69328a)) (leaf 0x1fa3c4768ad)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0xb4d622c2)) (leaf 0x1922a444809)) (.fork (.fork (leaf 0x320340580a012423008) (leaf 0x13b8c6)) (leaf 0x1fa3846e85d))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0xe65c5250)) (leaf 0x1f22e45b899)) (.fork (leaf 0xf21a432849) (leaf 0x2023f47d8ed))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c0680b) (leaf 0x1d638c35863)) (leaf 0x1fa1f43a86d)) (.fork (.fork (leaf 0x10ca17) (leaf 0x116e2626c)) (leaf 0x1ee35c698c7))) (.fork (.fork (.fork (leaf 0xce0a413807) (leaf 0xd85a9350)) (leaf 0x16a2cc51893)) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0x1508f0)) (leaf 0x1f23dc7a879)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0xc057923a)) (leaf 0x1822844c891)) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x13766727e)) (leaf 0x1e23a4738a9))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0xf55e3258)) (leaf 0x1171bf)) (.fork (leaf 0xfe1c43782f) (leaf 0x2023f4788c1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(cycle h [5, 7, 69, 71] (by decide))⟩,(bitC h 57 0 3 (by decide))⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 102 [101, 98, 118] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(inc h 8 4 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩,⟨⟨(up h 44 [48, 36, 108] (by decide)),(inc h 44 7 (by decide))⟩,(up h 118 [120, 126, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(prev h 1 3 (by decide))⟩,(up h 68 [84, 100, 4] (by decide))⟩,⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 110 [112, 126, 46] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(inc h 15 4 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 21] (by decide)),(cycle h [49, 53, 113, 117] (by decide))⟩,(up h 62 [58, 54, 126] (by decide))⟩,⟨⟨(conC h 5 (by decide)),(inc h 29 3 (by decide))⟩,(up h 107 [105, 99, 123] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 3, 51] (by decide)),(prev h 11 4 (by decide))⟩,(up h 89 [90, 81, 73] (by decide))⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(pinD h 55 1 (by decide))⟩,(up h 124 [123, 122, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(inc h 4 5 (by decide))⟩,(up h 80 [76, 72, 96] (by decide))⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(inc h 38 5 (by decide))⟩,(up h 116 [115, 120, 84] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(inc h 19 6 (by decide))⟩,(bitC h 30 1 5 (by decide))⟩,⟨(up h 55 [56, 63, 23] (by decide)),(up h 128 [126, 120, 96] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3202403805) (leaf 0x15a2ac1682b)) (leaf 0x1f21e43a869)) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x10d613266)) (leaf 0x1e2384688cd))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x123896)) (leaf 0x15a2ac5182b)) (.fork (.fork (leaf 0xfa1842e84d) (leaf 0x15eeb6294)) (leaf 0x1fa3e47a8b5)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0c817) (leaf 0x11c888)) (leaf 0x1aa2d44a885)) (.fork (.fork (leaf 0xc214427849) (leaf 0x13065927a)) (leaf 0x1d638c51863))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0xed5d3254)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0xfa1c43682d) (leaf 0x1fe3ec7b87f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2402803004004406008) (leaf 0x2023e4788e9)) (leaf 0x2003f87a0ec1b82f03e)) (.fork (.fork (leaf 0xca12422805) (leaf 0x11f637270)) (leaf 0x1f236464899))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x12689c)) (leaf 0x1ee2dc53897)) (.fork (.fork (leaf 0xea1b432863) (leaf 0x188f0a2ac)) (leaf 0x4007c8f61e83605c078)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0xc6d8630a)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0xee17c2b853) (leaf 0x14267d284)) (leaf 0x1de3b4758e3))) (.fork (.fork (.fork (leaf 0x7e0dc19817) (leaf 0xfc5f13e0)) (leaf 0x1aa33462885)) (.fork (leaf 0x3c0400710dc1a028030) (leaf 0x2702e03c04005006))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 12] (by decide)),(cycle h [21, 22, 85, 86] (by decide))⟩,(up h 60 [58, 52, 124] (by decide))⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(inc h 26 5 (by decide))⟩,(up h 104 [102, 112, 120] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 85 [86, 81, 21] (by decide))⟩,⟨⟨(up h 46 [48, 38, 62] (by decide)),(inc h 49 7 (by decide))⟩,(up h 122 [124, 126, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 43, 75] (by decide)),(pinD h 3 1 (by decide))⟩,(up h 74 [66, 90, 106] (by decide))⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(inc h 36 5 (by decide))⟩,(up h 113 [117, 81, 49] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(inc h 17 4 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 54 [56, 62, 22] (by decide)),(up h 127 [125, 123, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [6, 4, 16, 24, 40, 72] (by decide)),(cycle h [116, 120, 124, 128] (by decide))⟩,(low h 63 [64, 61, 59, 55, 47, 31] (by decide))⟩,⟨⟨(up h 34 [36, 50, 2] (by decide)),(inc h 31 6 (by decide))⟩,(up h 108 [100, 124, 76] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩,⟨⟨(up h 50 [49, 54, 58] (by decide)),(inc h 61 7 (by decide))⟩,(low h 124 [123, 122, 128, 108, 92, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(prev h 6 4 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(up h 43 [41, 47, 59] (by decide)),(inc h 41 6 (by decide))⟩,(up h 117 [118, 119, 113] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 11] (by decide)),(prev h 21 6 (by decide))⟩,(up h 98 [102, 106, 66] (by decide))⟩,⟨(low h 56 [55, 52, 64, 40, 24, 120] (by decide)),(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803002802) (leaf 0x1322540c815)) (leaf 0xfe1dc2b837)) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x108e0a264)) (leaf 0x370680cd1943104604c))) (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0xd159b244)) (leaf 0x3a05c0b015229044028)) (.fork (.fork (leaf 0xf617c2d853) (leaf 0x15369f28e)) (leaf 0x1fe3c4778eb)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0xb7d68236)) (leaf 0x1a62cc4d893)) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x12c651278)) (leaf 0x1c237c6c8a1))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0xe95cb252)) (leaf 0x1f23045c899)) (.fork (leaf 0xda1ac3182b) (leaf 0x3f47d0f41d83705e07c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1722dc548a7)) (leaf 0xfe1ec2f83f)) (.fork (.fork (leaf 0x3004004107c0f01c020) (leaf 0x11ae2e26e)) (leaf 0x1c23646a8c9))) (.fork (.fork (.fork (leaf 0x1521a414825) (leaf 0x12589a)) (leaf 0x16a2944a835)) (.fork (.fork (leaf 0x380400610bc16028020) (leaf 0x1538f6)) (leaf 0x1f23d46c8b9)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0xc357f2fc)) (leaf 0x1c629c51883)) (.fork (.fork (leaf 0xea1742a853) (leaf 0x13be70280)) (leaf 0x1f23a4728a9))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0xf85e925a)) (leaf 0x400608be1782e0580a0)) (.fork (leaf 0x1e21c437851) (leaf 0x60040))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 6, 10, 18, 34, 66] (by decide)),(cycle h [10, 12, 74, 76] (by decide))⟩,(up h 59 [63, 43, 27] (by decide))⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(inc h 25 3 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(inc h 9 4 (by decide))⟩,(low h 84 [82, 88, 92, 68, 116, 20] (by decide))⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(inc h 46 5 (by decide))⟩,(up h 119 [120, 117, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(inc h 2 2 (by decide))⟩,(up h 73 [77, 89, 105] (by decide))⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 35 4 (by decide))⟩,(up h 112 [111, 108, 80] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(inc h 16 3 (by decide))⟩,(up h 92 [96, 76, 124] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(cycle h [83, 84, 91, 92] (by decide))⟩,(up h 63 [61, 47, 31] (by decide))⟩,⟨⟨(low h 32 [31, 30, 28, 16, 64, 96] (by decide)),(inc h 30 4 (by decide))⟩,(up h 108 [106, 112, 100] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 52, 84] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩,⟨⟨(low h 48 [47, 44, 40, 64, 16, 112] (by decide)),(pinD h 58 1 (by decide))⟩,(up h 124 [122, 108, 92] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(prev h 5 4 (by decide))⟩,(up h 81 [83, 65, 113] (by decide))⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(inc h 39 7 (by decide))⟩,(up h 116 [114, 124, 84] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(inc h 20 5 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 128] (by decide))⟩,⟨(up h 56 [55, 40, 120] (by decide)),(filled h 31 (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206408809) (leaf 0xc21742884d)) (leaf 0xfa1ec2d83b)) (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0x111e1c268)) (leaf 0x1aa34c62895))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0xd5da4246)) (leaf 0x17e2bc5588f)) (.fork (.fork (leaf 0xfe1842f85b) (leaf 0x14d8ea)) (leaf 0x1fe3e47b877)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b008) (leaf 0xbd5732e4)) (leaf 0x1b22844c889)) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x13365f27c)) (leaf 0x1d239c718a7))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0xf15db256)) (leaf 0x1822fc5b8af)) (.fork (leaf 0xe21bc3584f) (leaf 0x2023fc7e8f9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0xb255d2b8)) (leaf 0x3105208c11021441004)) (.fork (.fork (leaf 0x10c145) (leaf 0x13a844)) (leaf 0x1be36c6989b))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0xe25bd24e)) (leaf 0x1822e45b8b5)) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x2b9)) (leaf 0x1fa3ec758db)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0xca58d240)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0xf21642b819) (leaf 0x1448d8)) (leaf 0x1d638c658ab))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xffdf825e)) (leaf 0x3a06c0c918c31044048)) (.fork (leaf 0xf21d42a835) (leaf 0x9211404805))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 36] (by decide)),(cycle h [38, 40, 46, 48] (by decide))⟩,(up h 61 [62, 45, 29] (by decide))⟩,⟨⟨(up h 31 [32, 63, 95] (by decide)),(inc h 27 7 (by decide))⟩,(up h 106 [105, 98, 74] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(inc h 10 6 (by decide))⟩,(up h 87 [85, 95, 71] (by decide))⟩,⟨⟨(up h 47 [48, 45, 63] (by decide)),(pinD h 52 1 (by decide))⟩,(up h 123 [124, 127, 59] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 16, 4, 28, 44, 76] (by decide)),(prev h 3 6 (by decide))⟩,(up h 76 [80, 68, 108] (by decide))⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(inc h 37 4 (by decide))⟩,(up h 115 [116, 113, 83] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(inc h 18 5 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(up h 128 [127, 126, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(prev h 0 5 (by decide))⟩,(low h 66 [65, 68, 70, 82, 98, 2] (by decide))⟩,⟨⟨(bitC h 33 0 5 (by decide)),(pinD h 33 0 (by decide))⟩,(up h 109 [111, 105, 77] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(inc h 14 3 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(start h 4 (by decide))⟩,(up h 125 [126, 117, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(inc h 7 4 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 117 [113, 101, 85] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(inc h 22 6 (by decide))⟩,(low h 100 [99, 98, 108, 116, 68, 36] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(cycle h [2, 4, 34, 36] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x15e23c1780f)) (leaf 0xf21dc33837)) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x106605262)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0xc210410819) (leaf 0x122814)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0x1b216424819) (leaf 0x15069928c)) (leaf 0x1fa3b47286d)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0xb6d662ca)) (leaf 0x1a625c4a893)) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x129e4c496)) (leaf 0x1fe3846f8d7))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0xe7dc8250)) (leaf 0x1722d454899)) (.fork (leaf 0x1d21e438869) (leaf 0x1fa3d4768dd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c0780b) (leaf 0x1d232454889)) (leaf 0xfe1ec3b85f)) (.fork (.fork (leaf 0x18210418821) (leaf 0x118e2a26c)) (leaf 0x1f23646b8c9))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0xd95ab354)) (leaf 0x16e2cc49833)) (.fork (.fork (leaf 0xc217c2c851) (leaf 0x152874)) (leaf 0x1f23dc6c879)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x11e88c)) (leaf 0x1c629c528a3)) (.fork (.fork (leaf 0xb215429845) (leaf 0x1408d0)) (leaf 0x1f23c4748e5))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x12d82a)) (leaf 0x400608be1702c050040)) (.fork (leaf 0xe21bc36851) (leaf 0x42004))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(cycle h [7, 23, 71, 87] (by decide))⟩,(up h 59 [60, 51, 27] (by decide))⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(inc h 24 5 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 16 [12, 32, 48] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(up h 44 [36, 12, 108] (by decide)),(inc h 45 6 (by decide))⟩,(up h 118 [114, 126, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(prev h 1 7 (by decide))⟩,(up h 73 [74, 75, 105] (by decide))⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(prev h 34 6 (by decide))⟩,(up h 111 [112, 107, 127] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(inc h 15 7 (by decide))⟩,(up h 92 [90, 84, 76] (by decide))⟩,⟨(up h 52 [56, 60, 116] (by decide)),(up h 126 [122, 118, 110] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 37] (by decide)),(cycle h [68, 84, 100, 116] (by decide))⟩,(up h 63 [61, 59, 47] (by decide))⟩,⟨⟨(up h 32 [24, 16, 96] (by decide)),(inc h 29 7 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(prev h 11 6 (by decide))⟩,(up h 89 [91, 73, 25] (by decide))⟩,⟨⟨(up h 48 [47, 44, 40] (by decide)),(pinD h 57 0 (by decide))⟩,(up h 124 [123, 108, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 81 [82, 83, 113] (by decide))⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 116 [114, 120, 124] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(pinD h 20 0 (by decide))⟩,(low h 96 [95, 92, 88, 80, 128, 32] (by decide))⟩,⟨(up h 56 [55, 54, 40] (by decide)),(filled h 1 (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404805) (leaf 0xfe1ec1f83b)) (leaf 0xfe1f43d85b)) (.fork (.fork (leaf 0xfe1041f837) (leaf 0x10fe18268)) (leaf 0x1e2384688c9))) (.fork (.fork (.fork (leaf 0xca0b412805) (leaf 0xd4da2246)) (leaf 0x1762ac5182b)) (.fork (.fork (leaf 0x1ba1842e81d) (leaf 0x14c868)) (leaf 0x1fa3d4728b5)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0xbbd702de)) (leaf 0x1ae2dc4b817)) (.fork (.fork (leaf 0xe214426849) (leaf 0x13165b27a)) (leaf 0x1da394718c5))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x12b826)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0x1da1c43682d) (leaf 0x4007f8fa1dc3785f07e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0xb0559232)) (leaf 0x14621441803)) (.fork (.fork (leaf 0xca15422805) (leaf 0x121e3c272)) (leaf 0x1ba36c698cb))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0xe05b924c)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0xde1a433863) (leaf 0x18ff182b0)) (leaf 0x1fe3f47d8eb)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x120810)) (leaf 0x15a2a452885)) (.fork (.fork (leaf 0xc21642b849) (leaf 0x145683286)) (leaf 0x1de3ac718cb))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x12f8ae)) (leaf 0x1ce35c648c7)) (.fork (leaf 0xfa1e43a855) (leaf 0x3906a0cc19021022))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 36] (by decide)),(cycle h [29, 31, 61, 63] (by decide))⟩,(up h 61 [62, 63, 45] (by decide))⟩,⟨⟨(up h 31 [32, 27, 63] (by decide)),(inc h 27 3 (by decide))⟩,(up h 104 [100, 112, 120] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 2, 50] (by decide)),(inc h 10 4 (by decide))⟩,(up h 85 [81, 93, 21] (by decide))⟩,⟨⟨(up h 46 [48, 14, 110] (by decide)),(pinD h 51 0 (by decide))⟩,(up h 122 [126, 114, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(prev h 3 3 (by decide))⟩,(up h 75 [91, 107, 11] (by decide))⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(inc h 36 7 (by decide))⟩,(up h 114 [113, 118, 98] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(pinD h 18 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 54 [56, 22, 118] (by decide)),(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(inc h 0 1 (by decide))⟩,(up h 65 [66, 81, 1] (by decide))⟩,⟨⟨(up h 34 [42, 50, 2] (by decide)),(inc h 32 4 (by decide))⟩,(up h 109 [110, 105, 101] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(inc h 13 6 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(inc h 63 7 (by decide))⟩,(up h 125 [126, 127, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 82 [84, 86, 66] (by decide))⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 42 5 (by decide))⟩,(up h 117 [119, 113, 101] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 58 [60, 62, 42] (by decide)),(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e03c04807) (leaf 0x1c628c31823)) (leaf 0x1f21e43b875)) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x10ae0e264)) (leaf 0x1c2344678cd))) (.fork (.fork (.fork (leaf 0x5a09411805) (leaf 0xd259d338)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x157ea854e)) (leaf 0x1e23b474871)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b807) (leaf 0xb956b2d4)) (leaf 0x16a25449885)) (.fork (.fork (leaf 0xde1442780f) (leaf 0x13d84a)) (leaf 0x1c236450861))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0xeb5cf252)) (leaf 0x17e2ec5983b)) (.fork (leaf 0xe21b43582d) (leaf 0x4007e8fa1e83b06e07c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1a2334648c5)) (leaf 0x3f84007f0f41b82f03e)) (.fork (.fork (leaf 0xca13424845) (leaf 0x138840)) (leaf 0x1f23646a899))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0xdcdb224a)) (leaf 0x16e2cc53897)) (.fork (.fork (leaf 0x380400610bc1702c050) (leaf 0x15587a)) (leaf 0x1f23645c879)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0xc4581300)) (leaf 0x2c8550a614828c41022)) (.fork (.fork (leaf 0xbe1642b853) (leaf 0x13f6774ec)) (leaf 0x1e23a4648a9))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x12e8ac)) (leaf 0x19a32462845)) (.fork (leaf 0x1e21c436831) (leaf 0x6604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 35] (by decide)),(cycle h [17, 49, 81, 113] (by decide))⟩,(up h 60 [59, 58, 124] (by decide))⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(inc h 25 7 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 2] (by decide)),(prev h 9 6 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(prev h 47 7 (by decide))⟩,(up h 120 [118, 116, 56] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 43] (by decide)),(prev h 2 5 (by decide))⟩,(up h 74 [73, 66, 90] (by decide))⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 112 [108, 80, 48] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(inc h 16 7 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(low h 126 [125, 128, 122, 118, 110, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩,(low h 63 [64, 61, 55, 47, 31, 127] (by decide))⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(inc h 12 6 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 64, 112] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 124 [108, 92, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(prev h 5 6 (by decide))⟩,(low h 81 [82, 83, 85, 89, 65, 17] (by decide))⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(prev h 40 7 (by decide))⟩,(up h 116 [120, 100, 84] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩,⟨(up h 56 [54, 24, 120] (by decide)),(filled h 37 (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002403004) (leaf 0x1b634c2d853)) (leaf 0x1fa1f43d875)) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x11462126a)) (leaf 0x1ee3646b8d3))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x124898)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0x1be1842f857) (leaf 0x16ced229c)) (leaf 0x1f23dc5b877)))) (.fork (.fork (.fork (.fork (leaf 0x2601c0200320580a008) (leaf 0xbe57523a)) (leaf 0x17626c4981b)) (.fork (.fork (leaf 0xe218428811) (leaf 0x134e624c2)) (leaf 0x1ee39c718a7))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x12c828)) (leaf 0x17e2ec5b83f)) (.fork (leaf 0xe21bc3384f) (leaf 0x2023fc708c1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x11a884)) (leaf 0x19226444885)) (.fork (.fork (leaf 0x18e12423807) (leaf 0x125e44274)) (leaf 0x1fa3746d8cd))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0xe45c124e)) (leaf 0x1822e45b899)) (.fork (.fork (leaf 0xf21a433829) (leaf 0x63e)) (leaf 0x1fe3ec758bb)))) (.fork (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x121812)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0xb215424819) (leaf 0x14585a)) (leaf 0x1da3ac668ad))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1025fd260)) (leaf 0x1d633c668cb)) (.fork (leaf 0xfa1d42a835) (leaf 0x9a11406805))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 4 [3, 2, 8, 20, 36, 68] (by decide)),(cycle h [41, 45, 105, 109] (by decide))⟩,(up h 62 [61, 58, 126] (by decide))⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(inc h 28 5 (by decide))⟩,(up h 107 [108, 105, 123] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 47 [48, 43, 111] (by decide)),(inc h 53 7 (by decide))⟩,(up h 123 [124, 91, 59] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 76] (by decide)),(inc h 4 1 (by decide))⟩,(up h 77 [73, 93, 13] (by decide))⟩,⟨⟨(up h 40 [48, 56, 8] (by decide)),(prev h 37 7 (by decide))⟩,(up h 115 [113, 123, 83] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 95 [93, 91, 31] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(up h 128 [127, 112, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(pinD h 1 1 (by decide))⟩,(up h 68 [66, 76, 100] (by decide))⟩,⟨⟨(up h 35 [36, 3, 99] (by decide)),(inc h 33 5 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(inc h 14 7 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(finish h)⟩,(up h 125 [127, 117, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(up h 44 [42, 36, 12] (by decide)),(pinD h 44 0 (by decide))⟩,(up h 118 [117, 102, 86] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(inc h 23 4 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(cycle h [2, 6, 34, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0x12223c0880f)) (leaf 0xfe1e43b857)) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x105603262)) (leaf 0x1da344668c5))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0xced96242)) (leaf 0x16e2bc548a7)) (.fork (.fork (leaf 0x1b21842c819) (leaf 0x1468dc)) (leaf 0x1fa3b4728cd)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a805) (leaf 0xb5d642c6)) (leaf 0x19a2b44688b)) (.fork (.fork (leaf 0x3202c05009211822008) (leaf 0x128e4a276)) (leaf 0x1fa3746685d))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0xe75c7250)) (leaf 0x1822e45a899)) (.fork (leaf 0xf21c434849) (leaf 0x1fa3ec7687d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x15229444885)) (leaf 0x1fa1f43685d)) (.fork (.fork (leaf 0x1821041f831) (leaf 0x117e2826c)) (leaf 0x1ee35c69897))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0xd8daa352)) (leaf 0x1762dc59833)) (.fork (.fork (leaf 0xc217c2e851) (leaf 0x151872)) (leaf 0x1f23dc74879)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0xc157b2f4)) (leaf 0x1822844c821)) (.fork (.fork (leaf 0x1a616c29813) (leaf 0x13866927e)) (leaf 0x1f23a4738a9))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0xf5de4258)) (leaf 0x1822fc50841)) (.fork (leaf 0x1de1c43782f) (leaf 0x2023e4788c1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(cycle h [7, 8, 71, 72] (by decide))⟩,(up h 59 [60, 63, 43] (by decide))⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(inc h 24 3 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(inc h 8 6 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩,⟨⟨(up h 44 [48, 12, 108] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 118 [114, 126, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 42] (by decide)),(prev h 1 5 (by decide))⟩,(up h 70 [69, 86, 102] (by decide))⟩,⟨⟨(low h 36 [35, 34, 40, 44, 4, 100] (by decide)),(inc h 34 4 (by decide))⟩,(up h 110 [102, 126, 46] (by decide))⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(inc h 15 6 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 52 [56, 60, 36] (by decide)),(up h 126 [125, 118, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(cycle h [66, 68, 82, 84] (by decide))⟩,(up h 62 [54, 46, 126] (by decide))⟩,⟨⟨(up h 32 [31, 24, 96] (by decide)),(inc h 29 5 (by decide))⟩,(up h 107 [105, 123, 75] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(prev h 11 5 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨⟨(up h 48 [47, 46, 40] (by decide)),(pinD h 56 0 (by decide))⟩,(up h 124 [123, 116, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(prev h 4 7 (by decide))⟩,(up h 80 [76, 96, 16] (by decide))⟩,⟨⟨(up h 41 [45, 9, 105] (by decide)),(inc h 38 7 (by decide))⟩,(up h 116 [115, 124, 84] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(inc h 19 7 (by decide))⟩,(up h 96 [95, 80, 32] (by decide))⟩,⟨(up h 55 [56, 23, 119] (by decide)),(up h 128 [124, 120, 96] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404807) (leaf 0x16a2cc1a833)) (leaf 0x2003c8760e81a02c038)) (.fork (.fork (leaf 0x17e1041f83b) (leaf 0x10e615266)) (leaf 0x1c234466851))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0xd45a1246)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0x1ba1842e84d) (leaf 0x14b8e6)) (leaf 0x1f23d4728b5)))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0xbb56f238)) (leaf 0x1ae2dc4c897)) (.fork (.fork (leaf 0xe21842884f) (leaf 0x130e5a27a)) (leaf 0x1ea3a4728e3))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0xee5d5254)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0xe21b42682d) (leaf 0x1fe3ec5f87f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0a813) (leaf 0x119802)) (leaf 0x14622c42883)) (.fork (.fork (leaf 0xaa13422805) (leaf 0x139842)) (leaf 0x1f23644c859))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0xdf5b724c)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0xea19431825) (leaf 0x18c7112ae)) (leaf 0x4007c8f61e83a06c078)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0xc7d8830e)) (leaf 0x16a29451885)) (.fork (.fork (leaf 0xae14c23817) (leaf 0x143856)) (leaf 0x1da3ac718cb))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0xfcdf23e2)) (leaf 0x1ca33462845)) (.fork (leaf 0x3c0400710dc1b034030) (leaf 0x3905a0ac15021012))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 12, 36] (by decide)),(cycle h [25, 26, 89, 90] (by decide))⟩,(low h 60 [59, 58, 64, 52, 44, 28] (by decide))⟩,⟨⟨(up h 31 [32, 29, 95] (by decide)),(inc h 26 7 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(inc h 10 3 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(up h 46 [48, 38, 110] (by decide)),(pinD h 50 1 (by decide))⟩,(up h 122 [124, 114, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(inc h 3 2 (by decide))⟩,(up h 75 [76, 91, 107] (by decide))⟩,⟨⟨(up h 40 [39, 48, 56] (by decide)),(inc h 36 6 (by decide))⟩,(up h 114 [113, 116, 122] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(inc h 17 6 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(up h 127 [125, 95, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 41] (by decide)),(pinD h 0 0 (by decide))⟩,(up h 65 [66, 69, 81] (by decide))⟩,⟨⟨(up h 34 [38, 42, 2] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 108 [124, 76, 44] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(inc h 13 4 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 50 [49, 58, 18] (by decide)),(inc h 62 7 (by decide))⟩,(low h 124 [123, 122, 128, 116, 108, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(prev h 6 6 (by decide))⟩,(up h 82 [81, 90, 66] (by decide))⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(pinD h 42 0 (by decide))⟩,(up h 117 [118, 113, 101] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(prev h 21 7 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 24, 120] (by decide)),(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c04807) (leaf 0x14226410819)) (leaf 0x2ec3d83f0770e41982b036)) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x109e0c264)) (leaf 0x19e32c6388f))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0xd1d9c336)) (leaf 0x3a05c0a914c29044028)) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x1546a1540)) (leaf 0x1fe3bc7586f)))) (.fork (.fork (.fork (.fork (leaf 0x12e07c0c817) (leaf 0xb85692d0)) (leaf 0x13225449885)) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x12d653278)) (leaf 0x1c237468861))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0xea5cd252)) (leaf 0x17e2ec598ab)) (.fork (leaf 0xde1ac3182b) (leaf 0x4007e8fa1e83705e07c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0x1822fc5c8b7)) (leaf 0xfe1bc2f83f)) (.fork (.fork (leaf 0x2002083e0780e018020) (leaf 0x11be3026e)) (leaf 0x1f23646a8c9))) (.fork (.fork (.fork (leaf 0x1521a414809) (leaf 0xdbdb024a)) (leaf 0x1ea2d44a835)) (.fork (.fork (leaf 0x380400610bc1702c020) (leaf 0x154878)) (leaf 0x1f23a46c879)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0xc3d802fe)) (leaf 0x1c62ac51883)) (.fork (.fork (leaf 0xea15429845) (leaf 0x13e6754e8)) (leaf 0x1f23c4748c9))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0xf8dea3d2)) (leaf 0x1ca334648c5)) (.fork (leaf 0xe21b434851) (leaf 0xc3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 11] (by decide)),(cycle h [12, 16, 76, 80] (by decide))⟩,(low h 59 [57, 63, 51, 43, 27, 123] (by decide))⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(inc h 25 5 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(prev h 9 5 (by decide))⟩,(low h 84 [83, 82, 92, 68, 116, 20] (by decide))⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(prev h 46 7 (by decide))⟩,(up h 119 [117, 127, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 75] (by decide)),(prev h 2 3 (by decide))⟩,(up h 74 [73, 76, 66] (by decide))⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(inc h 35 6 (by decide))⟩,(up h 112 [110, 104, 48] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(inc h 16 5 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(low h 126 [125, 128, 122, 110, 94, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(cycle h [91, 92, 95, 96] (by decide))⟩,(up h 63 [55, 47, 31] (by decide))⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 64] (by decide)),(inc h 30 6 (by decide))⟩,(up h 108 [106, 100, 124] (by decide))⟩⟩,⟨⟨⟨(up h 20 [4, 52, 84] (by decide)),(inc h 12 4 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 64, 16, 112] (by decide)),(pinD h 59 0 (by decide))⟩,(up h 124 [116, 108, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(prev h 5 5 (by decide))⟩,(up h 81 [85, 65, 113] (by decide))⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(prev h 40 5 (by decide))⟩,(up h 116 [120, 124, 100] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(prev h 20 6 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 56 [54, 52, 40] (by decide)),(forced h 32 1 (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1aa34c2a853)) (leaf 0xfe1ec2d83b)) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x11361f26a)) (leaf 0x1be3646b8d3))) (.fork (.fork (.fork (leaf 0x5209c11807) (leaf 0xd65a5246)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0xfe1842f857) (leaf 0x14e86c)) (leaf 0x1f23dc738b7)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x11d80a)) (leaf 0x1b22844c819)) (.fork (.fork (leaf 0xe214424811) (leaf 0x13466127c)) (leaf 0x1de39c718a7))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0xf1ddc3b6)) (leaf 0x1fe3045f8b7)) (.fork (leaf 0x1de1c43786b) (leaf 0x2023fc7c8e1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0xb355f2bc)) (leaf 0x12e23c44887)) (.fork (.fork (leaf 0x18e13c24847) (leaf 0x124e42274)) (leaf 0x1f636c6989b))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0xe35bf24e)) (leaf 0x1f22e45b8b5)) (.fork (.fork (leaf 0xe21a433849) (leaf 0x2bd)) (leaf 0x1fa3ec6d8bb)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0xcb58f240)) (leaf 0x1ca2a452885)) (.fork (.fork (leaf 0xf21842c855) (leaf 0x14968b288)) (leaf 0x1fa3b4758cd))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1308b0)) (leaf 0x360680c918c31044048)) (.fork (leaf 0xfa1d432855) (leaf 0x3a05406805))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(cycle h [41, 42, 105, 106] (by decide))⟩,(up h 61 [63, 45, 29] (by decide))⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(inc h 28 3 (by decide))⟩,(up h 107 [108, 105, 111] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 3] (by decide)),(inc h 10 7 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 47 [48, 43, 63] (by decide)),(pinD h 53 0 (by decide))⟩,(up h 123 [124, 115, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 76 [80, 108, 12] (by decide))⟩,⟨⟨(up h 40 [36, 56, 8] (by decide)),(inc h 37 6 (by decide))⟩,(up h 115 [113, 119, 83] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(prev h 18 6 (by decide))⟩,(up h 95 [96, 91, 127] (by decide))⟩,⟨(up h 55 [56, 53, 119] (by decide)),(up h 128 [127, 124, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(prev h 0 7 (by decide))⟩,(up h 67 [68, 71, 75] (by decide))⟩,⟨⟨(up h 35 [36, 39, 99] (by decide)),(inc h 33 3 (by decide))⟩,(up h 109 [105, 125, 77] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(inc h 14 5 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(start h 6 (by decide))⟩,(up h 125 [126, 109, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(inc h 7 6 (by decide))⟩,(up h 82 [84, 66, 114] (by decide))⟩,⟨⟨(up h 44 [42, 48, 60] (by decide)),(inc h 43 6 (by decide))⟩,(up h 118 [117, 126, 102] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(pinD h 23 1 (by decide))⟩,(low h 100 [99, 98, 104, 108, 68, 36] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(cycle h [2, 6, 10, 14] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0x3a06c0a813)) (leaf 0xfe1dc33857)) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x107607262)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0xc60cc12823) (leaf 0xd0599244)) (leaf 0x1ce2a453827)) (.fork (.fork (leaf 0xf61742d853) (leaf 0x14785e)) (leaf 0x1fa3b46686d)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x11b886)) (leaf 0x1a625449883)) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x13c8c8)) (leaf 0x1fe37c6b85f))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x129822)) (leaf 0x1822e454899)) (.fork (leaf 0x1d21c434849) (leaf 0x1fa3d46e87d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1722dc4c897)) (leaf 0xfe1ec3785f)) (.fork (.fork (leaf 0x3004004107c0e018020) (leaf 0x1378be)) (leaf 0x1f23646b899))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0xd9dac356)) (leaf 0x1ea2d459835)) (.fork (.fork (leaf 0x1c21842c821) (leaf 0x17aeee2a4)) (leaf 0x1f23d4748d9)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0xc257d23c)) (leaf 0x1c62ac538a3)) (.fork (.fork (leaf 0xb215429815) (leaf 0x13ae6e280)) (leaf 0x1e23a4728a9))) (.fork (.fork (.fork (leaf 0xea0d412815) (leaf 0xf75e725a)) (leaf 0x400608be1782e050040)) (.fork (leaf 0xe21bc34831) (leaf 0x5b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(cycle h [9, 10, 13, 14] (by decide))⟩,(up h 59 [63, 51, 43] (by decide))⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(inc h 24 7 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 25, 49] (by decide)),(inc h 9 2 (by decide))⟩,(up h 83 [84, 115, 19] (by decide))⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 118 [126, 102, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(pinD h 2 1 (by decide))⟩,(up h 73 [74, 65, 105] (by decide))⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 111 [107, 127, 47] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 92 [96, 84, 76] (by decide))⟩,⟨(up h 52 [56, 36, 116] (by decide)),(up h 126 [122, 110, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(cycle h [75, 76, 91, 92] (by decide))⟩,(up h 63 [61, 55, 47] (by decide))⟩,⟨⟨(low h 32 [31, 28, 24, 16, 64, 96] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(prev h 11 7 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩,⟨⟨(up h 48 [44, 16, 112] (by decide)),(inc h 57 7 (by decide))⟩,(up h 124 [122, 116, 108] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(inc h 5 2 (by decide))⟩,(up h 81 [83, 85, 113] (by decide))⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(inc h 39 5 (by decide))⟩,(up h 116 [114, 120, 84] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 58] (by decide)),(inc h 20 3 (by decide))⟩,(low h 96 [95, 94, 92, 80, 128, 32] (by decide))⟩,⟨(up h 56 [55, 52, 24] (by decide)),(filled h 26 (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404805) (leaf 0xe21a428849)) (leaf 0x1f61fc3e87b)) (.fork (.fork (leaf 0xfe1041f82f) (leaf 0x110e1a268)) (leaf 0x1e234464851))) (.fork (.fork (.fork (leaf 0xca0d412805) (leaf 0xd55a3246)) (leaf 0x1da2b4558a5)) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x165ec4298)) (leaf 0x1fe3e47b8d7)))) (.fork (.fork (.fork (.fork (leaf 0x1320840c817) (leaf 0xbc5712e0)) (leaf 0x1422644b889)) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x13e84c)) (leaf 0x1de3a4738e3))) (.fork (.fork (.fork (leaf 0xe20c414811) (leaf 0xf05d9256)) (leaf 0x1fe3045f8bb)) (.fork (leaf 0x1da1f43682d) (leaf 0x4007f8fa1ec3b85f07e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0xb155b2b4)) (leaf 0x3105209411822042804)) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x122e3e272)) (leaf 0x1ba36c6989b))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x12781e)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0xde19c31827) (leaf 0x2b5)) (leaf 0x1fe3f47d8bb)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0xc958b240)) (leaf 0x15a2a452825)) (.fork (.fork (leaf 0xc21642b819) (leaf 0x146685286)) (leaf 0x1f63ac718cb))) (.fork (.fork (.fork (leaf 0xee0dc13817) (leaf 0xfedf625e)) (leaf 0x3a06c0d019231044048)) (.fork (leaf 0xf21d432855) (leaf 0x1201c02803))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 20, 36] (by decide)),(cycle h [36, 40, 52, 56] (by decide))⟩,(up h 61 [62, 63, 125] (by decide))⟩,⟨⟨(up h 31 [32, 23, 63] (by decide)),(inc h 27 5 (by decide))⟩,(up h 104 [100, 120, 40] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 2, 50] (by decide)),(inc h 10 5 (by decide))⟩,(up h 86 [85, 82, 118] (by decide))⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 51 7 (by decide))⟩,(up h 123 [124, 127, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 76] (by decide)),(prev h 3 4 (by decide))⟩,(up h 76 [75, 80, 68] (by decide))⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 115 [116, 113, 119] (by decide))⟩⟩,⟨⟨⟨(up h 24 [20, 8, 56] (by decide)),(inc h 18 3 (by decide))⟩,(up h 95 [96, 93, 127] (by decide))⟩,⟨(up h 54 [62, 22, 118] (by decide)),(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(prev h 0 3 (by decide))⟩,(low h 66 [68, 70, 74, 82, 98, 2] (by decide))⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(inc h 32 6 (by decide))⟩,(up h 109 [110, 105, 77] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(pinD h 14 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(start h 2 (by decide))⟩,(up h 125 [126, 127, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(inc h 7 2 (by decide))⟩,(up h 82 [84, 86, 18] (by decide))⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 42 7 (by decide))⟩,(up h 117 [113, 125, 101] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 59] (by decide)),(inc h 22 4 (by decide))⟩,(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(cycle h [1, 2, 3, 4] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e05c07807) (leaf 0x15229c14827)) (leaf 0x1f21e43b859)) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x10c611266)) (leaf 0x1e2344668c9))) (.fork (.fork (.fork (leaf 0x5a0a412805) (leaf 0xd2d9e33a)) (leaf 0x3a05c0b015229852088)) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x14a864)) (leaf 0x1fa3e47a8e5)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0xba56d2d8)) (leaf 0x1aa2644a885)) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x12fe5827a)) (leaf 0x1d639471863))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x12a8a4)) (leaf 0x1f62fc5d83b)) (.fork (leaf 0xe21b43282d) (leaf 0x1fe3ec7b8ef))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1fa3b46e8cd)) (leaf 0x3f84007f0f41d83703e)) (.fork (.fork (leaf 0x18a13424845) (leaf 0x11e635270)) (leaf 0x1f23846c899))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0xdd5b324a)) (leaf 0x17e2dc53837)) (.fork (.fork (leaf 0xea1a432863) (leaf 0x1857032aa)) (leaf 0x4007c8f61d03605c078)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0xc5d84306)) (leaf 0x16a2a4528a3)) (.fork (.fork (leaf 0xb215c29817) (leaf 0x1428d4)) (leaf 0x1f23a464869))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xfb5ef25c)) (leaf 0x1ca32462885)) (.fork (leaf 0x1e21c428831) (leaf 0xf3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 35] (by decide)),(cycle h [19, 20, 83, 84] (by decide))⟩,(up h 60 [59, 44, 124] (by decide))⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(inc h 26 3 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 2] (by decide)),(prev h 9 7 (by decide))⟩,(low h 84 [83, 82, 88, 92, 68, 116] (by decide))⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(pinD h 49 0 (by decide))⟩,(up h 122 [124, 126, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(prev h 2 7 (by decide))⟩,(up h 74 [76, 66, 106] (by decide))⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(inc h 36 4 (by decide))⟩,(up h 113 [114, 117, 49] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(up h 127 [125, 123, 119] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(cycle h [102, 110, 118, 126] (by decide))⟩,(low h 63 [64, 61, 59, 55, 31, 127] (by decide))⟩,⟨⟨(up h 34 [36, 38, 98] (by decide)),(inc h 31 4 (by decide))⟩,(up h 108 [112, 124, 76] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(inc h 12 7 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩,⟨⟨(up h 50 [49, 52, 58] (by decide)),(inc h 60 7 (by decide))⟩,(low h 124 [123, 128, 116, 108, 92, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(prev h 6 2 (by decide))⟩,(up h 82 [81, 84, 90] (by decide))⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 116 [124, 100, 52] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(inc h 21 4 (by decide))⟩,(up h 98 [100, 114, 66] (by decide))⟩,⟨(up h 56 [40, 24, 120] (by decide)),(forced h 56 1 (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10b109) (leaf 0x1ca38c32863)) (leaf 0x1fa1f43d85d)) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x11562326a)) (leaf 0x1ee37c6b8d3))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0xd7da834e)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0xfe1842f81f) (leaf 0x14f8ee)) (leaf 0x1f23dc7a8e9)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0xbf57723a)) (leaf 0x1822844f899)) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x13f8ce)) (leaf 0x1f23c4748e7))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0xf45e1258)) (leaf 0x1fe2fc5b83f)) (.fork (leaf 0x1de1c437867) (leaf 0x2023f47c8e1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740c815) (leaf 0xb4561234)) (leaf 0x15222442809)) (.fork (.fork (leaf 0xd212422809) (leaf 0x126e46274)) (leaf 0x1fa3846e8d5))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1288a0)) (leaf 0x1722dc54899)) (.fork (leaf 0xe21a432849) (leaf 0x3f43f87d8f21d43685d07a)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0xccd92242)) (leaf 0x15a29442825)) (.fork (.fork (leaf 0xf21842c849) (leaf 0x14c69128a)) (leaf 0x1e23b4728cd))) (.fork (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x1035ff260)) (leaf 0x1d63346588b)) (.fork (leaf 0xea1942a835) (leaf 0xb21240c809))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 3 0 5 (by decide)),(cycle h [49, 50, 113, 114] (by decide))⟩,(up h 62 [61, 46, 126] (by decide))⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(inc h 28 7 (by decide))⟩,(up h 107 [105, 111, 123] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(prev h 11 3 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 47 [48, 63, 15] (by decide)),(pinD h 54 1 (by decide))⟩,(up h 124 [123, 122, 116] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(inc h 4 3 (by decide))⟩,(up h 80 [79, 76, 96] (by decide))⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 116 [115, 120, 124] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(inc h 19 4 (by decide))⟩,(up h 95 [91, 127, 31] (by decide))⟩,⟨(up h 55 [56, 51, 119] (by decide)),(up h 128 [126, 124, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 74] (by decide)),(inc h 1 2 (by decide))⟩,(up h 68 [66, 84, 4] (by decide))⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 33 7 (by decide))⟩,(up h 110 [112, 106, 126] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 92 [91, 84, 76] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(low h 125 [127, 121, 117, 109, 93, 61] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(inc h 8 2 (by decide))⟩,(up h 82 [86, 66, 18] (by decide))⟩,⟨⟨(up h 44 [48, 36, 60] (by decide)),(inc h 44 5 (by decide))⟩,(up h 118 [120, 114, 102] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 21] (by decide)),(inc h 23 6 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(cycle h [4, 12, 36, 44] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x32642558cb1193533566688cd519c5336666a8cd9126933466738cd1122533566688cd5122d339e485890d19cb01fc3e64ce3926225144a38c1f125533466688ccb120533466688b8d11e533466668cd111c533366708ccd11a1338646488cb19bb01743e64cdb99ae336c4cd4cd7931e32bc4c84cdb99b6336466a898b12fa337c66b8949126624d449089150152242a66bccd319b633346688b8d19aa332c4c58cdf131a25e44b1896b12b6335c46888e319ba23cc481891699bf25fc4be8817127533766668cd1171a332c4be895b12ba25444a2893119ae234447188f31206244c48580d30f99335e4a8897d119203543e64cdb99a6336c4bd4cd392de329c4b84cdb99b6258c4b64b87970e252266cccd519b2246a66accd51996241266accd5171a23d266accd119aa239266dcccd19b533466668cd111a533366668ca3117d33366668ca1199222a445588a11146224c43f88790fea21ea66dccdb19a2335466c8ccb171a25845c3894912be254446988e511ea241448d8935122a245c485890311e6238c46888c901ae1f325c3ccd9199a328c6688cd5171a332c60f8b87199e24644548933117e252c469892f11ca245447a890499b33364665890699b333645c688f699b3335466c88e699ab334466a88d699a3334465188c099a3333466888ae999b3284666889499432234650888e999f333c49d4cdb99b6332c5c68cd919aa328c668894d129e24ec60f8933170e246448388f711ce235c46088ad199f228440088a2970f24ec48588131219307e49d8921102a248a66dccdb19aa33646658b8d1946333449b89391242248c60f88c111ae239c47b89071232246c485890511ea239446988bf170e225445480ab11412e1e4468b87111d307e6688ccd115a22bc4518895183e223a66dccdb19962e3466c8cd5194633446668cc9123a247c485890711ee239c46a88d71192230445688af1142225c007887910fd33566518cd51185328e45b8ca31171336e6658cdb1211332e47d8cad11f9336e5c68cdb11f12e364758ca511d9336e66c8cdb11d1336666c8cd511b2236c46488c3116e2e3445c4cdb99b6336446e4cdb99b6332c4634cdb99b6333c45a4cdb99b6334c44f4cdb99b6335c4454cdb96f22ddc43b4cd9999633544624ccb999e332c4594ccf99a6333c44e4cd399ae334c4444cd796ee2dd443a4cd5999633444584ccb999e332c44d4ccf99a6333c4434cd396ea2dcc4394cd19996333444c4ccb999e332c4424ccf96e62dc44384ccd999633244414ccb96e22dbc4374cc996de2db44364cc796921f745a34cbd997a29c2662ccbd14dd330e65e8a6c998332f45354cbf94d232f63ea8a6699770024421800a99730024420800a996f002441f800a996b001441d80069967001441c80069963001441b8006995f002440d800a995b00144088006995700044068002995300044058002994f00044048002994b00044038002994700044018002994300043fe8002993f1f7c3eb87ec993b1f743ea87ea99371f5c3ef87e899331f543ee87e6992f1bcc0054c958de2002a649c6ef00153246376800a991f1bac0054c8d8dd2002a645c6e700153226372800a990f1b8c0054c858d7a002a641c6bb0015320635c800a98ff1adc0054c7d8d6a002a63dc6b3001531e6358800a98ef1abc0054c758d56002a639c6a9001531c6353800a98df1a940054c6d80161a8c0044c6b80161a840044c6980161a7c0044c678cee001a632c675000d318e339800698c319c40034c5f8cde001a62ec66d000d316e335800698b319a40034c578c8e001a62ac645000d314e321800698a319040034c4f8c7e001a626c63d000d312e31d8006989318e40034c478c6e001a622c633000d310e31880069883185c0014c3f8a66000a61ec4d9001530ee26b800a987313540054c3789a6002a61ac4d1001530ce267800a986313340054c2f8996002a616c495000d30ae2498006985312440034c27891e001a612c48d000d308e2458006984312140014c1f88ee000a60ec3990011306e1cb800898330e540044c178726002260ac3710011304e1b7800898230db40044c0f86d60022606c3670011302e1b2800898130d8c0044c0786c20022602c35f0011300e18b800498030c540024bff862600125fec31100092fee187800497f30c340024bf785d200125fac2e700092fce172800497e30b8c0024bef85c200125f6c2df00092fae16e800497d30b6c0024be785ae00125f2c2d500092f8e169800497c30b440024bdf859e00125eec2cd00092f6e165800497b30b240024bd7800a0b1c0034bd5800a0b140034bd3800a0b0c0034bd1800a0b040034bcf800a0afc0034bcd853e00025e5c29d00012f2614d8000978f0a640004bc5852e00025e1c19f00012f060ce8000977f066c0004bbd833200025ddc19700012ee60ca8000976f044c0044bb5822200225d9c10f00112ec60868008975f03d40004bad81e600025d5c0f100012ea60778000974f03b40004ba580e200125d1c06f00092e860368004973f01ac0024b9d80d200125cdc06700092e660328004972f01840004b9580be00025c9c04b00012e460248000971f011c0004b8d808a00025c5c04300012e260208000970f00840004b85803e00025c1c01d00012e0600d800096ff00640004b7d802e) (q (ReplayFast.packedGroup 6 0x326a6e3c1b103bd371657d8cb515f9370e23c8dc189c214726dfc4c50b1e17226dec38306d136ee11582569a371f4c085824c9b6b116460c845c9b4f06c40f04db98f960204092801098ef1a04628c70d0f21318639086850c6931363d687e09b3b148464f4d9b8cbe367a62ccce5093a36b606f8c4780aa1f2a6cac76110ca1d726cfc6630cce1f645f2c2b506a12e665cc8da917ca0d426abccb70dfe355a6c5c225043e089c6c58d9f1b2a1b4c6234c1398263272623c10b0fc21f3c39887b30e461d943b4883d188e13cc6d68d9118b2366c6ce8da30a25367627980b11b3a144a623c24d0fc21ecc39187cf0e621da4623869b0ba5311e2798c4698b31f843b68c590f5a1a341a94da18cae192c64d4c478fc21f3c39887b30e461d943b48dad188d31663f0876d0f5a1a3462c83570f3a20cc38387da988f311c41e87e10f6636841ab82b51899368665b88330fb61c1c35685d7056a1f62623c83d0fc21ecc1a98351188e31363ec86570c96326c3b6868d0f59311e65b8391188e1ab42f68c4c988f1bf438583e0989b32dc3568c4d0fb617942f387cb005e0a02626c32706461e426cac245035a1f843e787310f661c8c36987650ed220f42798d951b2213cc2898da3097236740584da3805a11fc3e54d9d810201cc04187cb08fa1f6415a847f1b5202ca6c8c6491b21355e2f286ac9b530d4c1a88bf317f232626cac7230f9e14ec6ca856c9b5b1f3c29d8dad0ad9367e6c58227043e08943f087b30f9e1cc41108d9f035236a46ab88450dba36743ec876b1b461eba6abc7e10f9e1cc46ab87b30e461da46268c9f0fc21ecc3e787310ed61ebc3898717190e1eb4623883d0e4636843ec86570cc6042c3ce8c59193614ec2b684a90f9a01ec05b4c4d8fc21ecc39187cf0e621da441e850b189a15bc29d8c610e2a1c646c88da10fb2314432b8c7698a3042c3f0876d0f5a316434683570f2e0ca43e64da1870e36826c8c7e10f6619546c84c618f9e1f84398850b0ade14ec2b487b30e461da441e87a90f5e31846288d9b0caa195c3ec810b1b72145401c80b11b4e02ca6d9c2b507c20d4422387911b5f1c3c1d487da9b530e246d487e11b5e1db46d98c9f0f9e36d429d8d1b18ed36e63f087a9066a0ad41a94c778fc21ecc39187cf0e62326c626876918ee31ec62887a8989b1f843e78c4d188e15a463f87a89a3736a43f08db3193e1f3c3988d1b0a1615a268dc7cf0fc236bc3b68da91b66327c6da853d0a7632e43b8876f0f661c8c398855b1a361b1c3b44db7982e306c1f34d1b8fc21f3c398883d1b36195432b87d9021600d405980b11732338c051809d03a207540ac84271a361064006814b02922ed410a8bfd18020d5a6dac7e10f9e1cc4285856e9b671f843e787311aad36be6d487e10f661f3c39887af1b5e1f6c6d98d57193d36ce38a8719071236c61f3883507c536be3d987cf0e6236bc2b78539193e1c5438c838907ce1c3c1d18d789b5f1f3c3988c7f1aae327a6d6cc230ab136ae6118c9a9b531f843d987cf0e621dac3d78713190e1c5c1c483e7074635e2628c7cf0ade15a429d8c511935369e5cc8ce29b3f1f843d987230f9e1cc43b187651b3e06a43f087b30f9e1cc43d7885d0fb21b846d18d9c9b4b1a2464d4da38e261c5c6d0c2b507c5367e3e787310e461ecc3b2876b1b3b355c3638c9e9b371f3c32d864f193614ec252856c9b33355c6cbc50b193d365661185589b2712a42b64d9199361a246c7c76d0f59363636386d3193d362e2c485770fa6087c3e74d89843e08dc6874d878746069c1f04d858e761ccc3e784150fc1360e03d81d69b030e241c58d7f8902144a6bec3290f9935ee27d84e3193d35e639187989aef00a46bac081016135ce1f683f50f3135c627684dd193d35be19283549adb04b40c44d6b885e1df43f04d69831e359e0b08165193935963e88777097a169a6b1c6610cbe197405880350fb135863e686830d02038c6afc05b0fb5357622f87e09ab70bdc1768c989ab311743f04d578f9e140c29c856e9aab1f4c08185c89aa704140848d518b921f4a6a7c76310c61d826a6c2890fb1352e5b58b7a995732ac5634d4999562b126a3ccab158535166558ac0970f2e1c4fa4d43970e27ca6a0cb8713e134fe5c389ee9a7b2e1c4f64cdb99b626a266bccd7133134ee66b89969a73335c4ca4d3799ae264a669ccd312f134d666989769a67334c4ba4d3199a625ca66cccd912d5335666a895899a333444964d2f99a224aa673cce7122134b6673890e9997332c4804d2b999623fa5c6cb8d11e134a65c688ee999b33344704ce199c2233a693cce11199328e65188bc9a4b328c45d4ca19942224a691cca11121332666488809a43332443f4d1f96da21aa68ec7df0efd346e3ee84169a331f541374d178faa09b268ac7e10772103c22f4d138f9600443f780129a230f2c22a835a9a1f17443e94d0d802a1f2a685c1fb0f9d342615a83a303520f82683c5890e461d92682c7dd0e4a1002681c58d1a031c8c3ae4cff8b0633f6398875e99f70d445f4835499f3027c03d82f3016d33de28c8cf58a0a143c64f4cf38e461c940ed4cf18ede1e52677c099004e02f2676cb7d0fc533ae1db83bf193933a603d81da99572af46558abe970f27a465489ea99b333544ae8cd9170d338e05080a30f9e) (ReplayFast.packedGroup 6 0x261c66f89409993334c4c48d3512c625a2667cccf183e34bc4a14ccf999e32844538ca319c233345c68ccb19ce307c4934ca19942332468f886910ce348443c87f110f5334e669896319b13d8e7b187d11eca1f4c527822714993d8e7b187e1149e16f45264f65949e3a0c5264f63949e39fc5264f6195ba32c456f4f5f8f9a2c1c1958b049ebb2c7c65b8b209eb72cb47818b2a9eb32cc465d8b329eab2d6c5ae8f551eaf1de43e84f5596ba397c5ad4f5396961c945a64f5196a236145a94eaf8dba3aba7a7c32906561e527a6cc9d1bda0de41f14f4b83720762629c75f18a617ca7a4c5931ce13d1e24b8c9a9e8b37b46ae4bdf8f9a038c06f880f06a20d5467d8bdf180232627a1cd850e6235627a0c14302761f8a79fca730bb629d279ec7cf1e77024c04c87e29e733a847254ebf89d2144a6bec7390ec53ade15a82ad057a3adc3e68109065635f477787ca9afb1f343ec87db191a325c2ec861119ba01ec06f4eb7855a0af46468c97192a3adc75c879519ba1f2c6be87cd02123afa5eacbd717aa2f4476a4f378f9e2fcc5f881f29e6b13a46c04f338ada1f3a798c7d1097615046f44f2f88fa1f2a796c7db0bb212243084f2b99322fc42134f2984a21f4a793c7cd19ba122471c80790f953c9629e81c30f9d3c8e08d812b1bd93c865b28b669e3f1f8471f8ef70fa616fc1284f1d84361f4278bc5410a763c5c3e74efb80f63bea78dc13702661f8a78cc2790fc53c5e3e882350386086a726c2af1c993c5677583030eb93c4e0eb81df07f606d464c4f1180ee03945d281d89e1f05e40e78e389e1b069c08e818e9e1706a41d1818e9def3bdc3f04f09824a01540c84c0f87ca303c1f04f07935614344d64f058a121f92752cea5031d3b8602d8ee09e070e3c36f87d89e031fdc0714eff8fb6183c42d860c9dfb0c6c1908c989df700d40584ef988de1f2a77bc7311dd93bd66c28eec9de71cfc7764ef199463382777c7cd00aa3afa776c7af0fc13bae17f835098c3178c6304ee9836239b2773c11d03b93b9653985e914e93b8e5408a8304ee09ec3f14edb856a3b6a770c7db19ba01543088edf8bb21f2a76ec7cd0fa23a3476a843304293b6e19d82eb06b13b660d881de9dab1f347468ed49daf1f3417a8ebd1dab326403b80e49da70bac1a94ed186aa0d4417a8e9e9d733ae475b4ecf8fa206ec063821c9d9b0ad475e83509d971f447468c9903760852764c07701123a7a763c7cd1c72038c0448e8c9d8b12942538c9a9d87062c41281909d83015c75fc0851c713af617582f51d193aee3d887e09d731f6c42486149d6f183c3ed4eb58f561f82759ce391d6302143e54e7d8f9a01dc06480e49d073a0c73e4eaf89d63ab623e85129d570f941f08c19181e3272754c3f507da1e5a753c7db05261fec14a4ea58ff20632751c6e10db20f9a750c5af0b6e1f440d887ce9d3f0ccc19b8c989d3b1f3c2b7884f0acd3a6e2958521034a063a74cc0550236062274bc5d10ba6041c12b4e9587fa108c6ca4e9380e6076a748c4810dba144a6c0c3871b021f62747c10306520392746c0c7019a3262745c65f1b0a1d8a744c13f026a3272743c1b103b93a162fd85ff0fc93a0e11b85b10fa13a061948e389cff08cc12087d31cfb16e43e74e7b80b6037a73cc7e10b4214942cb87af0e5a327a73bc76f0f6635e273ac7d30456093a739c64d0cb2326a738c7d3020a0932737c7c30e061e42736c11d03bd39ae09c813d0fc539a62d785ce9ccf1f3c0e181fa9ccb0a3c3ed4e63828e3272730c0550652037a72fc77108721f8272ec6d91b0a1d9272dc4810a29396614887da9caf1f842d7877b0f5d394e72987f31a1939566c284090ec9394e3e58b9b1746004a728c0e90f99393e3328e3a9c9b18a43ed4e4b83f21f3a724c2190fa1391e08f81889c8b1f6c133828e9c87049409487cb1c8311e42894e3f8fc21ee439885b70f5d38f63f0822b0812356271dc6d70eb938e606f87cc9c6f0e9c0c44e358fb61bdc64986149c67139c29f85589c631f3c29b85bb0add38be115821f045a1f843e8876f0f5d38b63f0876f0b5e1ed43d74e2b85021f62714c22504ad389e38a8713193d38960fb87ce9c471c5c38c8c9e9b2f140c6cb4e218c5618b41f04e1f8fa61f242e44e1d8bb211ba70dc2ab07c138660d483a307c1385e6f683e69b331f3c6cc856e9c2b1c8c3df875c9c2706a4708c3a30311383e332830b0fb133f63db8cfc9c1b1f642ec847d0dba18742f74e079c0e2baa705ce0715d938267038aee9c0b38145944e0795ce32cc5744e05964a32e45934d9d8a4a3672701c33306320d5a700c22b0f9e08ac11282330fa214dc2b64dc59b8a2bfa6ffcdc5160137f66e28b029bf72c3c1a08b109bf32cf41e28b3e9bef16b42d785b10f9e1f8420481f49beb1f046f9875c980b0f841f28c051bd937ce391872503ad37c61f48ded1bdf32dc1b44ded87720ec464e4deb8b5e17426f4c5a70fa1379e0fe87ce9bcb0fb40eb4de38fc211646da83b9193937861f4882107c9377e15683549bbb1f64142882f050d376e17d82f1193137662d685d09a9f353c3ae8c790d96327a6ebc2f905de32626eac42d08721c343e08d789ba71f4c3dc8dd18b6e17426e7c7e117d22fac22e4d018f8234026e6c50d028a1f3a6e5c1910412077a6e4c6790cfe))) (q (ReplayFast.packedGroup 6 0x3d4a702caab1ea53f6e5468a98997b32f453f4fe19fc23f6a694ca0f14352e1e4ec8b86999f27646674cdb99b6272269accdb138d335666a8d349de33bc449e4ccd999a34a2691c8791a45331e43c8cc69fab3f547024f5d9faa2c5a7b0cf61162538167b08b14999b33344934cd1999a3342778cccd1de13d565ac8f549ea32d147a84f5996363d627e9cad51fa53d6e5698fd299572aec6554f53957232aa6a4cab71a91351e55a8d469a8b2acc6a24cbd94ca32f2662ca631989330e5308cc29983297c6604cbf94ba32fa7edca3f1fb53f7651e8fdc9fbf28ec7ef4fed94723fb27f7ca371fdd3f865138fe09fc728947f14fe594463f927f8ca211fe13fce50f8ff2970f27945c34ccf93ce2e1a6a1c9e31a8535064f08d409a7f277c69f4d3d93ba34f269dc9851a7534e64c18d389a6f260469b4d3592d234d2699c9671a6534c64b28d3099a333446674d29927e34a44924ef19a5224a2650cca11de1352e5b48d4a9a47219c6914cc790d2348a7a8cf51198e3d4a7accf591eb6381458e8f5c9fa73f4c7e74fd59faa3f427b0cf611ebd3f4e7e98dfc9fab3f546ff4f619ec237127e9cfd315f13f567ea8af69ec33d8457a4fd39fa638227eacfd51c153d867b08e069fa72b6c7e94fd595b23f527b0cad71ec13f6e7ed8fca9fbb3f747eb4fdf9fbe3f627f6cfed1fd53fbe7f78f62970f2e1c7e64d439a863f9a6a0cd411fd134fe69f8ff49a7b34f47fb4ccd999a339a694cd291a5933366668cca9a5334a46954ccd999a2e32694cd2911be349c4528d249a47348c68f887c9cbf397c7ab4e979d2e40fa76bc2eb1dad3ebe0f38fae9cf3148473c4dc1806a3702740c4c71d013a3e74787cca0270e848094f9b89d23e6a7dbc7031f6d3e662408f989c8704747214e699cd21f4a74acf031d2931866588c609b7b32dc6de4dd99bb21f4a6dfcdbf0fa5336666c87cc9ecb3d943e64f778ee23dda6dacdb50fc141ee10e87d0a0f3085c3e85077995e045283ac1f30f9d41ce22c87e0a0e316ac3e8506f8b9e1f4a654cca90a6941b62e687d2a0d7172c3e950698b461f42833c5a50fa1419614187d8a0c71ea43f0506180261f2a82fc5690f9d41762d487d0a0b715c43e750598ade1f3a82bc56b0f9d415630987daa0a732bc26d4ce38122338a828c5f30fb1329e65380f6a09f116c3f0504d842a1f42825c4610fc1412630887daa08f18543ed50458bf21f62821ccb70d5932966528062a083093c3e9503f84aa1f4a81ec24d0fa540ee12987d2a07311d43e5503788e61f2a81ac0e30f9940ce07287cca063039c3e6502f85261f6a816ccb105b140ae14a87daa05303843e6502780221f2a812c5f70fb1408e2f887d8a04317d43ec501f8bde1f6263fcc9118fd40760db85470f9d406e3e88c33186a16a280cc51d1b8611fc0585017824a062280ac2ab0fb1404e1918448a0230ab41f0500f812201cc05b500d8c161f6a805c081005602c26b5ce5f1ad61f42804c6d50d92327a803c08f013e3262802ccb10c69400e10f822b1f0b1f443b787e098ff31fc7c2500199720dca7ffcca903413ff615683509ff7149437d85309ff30fa46f08f031c81328665088a69fef27dc4fc4ff593ee27ea7f9ca2914553fc65148a2c9fdf29045214fed948229127b1cf6314a13fae7b18a529ec33d845704f5f9ebe2c227f4c9f713f93f9e4fb89fe9fcb28a45174fe3945228c27f0ca2914653f7e5208a469fbb29045244fdb9482292a7eccf6314a93f5e7b18a569fab3d845714fd39ec22b927e8cf5f16153f3e7af8b0c9ebb3d745914f5b9eb62cba7accf5916693f364fb8a009f973d8c52c4f559eaa2d7a66bccd7134d3d4e7a98b4e9ea33d445aa4cdb99b626e27e4c7d10e5a16bc64f85250b4935fe2c58d7e9f8f14a42918c9e9f8b1c1c6af4fc3822e048c64e4fc187c20f9c1508bc30fc52fae5fb8beb016d3efe0b1804d1d85370601580391b821f2a7dec65f0b061d8a7ddccdd00b601543ed87cb0bb21a043054fb98e0a1c046af818a9f6f1c143808d5f03113ed623384650fc93ece01a80370bdd3ec602d83ad03113ebe3e8809f03d63eb674682189f570ff41f6875c9f531f3418f80cd01c93e9e0eb8de507fa1d727d2c4f109d21f2c02a8d6c9f4702240ed4fa189e21f2a7cfc50109ce327a7cecce900f6078c05b4f9b89ea13c46238e129f3311f424187cb1f2f01e40584c2f8a2a30bc2894f958db2144a759c7cd19ba12247594f939b2e327c27085169f2331fc64f4f8f98fe30dc64f4f8d843e09527c5c6d90dc20f827c4c0fb016e2eb412b4f878a2614743638f859866327a7c1c7530e9e144a7c0c7010fb53dfe085835097cb04145f24f7d89e213a427a87cb00aa062a7bdcd970a393de63f0842d0fa13dde6c2844d0f613dd607f8f7380f602c27b8c1250f953dbe23887ca9edb08b42df87ce9ed71f3c64f8d970a9215ba7b4c4ef09d2075a753c7db063a3a9c7b3c28b051a1f8a7b2cbfb1806039a66ccbf91802039a690c12503c1386631386231c31337e3e68e7d01ca34be0688c9899a711e423f847d0fb201ec08083010161328e0d881bd0f9e16043988ce19b2e15ba664ce9f0fc1333e667894099b7336c66bccd7199233446738ccb171a33346708ca31942229c4508cd3130e25f469780ad124133266648cd519a6) (q (ReplayFast.packedGroup 6 0x1f6436e8481185e145426284c70f9a0ca45ef8cdd06aa2ffc1a88d9b0fb21b74240907d1dde016c3e587db0bb213dc8288c85193e1f643ed87cb0bb221443e086f70eba314c3c787211dfe17f464d8cad1bad347e26284c70f9a0ca468f908700ee40cc5d18ba517aa1f4415a8d2d1a4e366c83e885102523bbc0ec87cb07f211e48488f0306ee3a5428a87e108523f6464e816b1b9a41da848c2b507d2342484850958bb238ca83ec3a320f93fde3ec847b1ddb176480f507d898a131c3e6832920fa3bac3ec908707da21447768f37189e0ab43ed87cd06523bbc08e87cb1fee3792627c35106aa2ffc6ad4eed9dd63a443ec507d898e1f34194907d1dde1f2a7e4c6c51f91423e0d981dea127349c15a83511bc2424c847507d874641f27e4c6d1193d347e69382b517fe0d4467d8d1e9e6f1f3403b9033174a076a719cce5010a3be260ccd9b1bc20f846078fd918323c0c1c08fc3193a1f847d58cff0f9e3fe60d981dca0fb41f415a84c70f9a0ca46cd82bd0fb211ec15687db0bb21b7480f507da0fa131c26287cd0652366c84388511ff20d441aa8bdf089e2ffc3f087b921261f6471986dd1f5538ce23d87cd1b0e04740d386dd21120e0467f8ce51d561f3c0d981d8a1270e3476b83e10fa206b45c6507d88f213143e6832910a2131c74885130fb23c0c6938bff20fa424c3e84e7d9876327a7a3c49f1e8d3fde2ec847b19ca021477c84891fed3d5e7bc8d0e9e57022479550878746421a735c37506fa3272843c7cd0652131c8438eef0f95421e84384c50f9a0ca473588511eae131c62c8e7d1c661f6423d908917be0ab470387da9c670fb419482ff1a4e0e445ff87230ab2047441381e1084e01dc0448bf1193139f64289082a0ff1b6c6bf508999ba016c02a9088a10f131c3e68329210e3bbc3e55087898e21442628f570f9a0ca47358eeb0fb23a448438d810f9a0ca40d3907f023a40440c987db104612243868530a10f1f341948c591dde3fda70ece1d0f9539ae3e68e6b210e1f4426287231eae214424e8e7d1c66131c3e38f371cce1f643e683291b3634b46a78cdd00b63fec3ed4e7d8f9a0ca42638e7d1dde1f2a63cc75d18f21d8a73ec4c7098a1f341948d9b1e6e1c8c84387d11eae21446b5849d1c6639f43ec87c11f9141fe66e847b093a1f34777805b21133be42ec87da9f9321443e683290e46131c6cd86dd0eb939f669382b517fe3fe41a88cfb089e0bd43f08c990f72365473e87630da63f2279bc4c50f9a0ca439190870fa23d5c42884c71ad6316477785590f96407429f85410a6e3cdc3e390831cce04743ec8d2721121f842d78b8d034a3ec43ed907f1c4e3ad47768c4f0d1a326c32d86d90eb942263e784291d92114c225908921013cde3e58851098a1f3419484c71b363fdc3ec8d27056a424c7fc8f03089e36543f04ff78f963a4423d811d034e3fdc79b8188a12713143e6832910a2131c69382b51a123fe4848cb8d211f113c3f0508d8cf6422e386879c9e6f337477c4e6b8f9601547354e678cc638ea843d087098a1f341948723085a1f843e0843308623d5c42884c71b361d8c6c287310f9e36247338eef0f9539ae0428e80a1130fe47448d0a9e030ad43ec4e678f9e1f34194849d0ab206c483e87d91d5e399c744812307f201ec0f0507d856a3b5c1a850878e4610b43f08f5710a2421c83e87cb1e02047c7ca86d90966365283ed087098e13143e6832918b21c8c3e08433085a3d5c4288d6b210641f4028804d00b61f6c703907f1a4e156408e8ed7037a42241a887cf054636247358ed507f602240f04e6b8f9e0ce47358f36a1131f8471f85391c4d421e26287cd06521c8c3e08f5710a2131c6cd875d1e06421c3e58f0100aa047c6968e910fb1421e26387cd065231647ab908720fa361c66e805500b60ad43ed87d91c3b11ec70e5087898e13143e6832910a23a443ec82b506020d42665c68f199542165fb8de6a10711e47ca5081823a078283fc7271aaf1b2c6ab507da06a08440c5881d03193c0678087cc9eaf13c43e587cd098e0ca47774f019e020154108818a9a3f0bd464c4d2584c240b2693c357105a0d52747c2631bdd3c063e68329098e3c047474b8d8b5e3d026e2cbab017e37127a0c7b91a1d381e3ec86630fb2176436b847b1c0d3c6e78d8f41193941d65d28b9f20e934ae39686c50ebd3f2e3e88d6b1ef23f2a665c68d193534b63e68329056a2f7a673c1a504ad3fde0d381891f6201543ed87cb0bb21f647fac2b5071a0f827f4ce8d20f53f9e39687689ec73d8c3e64f798b5a16dc7bc4fcd82b632727b1ce4d0c3e357c5ef4feb8fc216bc3e84fd987ca113c1aa4fd7855a2f7a7e5c53720b93bae15a8eeaa09340348248c4318b6326a703c61f203d382e03a80871931382674f8dc59ab60d5a710ce2105721f626ffc7db0d02189c8064db79b6e0e6c0c74dfd95222a8265fca7715093fbe7f78cbe9fe7284c7f94d3d9a7a281a668c9bd139d34de4d089ae9a6334c469b4d9f8cbe367a7c6cf8d0fa532866508cd09ebb32847ae4ef199423bc2666cca119993d7e2e287809fa3090c1394fcf879200f266ac3c904e133466688cd49ebb33444ab4ef19de22552666cccd12a93d567aa8b629ea32d047a84f599eb22cea7e9cfd31eb93d6e7ad8f5c99572ab46554f53955a) (ReplayFast.packedGroup 6 0x1f442d7876f0f2e1c946798f69203a3e4482e90931b393e463f087d10ede16bc2c88e0f0e9e1d040588e2d1b463e4428b51a388fa407a8d0c31f065e401a8cfd0d7016e1984706519d80b638e28cdc1e3016d39ee1988e7aa333077c0ff818ea32f383c32e83529cf31f843e890671bd2367438c8e78a2cf0e148b35195824e464e08c8deca323058408c8190a2a7454c28d518f8fc210240d98f44a31b3c0c1f4518b981e0f941be914aa31304648a55187a19e38aa8c2c4f70bca410a6ccc5750a6e36627fcc1191ff143263e881bf2191460e3e785810e8641628c0c2ab074e0f8280dd003043e406a8bfcb990165388e7118ceaa2fb1604398871f0ed145ee539826914e945e603981df174202da85ecda308fa42f4058517789e2454280dcf91203638bc8bacc83193d45c689d9170a2e72a744188a9aa2e313c428b516f8242075a8b6c7db0912448a8b5ca730bc229d28b4c6cd0bbe410a68bc7db0f9617a468b516786f632728b2c11d03ad44e601a9138a2c7080c72851619d6a31f4626515f8d861b3c64f515d99ba447c71c515b8fa606a481e51598aaa1e428abcd970f9d455680587d8a2a7212c28e51518aea3dea691d0030f2d338e2548ce2998f331c2358d22a29f3a348a3514d8a32214c289514b983632728a4d0d907d1451e7288805206545162548c9aa287147428986cf1b2d450602680cb1ca144fe88f8681227b39ec3ed513b88fa368c3ec9139861202c289bc31d065a326289ac7750ed64372884cd750a36109488450e7a00608b48734f91a0363e42899cdc1016137765fa8c98970b026c5c28c9917c23772867c033219d44c630f911c9f43368c0158fa10a2544be80380baa25b401c05b512b97c63a32894c4e1193d449e3e790071c96104c64c51258ede1e5a891c7db0c3a43b2890d0df1e19447e34387cd223b0c943ed511b836a3a4a868c7e10ed643426c9cd930f9d405e02a9016a23333d465d8dcca22f383c32a80b7193632d480351159966326a889c70d0e221f6c1598de0a2231cdc3b2510f8eba21643b34e1b871a386a802c5dd2009329615880311949443602780530fc5442e3b78798a21313ac85e8f68a20f400c3cc510581463262881cd9d2203151482e4ef78f9e1f443f0876f0e623bdc82e8c7f20b13e76391807b19e61f4480e80ff0e3e1c94801822d04563e740f1905d0fc2383c86b8d9d1a561f6287fc76310aa1d9a87ec6dd202b40547c550fb8df21c2464f4f6d9eda1f8287cce0f0eb943de2c08d97219943d623e87d8a1e71b642c090c7219943c65f88e4a9aeb433428a87cb1b4635d2877c76b193d36463f087cf0e621d8c3b28d910d261b1c3698c4d1ed71dac7b550ed8bb24032875c3011df543a666e8188978b1f4c08590da972739647328b93178a1f8a873c1b7036237a2872cc85193d3d9e04c80931ece401a871c0b721ae393c3ec50e18d021f6a6c9c54b1b25437e6c581ff1cd943763f082250fa1436e3e981a9207943661dd83b31939435e05b87ff0175435604f82f1016d434e040812503bd43466438ef6a19f009c3f1505382ce414a6d6c49b1b59433628d88470a2936e63e5802b04ba01646dc50cb8fa206e4864c1611e39431e37a86fd1b2d43160b48f1ca18729cc12f8a74a18327340b389caa17f1dd437b87989e031b7478050bd81021f2a631cc6319353c162838f04a1771f4c08590ba9c433c0c7108f8aa1771f4c0d4903ca1731f34746903298b331643e650b7857a3fda85ac5af1d421f4411b8d0aa16737b46758e3ea163096c6f750af835a095a856c52d0a56327a855c1a904ad42a6639875ca14f096481650a58e5219f42f19004a1471f8473f9072a14339fc3f0509f8fb20aac715509d871a1f6284dc24b1aa142661c682b51b0d425e24e8c470f9941de4d6814113553f663e58cdd00b63be42f487da98230fdc1308dee9a4b0fdc6924f1984ea3c625c6c1631719398e02687e29b4b1a2c6d24dcd9b9a398a711ccaf1c45389e08c8e2718223272755c1250232049c3e58eab1d2b0ad468f50918dba3c047c54e278232304c6854e07815e392a627c7270da61d72849c6c70ebe320c28d508792a6033c4a84c19898e1f341948c190f8e214436c90871b363eaa843c4c51832131c42890870f8e424c09486d9189e39343e683291dde1f2c27b84e11c0e389c38e83df1f6d381e26384c50f9a0ca484390930252306477787cb0fc2075c7648d271c0e377c3ed4f1189d613bc3e5808503b1313e3e683291dde1f2c1a88c4f060e3eac7884d2d986a417a849c43b2125314e3e6805b05522f7a5c6c04d0315424e26387cd065230648438eef0f962144841811d00f6075a627c7cd06a20d5467d8bdf17fe326402d82f51c0e1f6a7b7c7cb1ede212481c507d8e623cca788cf110f99306626284c70f9a0ca460c8eeb0fb2421c1f68d9b20fa1b7477587cd02523bbc3e58c4f1a3f0af41568d1e989f313c03b81d69a3f3fdc3ed4c19887a306426282ad0fb60af426388511a3e424c3ec87cd0652366c77787cb0dba3fda60ccd1f098a421c3e6832910a2131c1a8835519f637845ff844f0fc21ee460c81ad1a1e2e3475087d11daa2f747d150938f9a0ca46938bff2125347e26387cd0652366c68f87d909021b7462982bd055a407c3ed85d91dde1f2a629c8511a3e)))) (q (q (ReplayFast.packedGroup 6 0x3c7e1d590931e3e46cc33187d89ffb0c947fe50dfa19a390c6cb81890dee357a8d9c3871c5f0ad41f04f1f860e424c6cd8f490cbe198c19483250fb21f6c15a91a50e0e0f841a98f0306fe115c3f08e231e3e38bc3e74f1f8fc21cc478f87850ec938be8018e2f0e821e5a65bc3ab196e3f1438381890fb604641598ded07c946961f2882f07cd469e3e890a908f2424403d875d19e637d43c2901d025241748d3851698df164c81e51219b3a30ae8338c2b20b9424e8498f9d212644841d28c6f234a0e2438690110fb54696637870318de44848d2909300f60e943c6870d0fb6386c8d987d90dba1d72637d0931f3a44841d29093023a0624026805119ba063c80b87cb18de1f6c12b91a500f6437c89c83ed1bca0e243ec81e107c2176441381ff057a41546458257177a3db47bf87d10fb20e943c3878d0e0e417474d90ad1f921da46409044a1a332bc6f64f7f9c1e358c7c480b1004a0ca47bf87e2a1bf095c1d2811d031e2ef40c4804d00a231bc3ed8f6d00f61e1c3c687070dee437c3e890d10f9e46b477b905d0462465c63c90aca35b407429b81dea1a31f4412b811d031e2ef40c480511eda01ec8688c79193e42b482e81b70a7e077a868c2570452383c6b180b721a20ca47bfc2a71efd46a63e88d9d20b93e7608e8fb6a243424c89087030e221c343ed8f9d07120ab41f04f9d80f6424c89087030e1a1f6c8d987111c361f6438482571eda469481e8f9d0f9e46a411291ad0f0a1b743ae51b39c1e358c19282ad1efd46b63e8879719e637cc80e8117024641746f68d9d07ce1b1439b814f235946be70780b0a353386c3ec87e10e6246a48d7878523631d9442e8762a35f1f843cb8e3f1be6048c71151a9855a37827cec21f20063e743cb512184ae424c03d811d1f6e37cc3cb83ab1e1a44840c48bbd0fa20144026876f0fc208c48cb91a907120f841f38bc90fc6009405d8b8302b1465e03d8e0f01623bec01287d90fc60cf41539196a353095c03d9093023a37cc3cb83ab22421f443b787e1046206247e28f0d177a400c7b691a5235138c608b908ea357139487d518380b638e28d2c591207931be08e8fb0a25f146c2898d971b4644bc3e751718e121be48b89156a1eb454c28d87d91e06460280ac1291f4a075a879cf9b025237927c8c1b70a9e076a849d03d21263e442c883a521221c2412b807b21e61f3c80a8fab1ed2146c37c8d969f830cc43ed50159c1e35d437c8d96a1e701ec8798e0f1f563da428d91719eda1be480d50f3816e02c40f18da321e6144a7c8d09300f63e443838e7b0fb53e4684990ab1eda0ebc81e859100f63e446dd82250fa245c436e8ea31f161f6422883b90762435c15587db0dee40528ccc11903bd405636e87d91e061f3c6cb8d8d195e151464e905b07f2049c05180910892304418f8c98a2e301ec81e859121260ebc80b87cb1f2236ec3e7878d233a365c8b885171b4644ec87c80b0a2e33e6c09484e11bca444464f4f91a1563db41d7807b0fc23e4436e8ea31f161f645e18bc921ae0adc5d690d10f9e1cc48b88d971b1a417c82c809d0a8a1f8c884c7d1009a058c0c650d181321f8c026818d172246840754f91a1563db41d790170f9601ec7c890d0a35b02c4707875ea2e3321c6448f1ea1a31f843e787310f1a43443b28d97227645c46f2812923593e4603d8f90a1fb401c8cf4f91a1563db43c6919d20363e44707875d227645c46f281290a2d3e4605b80b103c6368c8798516a33b1bdc3ed8331233943ce7cd812903bd424e81e859100f6424c38187050e023edc80b87db0252016c3e58f9521e6368c3e780bb011e027c89b8e38a12740f403d8daf21261be4384870d0fb63e446dd87cf1b2e43f42c8851b221235d42778e0f1be93e4612b8f6d0b221f847c8821f1b16328c3e781df1b2e04a48a990150a353e463f08f6d0b221f447c8876f0f2e3aa467987511ed2407428d901b1ded424e12b8f6d1b5e40f42c8807b2126088c10f8d8b044a1f3c8cc87e121a2046409481271f8243d4637917ca1eb095c10f87cf044a1f843988f6d0b22328c67990910ed13f063e787e10e6243446d78e0f016e02c46d18b7d235a365c6378c731f8a1c1c3b2818d0fb607fc0b2816303b632742118c0f05623f028d6d0910a2d3db673f8f6ca12736bc80b87cb04ae40f42c8807b212636ec1178231235a43d489d91a5196e31bc7e2870718ea06243ed81191bda0f9415582b3203d46963e787d1234a1e14679901d20ba469c8c151a58f9e1e5c6448d97234a1d1c8d58d8ca34b365c3b485170e6e44a287ac59121ea42a663790a8a1eb1f3c3e88daf0b2201ec8d4878519e637cc5d9901d0252049c82e90b3191a0f941f38ea31b2e20bc87a8516a3531f3c6d7807b0f2e31e43ae8c89193e1b747518f8b1b2e32bc2a287d907820adc6f6905b21ae049c04e8e639cc606228d6c7cf0fa201ec70780b11b4646b48d491a50f2e1d5c3a58c891b2e145c7189059025240740ef51ad9b5e32dc7e2870703121f6c08c8ded055a0f928d2c7cf0fa246a43cb91a519121d146c68d972357151482c51a98f9e1f443c28cf30e82407482e9059234f32346cb51a58f2e1d9464487371f25424e3e887e10ede1e5c6398cf31be640740948ef720ba078c64690d70176406c3ec8da30dba145a7c8c7e10b22) (q (ReplayFast.packedGroup 6 0x192432a8c9aa4171f3c1d8920a9e0b048472d520b9bda3a240d98d0aa18703fc8c1517ba2f6430c3e54f9780523e5a7a8c7370ed138ce2f08e329d0b141c2848e851b2d37e65a18df91ea1308636a872b208533c63e7853720b536060d68256a1e70c847a78e9f1cbe3d0a7b1c7cd057a3d8c38687db064a016c5ef4f639ec61f3415e90f31b02480c5ef8329223e0c9467887db0fa21864610920b1e0a1f3c0d4920ca41712049054c218fb6121c2988c211dfd483610f8256a4171b7428f520382fe061c1f050f38f9a13ac3e580851d6243cc39283f3221647543e88cfb21713d8e3e691311ec548268ff87cd24123bf48ea920300ee1c940ed8ba503063942904c7cd06a20d545ef82f71d923a7c8198ba50306077a903cba52065480e77e91d500ee480a902c0550f9613c484452038e4a075a900cce518b2425c8f9d1f31ca147fe17691fd866e0d4a8fdc7d10a6e35928fcccdd1c7147de39191eea3eb0c9471c51f386423a328f8c72507da1e428f7c6dd0cc61d728f6c69706a147ae8ea8350a3d316b42d787cf08121f828f3c3e307c20e746f651e59b5e0f8289ec7cd0cf60cac89e4c1b840240ca5dacbb51835478e1d09010a3c33c0c211875ca3bf1f4c2c88d509a6f16547204f599cfe08ac8374d3b8c5e18ac1a84c178322305c0c44ef186660d5a726ce4d0c460d425c3c0b11b463e527eac1251cb541168228fd49a6b34d45c34ccf9a6a333a8b5d16b1de133368b58ccc9943328469d4f5da2d63d727add0451eb53f4e8228fd29d373a6c7ac4f7f9efe34da7b0d0451ec147767bf89a2a3b73dfc4d24cd799ae26da7c0c3251f02475260bcc17176e327288ec62b223947667b68d9720361f3a8ebc5911f29475619583290f21474e2788f94a23b18bc30f911d06a1462e8c583e0a3a31f3485c8e8d223e451c3ed870d22d9473e2c9901d03623a843e78731239b3b1479951cb8e061c140c451c99cfe1f842db85af0f9e36243e851a38fb217648d151c78312063c5c58bbd0fc5471603d9032a387187c31083e0a38333742448fc11c7146fe3919124a37b36143988d5ca37710ac18f8448a3731b4c7c34c138fc21cc48314c1b9836304a8dbcded234935b62748d6ca13b187484e8e18a36b45b43e5519787720de41f34e019d8a326c39c8e009f9b057c7e64b8f953a180454d4d1388523272830d0611a262e3c3f14bcb8fa603fc81e4e8f86fe3a3a5c0cb8117961f8a77bcbb11939336e3bb8794a03b06f480e87d09a6b335c69a89bb19b626ac40f89ac994345ac4b18ca0a2e72abc8b98ab0a08b2bc41838af29d372ce46d78b3699af335c7bfc99d0252267a8b5c8a322d61f6424188a0a2d7228c01c88a099b726d466d50c3a18645ac3ec4c8b99ba38e2854c2a507d1323623c8c8ca34f367c3b44c8d89d6144a72bc3051ff9460e03d8c0f21261c343ed911f2305467606884bb193232cc6e451758b2a30bc28a91750ec9303e607909300f6447c38087db00b638e28c4c5af0ba52e4e04c8093200e2f9c5c94c078e623ef2607c1a921260eac88f885f0fb60ab402d83e1181e0f947328189031a301c8c44c63836a318a643c65f0cce40527b1c62b1ec5334e66987caa12706a484950138352424a758c4eb1d623da2755ca7304ca29d2639c263025e37ba7d6cfad0fa1437e2b28cb7a232342a63ac1c918e945f661b8f6e971338e45c49032a2930a948a44c7587e207340e28e5f1b8e077c3e8876f231d318e0478e4a985716b42e94e798e4a30bc6d180b11c1e10943ae515b816202ec5f68ba119313d167a287e09cb702140eb5171973e392a637c7cb204f0974813508f8232423a67bc12919ed3e463028603206d309e81b8c271df1424e8498f910e0a1c0c7db8f9d202e04a43e58c6f21054056154832506a13e467c890930e221c343ed9015207a095c8b88389055a0f828b8c70d0fb61c442c79171055a46cc1f087d91e06396a80ad0931f221c4438687db202a1c246378325055a0f841f28f030ebe1d743c2872122b6386c1c0903d0fb239e43e78737216632bc87d4e7984ae3db46dd821f0fc21f4473c8d2b0e5e388c6ce8eb51856318a8adcc6f0ebe456c1aa82570df245c422b851b0fc21cb46b8515b98de40f426285d31eda095a7fbc3071ff9405632f86671ff93e467c882569e3f0ca46cf514b981e452c1f24f91a1260eac80b87cb1f2246cc78f9015023a0e240c483e100b60af43ed90911fed405680a87cf21260eac80b87cb1f2246cc3ec847b1e3e42448ad8c7522fa407c65b87e0a2b70eac84890150f9e424c80b87cb22b6163c86f501587563e448d98f1f202e1f2c8499015023a0e240c483e100b60af43ed90911fed40567c883ab2006456c7549093202e1f2c8d987d908f6163c78f9091202a31cc7e287070f2e06243ed8eab202540568018ea91b7601ec10f87d120063db480a85172036321c8ce8e570e861e5a7a4d0ad031d3e467c887cf21263d2478f8f6d075640f46468225234e3c3408e818900b61f6c37b9091215144065bf87e2a1531f44854875f0eba1cdc3c290ad2202327a8d3cf490756405c8d387ca991b1f3c1d587e1212233fa7c8d03d1e3e424c7a483ab1f22424408e807b1be93e4610f900321523db41d590170f9611e4848807b0eba37d439281291f22145c82e8c8d2035) (ReplayFast.packedGroup 6 0x46aa618ccb50f9a1f043cc91b923571f6c7608e330f9631e48d550698fa21f343e0906918623c42834c7d11cfe1f0472f8c5d1c921e448348f10a27b1f8473f87cd0f8244f48b387d11e2230c472f8c5d1c921e44834c0c70e1a1f6c7fe82ad20d235ba618c7cd0f2e46e488f87db17aa3ff46ef906997ba3a7a8b3c7c1227a32d43e687770f321e5c8dc86f90a5e447c62f87db1ffa0ab467d91671e222f7476a51678cc6459c834842518623f243ae513da03a06c43e887770f321e5c2978c5f20d134ae3928d2a9c67356c7fe4d2b9d621f328b3cf110f9936d638f872509ca13fc7578c9f0e6e36d46f94ec18f9a0c947604db58fc202240428ec919321f2c2728fc90ebe101c6ad8db522ce109a912c7cd098e48943e88d2b0e4a1c8438f87231c6644f49108e9d1d423c4274ecca31e2148863e687c10df21dac7a787950cf61f6c76084eb0f9544f63e691cf1e2138ce91287d10f9a34ac39187210e4a1f0471986f90ed61e5489e91cf00f6076a89ec4c7227a01ec3e64e338f8238cc3b692210fb646e6386867b0f2948867199015244a1f443e68d2b098e0c949108cdd00f638e2910c4c7098a1f341928bd51d8232d433188510f824884750901d036241f43e791b90e623a7461b8fc919fe356c7fe52218f9a1c8c392807b03b538ce91287d10f9a34ac39187210e4a473c03d81daa12b02143e58489212934b63e787311a5a41f2695c7c11a561e643b58791098a1f348ea9225202a198c42884c71c661f6c9108fe71dde1f2a910c6850ed6317472f87c10f9a47543e8866310a2131c74892210ed23f243e88851098e1f048e78eb30a6232346198c3918763bbc78e91b92392362482d52218e621e843e792211a1d38ce3e087990fa2198c7198e9124061da439887a10f9e488468752038f9a1f048ea8f030dae0ab49014e338f821e643b587cd23aa198c7f38ec10f9548860d6920c9fcf139427e8fe7244134ae80a8663098a1f3442884c70f821c3480987db064a34ac2728ec10f9534ae38687db055a1f3419287111a5633745ef4d2b8fb634ac3e587cd08f6016c3e68e391c663992695c7cd010a015c71c52258f9a214426387c10ede16bc91287992082343a809c6f921f63f9e7e48fe6a44b40542628851098e12fc26185af0f9a1f0468792250f16404a912c7c10f9a1dbc7a787230b5e343c38f87250cc61b742408eb11d22147c9128d9d1a5632147b18eeb204548962988cdd023a40d40ee820f203a489280ac7d906024052697c0c91a5d3e1e3d08762a45342cc3e75203a4062f7a773c7cd00ee3b9a80ac7d9098a1f3426390150fb648a490c87250e3e1c8c15a83531d923e1c0eb4d718d8e35c27e3cec91be547363e78cdb0b4247327c3c4c50f9a214426387c10e1a04a47c3853109123dc27c3c70d056a0d447a78e5f06420d4c19b83331f0e36747e38eca9f0f1b1c7214ee78f9a06ec0638bff1ca1336e33d8cdaa37312b42579038a4331c343e687c123aa0ad41a852298fb20ad491484c7098a0d4a914d0150fb61f642628851098e48a490c4be797ce32628d3c72f0c9e1d8a90cc7c10e1a1f348ea87e124321f4475987990f22317434291cf1cbe1f648d380850f9646e48e48be51a1d46e678e84eb191b208c29851a78f9a48643e887c10f32397c8ea8e39234e32340bb8f1c991b1f048e48d8b1a1d469e73687cd0f821e643b58791234e14c490a87cb191a11e48dc51a78f821e643b591d51ae21b1c39691a697ff060c0ec52298fc21c3426287cd10a2131c3e087250e421c7c39192292392171c2d78ea10fa23c445ff8f4f0f2a3acc33d85311dde3b9c3e58c8d08f21cfc7c38c911d763b6c34792271d8e3d1c0448fd920592ffe42884c71cbe39243e087cd0e461c946798fa301b22ffa914c7cd0fc21c8438692290ed61db43b787d1239e33cc890808509121f2a890c7230e3e1c9467981dd010a1f2c27f8531023a11e47c352298f821f343f087230e3e1c84392870d1e9e1e5433d9229189a458439f872f0e62326c3e78e431d0e44843e852298f9a332c91380892066076c80e91cf1bd212ec3e850158fb213143e684c72029489e19d9226a0fb41f43e75227866a332c6568c98a44b1f443b7905ca4471db464d4ec19d821f325ffc7cd1a1e374c8e485af1d421f448788ed51d1a2ffc72450f197e643c2910d0fb193e1dac3cc5131a26234ea5cfcb9f1931315e15a830106a1416682c8c5720b5487e0d2903ca43b401c6ed80b2a4370af41a8520783ae0fcc6f281df18ee481c70452198f6a442a90bc7cd1c7239441978e8ca08341048c15215a23e3bba722cc351b193a9e04c809f011e024c3ed91371d4e015c72290069ec3378c5ff8f44a38b1f3407f91c49fa70aac1c383e89c0b38145538d4915a22a8c6a38acf1fa62a7c6a28acd208a3a6c6fdcb191bf63d828eed20b07cd34e669c91dca427401c72550418f7e41028c7c1b30fc210248c78bff1bc5484613487caa207273429389caa0831c3482087db060a042c7fe87cc9ceb0fcc64c50418f7e1c3482087db055a39d419287cc9ceb0c1c0858350a0831c0c38687db055a1c4482081a907c141060d49040a2ff368c23e87d9060245fc05850419e061e243e087b30fc21e0c38486f90216410473a8f6d044a1f3c3e885810ec21cdc8818c9ea41f))) (q (q (ReplayFast.packedGroup 6 0x429632a90a4a107164c8414fb98e063ee2610c4f318413f1e0418fc6a3c31c948f05147a28e1f32663ccc70f9546de0d483a3236d3c967928f1c9ebf1f44112842d1e39342678186d91a112f5672f879a9b2b0c141838d949a3b16bc7584f2d9b421da2624d0211892407a6cccd990f9d3d3e82788292095356e6ad87d298431c1c2eb8c209ab716146a84f3fa2f63cfc3ed50e1a3ca4382773c7250876397c3cc50e187c21c9422183a721c21e42743c7d30b5a41ba757c7bf1d5d3d4636e85910eb92f7e6c28bde9d5f0c043ec83050e4a0c1c75786dd0eb93abe1a7859121b52ffe72f879697bf397c3d08eb0a40f1f4c26285931aa13ac63f08e7f1ab148263e9857b0b6e41ba8e6c7db0d0245b28aecc770fb53b06501901d140936ae3f08dab1e89453e8a787cc97db02c45f680baa4271f3c0d892129f8f0bf41f9902c9b5739fc6874bdb816202ec5ed8bed173d416682c8dab20b531766bc8c5d0f2134ae386867b0f2140566c2841f0ec548962629225098e1c347eb87daa44b48943f09015098a21442638d2b1f8e3b026f0c735193548562ec8c269d833a443e687c11a1e06b46dd8e97044a1f4476087db064a4852760c7cf0f9a3b0408e8de11be61e443cc915d0d0a367439b91cc9bc302146f04fc7898a48943f090150f9a214426387c11f8e0ab43ed9209025213ac2748eb10f961c94212808523aa3bc4903520990a240543e687c123de1c947584fc78f9a1f043f08fc7241247543928eb0a4131f0490487cd06a20d545ef83331d9240cc8f7872517fe2e946eb4fc78f9a1f0439184f923aa3bbc3e5520989d24822695cd2b244a1f8480a84c50f9a214426384bf1f8e3abc39287231ea21d4474391ff1dce1f442d687cf036a04a40ee51ffa3fe3bf41a883550666356a743c6630f9a0ab415a87db216e01ec3e5813103ad3d4626292250fc212fc2638851202a34ac7e38e7f0f821f347a88e871e9e3cb261fc3c30fc53cb62638eef09d61f2a7a7cf4f068e3cb2743c66310a21f046c286dd0ebd3d463f08fc71d5e1c8c3928e7f0f9a1f040948f511e9e397c74383531b9e3bf403b81d69d0f1c8c3928ec903ad3d463e683551d92075a796ce5f1ab14146828885b20453f5e3e683251fad3abe3e08eaf0f3145c65d291709d5f397c3e087cd23aa1f8473f86631d5e16b43ba87cf1dde1f2c27284ff09f23f243ae8e551ab23f5c1998ec9240e1f6a757ce5f0f821f348ea87e11cfe198c3e88eef0f96139427f84f91d5e432c7968fc91ea21d743b487cf1b0a3a1c1f88f449e5b32ec64981a71fae1f6c79682bd0c3e2f7c7a681870702470a7ebc7cd00b63f5a7a8c4e509fa3f247a88c9e9f8f1f8473f87cd0f823f1c3c8879923aa397c8ae859d187e32543e88d1d17aa3d7c71985c30b8145763e691d50a6245747598ec91bbe1f6a7e3c7230e4a3f1c3e681db010a1f2c23d90951daa1f6a7e3c7e11cfe3f1c3e881bb03621f3c7198e910f9a1c8c392811d1b0538ce76087cd0f821e648ea8e330d8a48543ed8e7d24333bbc3e54e7d88f63bbc73e52158f9a016c7eb4e7d9d6617642989037192a39f2719c7c10f32397c3e691d50f22198c3ae87691e860ccc7198d5b242a1f6c1a892191a3e1f2a760c6d10e3e410c2eb85df0fb63b043e54fc78f823f1c89e872503921e448dc87989f8f1c8c0e58d790f2246e62ce915d0a6144f62d687cf036a3a443f08e7f0f9a1f0489e87db023a46e43f08f4f23aa3bf472f8fc7082635628dcce910f9a3bbc8b28de18f9611ec84a513d8f9a0c9402d82ad17bd34ae912901510a2131c26287c11a5644f46f091b90f9a1f6c19287e11bbe1f3476487db064a016c71c4de18fc239fc7488cb50f82198c3e68c5d0eee31943e88de10f221c943918ed51dfe3c143e54ed58f9a0c9402d807b1c7137863e68e5f0fc21f0438187110e1a1e143ed8ffd055a0c946e78de117aa3b541dc83b11c662f745ed8fc318f21d7487d8f03195e37c289ed01510a234ac74892250fc2198c26287cd098e44f46bd8c5f0f82460c6874c5f8fa21f048dc87db196a1e643ca8d790e4a1c7c62f90671b3a1b1479b875f0e6e1f3c687822b1b013cde3e683251e6e38ca6bdcd7b1d2144f63bb87d1202a21446958e91244a1f842638d7a9dff1f6c2448efe9af71f0468782251b0134ae65a92250fc2405433184c50f9a214426387c11a5635ec89e8f1118ba1ddc3b990690fa21e440dd81b903621c943e78d0f044a36d43e581311cb53c463e091b90fb63b0427587ca9af71f046bd91b90fb63c44834878b1ffa47bc09484e9084a0772788c7c10f3235e43928f109af7317483487910e4a1c8c7885069a126343a695ccb5244a1f8480a8663098a1f3442884c70f8234ac39184f909c61f2c89e906918ba1ddc3b987910fa235ec3868c790fb63ff417682f7064a015c7058e8d206141a63918e7f196a198c3e687c10f321e5c8dc86f921f6447c3ed8fc918f238cc7fe80570ed2107c03a90310e6e45c289ec4f90f96138c3918cb50f9a1f0489e87990f2e46e487d911f0fb631e47198057173a2e94818513d89c61c8c65a87c118ba1ddc3b987910fa235ec7e4870d18f21da43ed87371c6607043e74d2b996a48943f090150cc613143e68851098e1f04695913d0f9e16b43e89069037630c462e87910e1a) (ReplayFast.packedGroup 6 0x198c32f87d91e2a1f3274ed22b0f9e16241fd81d507fa3a748b39237200e445c72ad1671c1e345288bce0f0f9e445c7d487d0a46f0fec0ea8663060e48dc3ec4e9d9d3a1f84915843b07da16240e683fb03aa0ff472a8d8523621f643e790071cd2197c0578ecc9cd31f3c73490071c1e162476691171c0d3b3618c8c569cd31f3c80385891b8a39a4703c7d11c9203343e64e55839a48ac6858e9d0fc21f3c21d83fb03aa0ff472a8faf0f9939563e78e551c0e3b3272ac5891caa3714734c10b1cd139567078589222e345274ed22b0f9e10ec2c481cd07f607541fc83fd1d3a39547ac81eb177a344470790071a3a380c88bc65d222e1f642a0900b0f9613c424d85589a3b16246e28333021634748374d118b123b346a987cc977b3c747248bb5173e118a766c65f060e34527acc7cf0b12392c8b38f5920d312dc8344e559d3a48ac3e783ed0b1207541fc83fd1b0a07bc72a91b11e061f647668e0f1e2202d40158da30da61f2c88c84f10a393a7691587cf08760fb42c481cd07f607541fc83fd1d3a1f645de88291caa10446f38f031d9a383c8038d111c06402c88b87cb09e2126c2ac8f170a82359c3e84d118b1230e43e64ecd860e197c15a8ecd213638bc1f184411a213b3632f83071b3e0d4c220845507d12ef63e785891a1639fc1158d0e9d3b1f3c2c491b1060e19746c28d0b1c4a459c7019006a4570fb41fe922b0fb23a741838f509d3b0fb41fe858924561f648f783ed03aa3a7405b922b0fb216241fd83fd0dba1d7432e8d158f9a0ca4918d033173e0d5a8e9ce0f23a548ae3e6922b087616240e683fb07f248c42db85ad23921f447248e8d1a2a359a918c3fd07da16248888e9d246248ac1fd81d5177a3b3436c90f923a544463639110977b48c474e83fd07da07541fd922b1d9a3c5426084c921ae16245de86610c92195434c8695016242b473d8cdf21421f6c78a866120161f2c7d087451b563a1468791831d71337e65a8bd3063e3ea464d8cdf0a7641c26d5d00720be403c88250a18da63e82856c58902ce1f4485686d31f412ef69188e9d07fa0fb40ea83fb24563b3478a84c1099210ec2c483f90eba47843b18fd9189e36145de87d10fc242840b08daa977b1ce46c28f1521ae162429b90ad177a447c18f8331200e417410281611e8941763ed853720ba41c46338ce319e214446cb8e851a1e15646448c25193638646229046977b1f846c290d720662e241098ba9173e41c47a1904b19be2ef41e090cf17d93b362c484c5056a0ca478f90331d9a33ec66f8c79189e1f4429b90ad20e148ae9188e9d08760fb42c481cd03a60fec0ea83f907fa48ac3e691c1098a0ad41948f1f20663b3467d8edd19be1d747ec85370b5a41c46f487e1192a0e8c7f351c18b1247047078c791fb21f848e08e0f0b12313c91a8d0f23063c2c7cd8f5f1dd6367491083a30a6233740c951c18b12402c0588efb0f96368c27892351a1e3e8428e91831e161b1c3698d97238214c46ce8c7f192a3d7c71f52378f9a0ad4194835d173e40ca78ac2b506020ca41a8522b887616240e687cd245648d4687522ba4623a741f683fd24563c54262832917c948d62d691c91e393c5674e923107fa0fb491584c50f9a0ca42c486d91e2948ae2c481d52456474a918c5890ba648c47b69120a4670ca43e652318b1235425cfcc0117e62e7a917c7650aba146a850c161236d3a766e285890216354284dcdc52135459e2c491671d3a4282916c5410ab148ae70786d90eb9474e058900b006a368c8e987caa24316247654b9d866e0d5a76ad0071daa2e727ecc7310f721d8a7a3c2371cfe1f3c2df87e09db71f443f0842d1923432c7a24ecb9aa2042c8554eeb9b8a42aa7b1c3051f2d399601480b0a407447c192832918a21f6a61cc0ff1aa93f9e7818d8d21a20fa267fcd8b04ad3a761248dc50b121ee473491670fa216fc11b87cea443091c8e48d0e9adf192c328864f1df61f628b3cdc5049241ba8a2c30702020d4262ac0a118aa45143e751ab8f8a1a043ca4f85881206c47c251fd878230fa6ecc57d1bb136d60808db51dfa0bbc8fe4c3185f240b26dac35506a20be474f50699c1e02da8dac029006a46d43ec4e3780b638da788c03501692fc66f68f4517e2413a6c0c7030f31487e90f87d297a310ac3f051e7a3ce37b441a83e697af2f5c5e88da31bbd3cde3e28d5098bf06946a84d7ba0f630747244fc39e3a300c83d4f05a23214728d4c7cd00f60bf485c4c6b8fa231ac3ba91a89d8f1f347639137065a01dc8a74eff9b8a171c7b6903aa3733c0c1c483870a261f6418290bca27b3bf47634ef99ca2084c0c64edf806a3b7c3ec4feb885610cc7f54edf9b4600a476f8ef89a3f11f47ca4b87a1062e1a5cecc99200e028c83e4fb39dbe3eca90ec7cf200e487486b8b9d1c9539f60d6903c9dab024483e50958f9a38e47288f65065e2e7a6efc0bb17da2e7a719c0291a27368c2895073a0e6413c2088d129e5701dc7954f15905a3c5266bccd71389476e66b89c2994332848ed4dc582061f3288bc649222d437e6c290de970b02345c2501b9eda406a713cc0d1c4d45fe23c917ea33b03248ce51c1a3821f3285ac5b721692e9e5d38dc4a3ef162c8fb51d38b12474a652c1af194942f624090bc9f4300d47d051138e06444a89dc4792275)) (q (ReplayFast.packedGroup 6 0x488c0d49223020a40f43918e052446041424e87cb109a128424c92010fc234a46dd87cf1c7e1f4465e85ad0a6e326c76287391e6538fe3f09223020a089412b5201a446041425084990f6a39543b7876d0fa2326c6599200a44712743e5884d094212643e992231c7e1f043918e551cbe3c8c6b28f031a06341c25886630c9e36143d1906f0fb2326c741837f18ba34ac7a28daf1d313c8e72f87230fa61f0424e87cb109a3394910909b1aa2343c25887a70ec636145ef805518b2357419b90291e463bf48f78e530fb1359639187d30f82488c702849d0f9634f48ea810118b138fe2ab8e3ea22b339424e87cb00aa40a43ec84810942126488a8d6520e237a464d8e7318661dd472c4e3f8fa61f0471f4ba781862e9a72cc7d91842396291acf45080a3272660ccc124693a967528e99183a39aa828c7d90902308465e8793193639cc3ba8cb320a234bc2f58c9f0a7e137c8388c330a2d39668048e59193d48e6415904a9c7f488c42687d3093a339472a8e5f1c7e1dbc91c92212136354468784c523d216b46ae8d5907a20cfc8ff83c307821f2c02a81ab1e4640a45d180c520ea44046865239a472480c84b5239893a1f2c91c810118b148e602a91d51b5e04940c44e3f8fa238fc72a8e5f109a1f4c24e87cb19ca015481480c72472488484d90f918b148e624e87cb00aa1f4491c837506fa31fc9019096a47312743e592231c0a34f48ea810118b138fe72a9223109a1e9c68752238e46488a814d0291ca131fe6b38eeb02363b0a814c8192051488e3e987e10f6a213425084991caa1dbc3b687d1193632cc911909b2401425e6729097020238e2911c7d30fc21ed424e87cb244647540808c589dd7359c64e839b0319488e6d7870d00aa04940c451a7a34e488c72a4f5f81823942694c1a91a7b36bc38683e71e4639de02a8188997b1ddc33d87929cb317ac82850a19b2e147a702ce0521421ef47028e59197a1f8411287d10e022134250849919b6380265ec701197a39dc3e84cbd9c0a362c72c4e059cb21f4c741884d0f86343a69cc6d91d953aae7558d389a2334447024d319d5634c279fcf3f197932fe79f8cbe9eb734447ad4ec19d8234f2667cccf1d8234a27cdcec1141148d679f8a78992b34445664cd799ae275a76ecec1141547067608a0c99f73cfc53d50479e7e29f2740cd11159d40ee6888ad0994332844d950f98fc20c8487c8efc9ca71f2c5d18e529cb33964850903b0f86425c72c903b19ca3a046ad4e59a0761c040808e59223e316272cc7c30e461e42856c7e1018e42b287cce9f21f147ce8f98e38a0771f4c07f903a9eaf3d5c3e9502ba0563964150910c988b37142628ddf228d38660d88c2580f6077a678c65d1ea13b96741906aa0ef06c46744f39881a33e404f8dc520d63a0c79c5085a10a342a71dc65d1c75476e03d87d10362342c72592131f5e2fec06690289b87163c6e14ec79b8a131467c8ec6a207016c0c64d35823a38da8f6c2bd223e47b2768c7d1037639263e880c71c913b4e7698efd1da13b4e19b8ed2a2f71e2c8494ce199c21f3a667ccd7199e45ec3e88d352206276a8bdccd72182333a66bcca119ae26cc8bd87cf23b641dc4dd517b9942335c78389b29e7f3cfc3ec917b1dca1f6a667c9d5199d319e0c4818d1762452a650cca11d5725fc6e2897c9dcb3b9475587caa3033c0c36c91809cc31f3403c8e60a0bb1f040828f289b571dd43ca50a1820a0ca462c5115893a1f2c250849919ca015462c91151ca1337e0d48fa4a15b033474f8c9921f3101c6ac51158192359488a8efca1bb1ddc3b690dc9aff1b6c2748d7e9e2f04640938c9d1bda0dd41f351698e5614048b44d1d8bb24122908c5e12421344656582bd15912ef681e82571eda174a7accbf3193133de67b8de69c0f36143af4ecd8252146a6b8c6f90e12365c28a8d710a3939a60948df2a24315e48a690cd025213dc2788d9703ae37943928c88a0d31c941f68790a22f06a46dd5159825245640eb51998372466291bce370fb548ce2bc85d29b5b1f346728dac9fb315f47ec50a785f60cb48534c898f2232243cb522d89e2126c9164e558f2e217c3cc50eb820243aa5c3c591170d474e3e287909b37319482a4e678f9a399c3e980ff1b3538061158e010f9d301e3e98f8d207e1f3c1128c070fc1366e7338e0e980f1edc6034e0f8fa606a481e4e9d8cba1f62765c7bf2393197c3ae51af9b8a12cc6d191aea45708e43f14de78f9e379c4148e24a2cf0c1c08083569a2b040468a80b69ccf1f047334dcd8602402a744c7cf1a163a246e6851a9ccf0fb473383fd1ea21f642c4875d22ce1d8c6c2922b087607341fd81d50f9a472472590ab1d96343c1948e39206605ac5cf8f1d0b5e3562765c3a3212147262c491c91a12343a8b3d1671b8a16247654e679cce3a742c481d51c1e19743ec8d9b23a5383e73383ed1c1e3a749158589039a0fec0ea83f907fa397436c8d9b0eca02dc0588da31caa1b643e785891a1605347ca851509e6437a6cdcdc502163542733d22b0f9e0fec7339007015e0c646cd4e6787da162474e83fd245607347338e5d1c95399e1f685891d3a0ff473387d90cbe0ad4183916724660d4274ece9d24560fb42c481cd03aa0ff491b8e4b1b0a1d9488b909b20d2448288bc3a3212148de7079167016e) (ReplayFast.packedGroup 6 0x1f447028e551cbe3d145fd83ff200d350e3ed8101227e1e446df9017181d3a6e1f4817b07c549069209252a4031b649004f5b9eb63a6a66bccd71a85328665089c09a87350c8e04d419a823b72635cba30f9949063129240a0eb41d43e64de99bd21f32815d02b0fb5345668a87cca0271ecc80950b9a1721f327c1cdc51f0543e687c87d09d3b162474e5073a0e61f8289ed13d0f9934be4308d2e9f6702547d94bf197e21f828d4c2f323512e165be8b849c4f07147135281a5021f4a8fad1f50f99455632f91549bb337643e94e879d0e1f4a932cdc524c93d7e7af87cca34f16548d3517b8f1245ea8a2c65d228931a66348c6a98c3127c6304e8f873e3a3a652c0fd1949493e92787d09ce739cc3e95029a0521f328b4c6fd22d12e6e5cd8e529e9f3d3c3f04bd797362f5a853c07d214d39f673e87d29cf739ec3e650a589464292941d1150fc13dae6eb912ca24f449c3e851719a1e30e49408e8322e136463f087cf0b6e16446c8906a982b06c474185af1f5a3c747d79085182a359a794c6551e513ebe74190b51f5e392a700ce010f363dac90752818b5a343a78cc55f082214746d180b1016a03f407c81f11e32400285ccefd21713ffe3b692769e333c640d18ffea4ff0a843f151db8fa206c48ed527d89ee144a782c129024a390c3e586cf08f23c127b7c4e108d23dba68bcd171a9949ee2818dc2a4f30ed464e52778cf61e6a630c65b18c145ce774910b0fa134e62ca8d38999b1b3c88c4c1f9b8a03fc8354be78fb62f9c86651f580b647d2934c2f124d1411e7508ce8a0fb4074750907ca07704a408e85169b1f049404281d6a20302148804ec58fc212947628da51b1d338680e81e519c135266a4903a998b3314823516ba2d6307c6664cab822e06e40ef50058ca640127a9cf53195645cc5535275878e1f8a939d20f0ec549c65d787e29ba337443e9526b8b6e49ac3e74e1f8fa613142c38e1e9ba315e46e84ca580a63292937c7d30ae63742936d13b0f9549ae205813f216949a605180b8a4cf215c836526585fe402a931d05d1ca1498691787cea00b19fc8025155860e19748aa525fa03a41f292ec75d1c8637ca645d11f1915496e094851ca30b1c7c8c252598fa6163c8d35257823a360a92ac79b24a71bdc3838c9ea4a3063478e8bd59b5e2f528edd2131f8605bc8ed4eab99f23aac85c87db223e3142686cf1d1a1a3eb2927c0cb02c641ea926c6dd0cba1da2925cfa121ae02c417d9006a493049c6d35247824e0fe40eb52458fa616446f5524380b605e43ed8df31ca949063e586070c12186c7da90369d1f04ac7474f839ac646bc7c1523f8db611f48a651278f9e06c411a90771c96342c63183f31f5e10dc893523da0ee1c941f98c5d1d561f6a91dc79722f61e5287ccd6721f232728c2c6d30e0e46127afc0f91ebd43e621a8f1c9cef049473b4c29984630a482b4d0d97c605bc71c4be79d0a3ae284fd147018e427a5facc391b82363489f8c88a13f1f646ed82ab0172419484f8bf517cd440609281d920eb015472882091d8531be38090c70fb6146c866851502521f2c6d1805718dd2e8e69487909a5f19249078dc90eee1e5a72ccfa101613d9666c8f651ab1409e015902697f72fe46ac8c0317f640ca5fccbf9180240ca631cc630f9d45c63e791471c7245c489b832d063a0bcc8964e739a1e21448364de98e023ee43ed8209228d41c68b2913f23e13aae67c914e9a6734cc75551158afa445274ccdc520d931763808f9a9a073a843f04dcb9b9639428e6c7db0e1a47326b2cf9b0fb53a1e2be8e869ddb00d46d186d91dda1f627ffc15d1ffd3c8e3e985891aa13cce3e985891a1d38fe6e280ff20dd34a688f86811c72016c3ed4eb58fc2369475a52019ac61d7288ac73123613ad63f08eb520c61db439e8c9aa0a3009404c80ba9a3b1f6c24d8d1ca1171a048454e9d9e060e3474e8d00a0bb0bcc17e8e8c9eff3bf471c4e819b620f9c3ed8daf1f353ca66e48f29193544361e183c12219379e0da8de69de30c6c7784c9580aa3252804d00921413ece080833f01163bf41ab4e659cca3ecc0584d479a8e3a02698cd311efd488e3648f990a2531fe63f849d0f96488c3ed805719ca417263fc49d0f96488c3ed8057109a339463f8cbd1aa131fe3e087d29e6b3714262903c9e4b3c943e84cbd9b8a32f282ec10523e932f61928e389c0319e43b6879a9e531db43cb5097a12e1f4a8c4c4c52311425e2628e1e9e6f3cdc3e94deb8fa61ed46f551898f76462267dcb9f1c95325608d81611d85391e02a8e4698b3040478a5223a4460ca40808c589c8f069c7234d459a8a3252846c777211940461d390109987330c67d4f37898a3cda80bc7bf18ed469e3e987c1244a35427cdc68123a534fe69f8f9a9c0b1ed43b78e54a447213425084992446041470287230352469c3f090170e1a425c7948e011b1632f43e85017893212844268e050e46469c3f0849d244606a408287cb18b2447c80b91d50f26417486e8e00a02f36bc80b51a78f66469a84bc7230e1a1f048ea90969c0b488c082849d0f962134250849919ca3814781838906ea0df41c387d9090206a412b8f351eda015462c8c7f2052447c19087d120a215442a691150a2d41461ba83891e060e1c0d48f3500aa0df463f87d11eda41446d790169c0b))))) (q (q (q (ReplayFast.packedGroup 6 0x15e40d488250356068c6f68f2102fe05f49108f5f1c7239440ec80cd019608348de8bf10ebe3a3478186dd17b20fa43ec82a51e313c8638f87251b8a132426085790fa244043e58f211eab11f436e85150ebe15746874f218fa2371488087cb00f644fc3ec869d23ea0ad43ed83e91e062f9c37b90f69a97493c34d8cf10fb2350c2bc9111249e131403d8dc50fc22d5c5b08d4b1e423d546fc8fbd035220943e88bd5143a26ec3b1875d1b0a3c0c87a81271e0e343c0bf922118ee15747b287db17ea427c8584f07824e1b4c7818a3514223c1c65087d12182274c66b8a191fc63f740d48a5b198a333c7f08f3f210e3d744b18d33136226fc4e88d41142e3f947ef8cc315163f6c5478a971ea61f6403d8dc50fc206ac0d189db1f7e34fc50a8ff11fda33045448a95155231cc11d90f922c63b8c02d8a870fb62abc5498d49154a34446a38b8f1b1a331c8b58d3119a23b047f98fef197e37f46a290451bf63d6a639c1271b0a1f646e2807b227e20940d187d117f631cc3e5918719ba016c0b587db1d9e376c92883d10d3a486437b92531b2e370405c8e2b20ca09846ee52518fb20ad41f451879f7e1f6403d8f5f1ca23b0c06382110412376c7a191bd03b22f341e88c0b230d31ce093807b00aa31cc0158e511d860ffc06382111932376c7a190f397e602e287acd430af2493c6e2807b227e3ef40d490f51a1d3c668678f190fc543e6092805522c7458c76150f59d0643d2927cfbd0352477a90cc7db0fb21e6c75c900d192617a46cb8c9f1b8238aa77fc1010fb23d7c8148e39219e1f8c0668f19970a02e27dec7d11a8615e403d8fbd1b8a44fc78c90c31dfe38a412b923b0f221f8489a871f19e61cc46704f199a8637447de869b1a8615e478c8d0e9bff17a46ff4f198fa201ec78c81271f7a0e7c90c872503b206ec3f08dc51a8615e4741924f0fb643e43af855d219a1f2c73b8eef0e1a43ca87cc39f212148666a1857921221d7278ccd431ba2350c2bc8d0f1f7a1a6c7de8e8300f6371489f87d11a8615e487a87251e963c643af8d850aba378c866834924313c663e88fbd1a8615e403d8dc5227e3a0c87a87250fc23d2c6f68f030dba0f8c15a87d8a49f371403d91f4a1eb1e5c3b18e5f1b0a32427decd430af2477c07f82571d06174a7a5c1191e952f565ea8d430af23ef40d492809f7b2f546a185ad0af24a042e98dc51d2e460c0f2900300f633cc3cc4bd59a8615e43e881b117aa06a47de807b1c3241dc8478cf30252049c0bc8cf10fb243d4183924f183e4354895ce51225638e2927c7d10af23a0c2db922f249e1f847818ded1e3243e287ac7d1036201ec67985790ec615846874fbd8af2131403d8fbd20d52f566a187d117aa43d43ed4fbd8ac233cc7de50f5a30206c42bc807b1c3233cc09487650aca43d28c0c6dd23021f625eac6810fa206c46a1857917aa16dc928807b1c3241dc8698c1f19e604a43e5913d233e44447ec906b03da027c8d78d0d0a3a397c2819254a4a3350c5ea85b70fa215e42629251043e41aa5eac7d103621f8411a807b1c32423c679812719e237b487c87d9082246945ea8f44a4a31f440d88d430af2197c03d925d03be33cc848818102e2061492850d9a1b21f8c1de9278980b423c89f872519e21e443ec8daf21ae4694602809301320f041e18ded056e1f8c093804d031146ae3e887e1046a3242633c05b074e319a6a1c07b1a852fa66b38ec2a04f409c3e54d439a862fa482687251b1e1f2c89d872503ae04a43a885910a2541366e280ff23bd2fa63e78d4317d2423c826805b23562ffc8c4913f19f21e443cb90931cbe1dbc3f084091bda3d147a7823f047a39fc83691471c7233641969137188a39d48969007174a3a4c06284211c4a479c74d8b7f035649fa8c4cdc501fe477a5ffcd43209a016c3e78be90fa2449c76390770fc20fcc080913f227a2ffc83651ab8f9e163c8d5918901fe3cda8d5c7cf0fa246ac07f913ca09b1f3c6a18be9211e1f6c3408101209a1e44702879721261f8472f84091e8a39fc2c88d0e9ceb30940eb81b51ce92fa609383f103ad413608087db0d021f3c6a187d10362371c0ed83f3227a46ac67c8e8d0f2e397c826816f1ca1389e3e887cf0362076c1f98cf91d1a371c09287cb227604a42898f031b12389a8d5c58f1e6d2ffe3e78bff1829449e3e78409224d47067468e278f9e1f440d8907b1af605c40b48e2707cd32de3e7841b230a32da6a1c7cf0b22040489f8d430e4a075c093811923821f6c02d91ab2312446c5f481a92476400c12b4be99bd6343c8a38e390fc22ff419691371bda401c20990a317d202da8d5c7cf1a861c9483b87d0a3831f3c6a187251b1e1f2c0eb8119024e04a4080859123824624674919f03d2078c8d581a904ad46ae3e585911bd6477c3f08f451bc63e0c6f68e5f1c1a46ac6d791a524860d2471c5189a31236fc88b87e0a3831f3c39290770fa1350e08091f519e21f64080913f0b221f3c3ed8d43211e435c8e081271dba38143c887e11caa36bc8498ded1cbe343c8d28f4f1d0605e466c8f451c72401c0f48be31f453b7608087cf0fa23b7489ec1a924193b7667887cf0b2204043ed8d43211e1f6486b91c10fa241dc04790d51dba3bf434d913d1e1e1d740c090909dbb16446a851c1984a38640eb81e903c6) (q (ReplayFast.packedGroup 6 0x42ec2bc925f17463edc863925a9f1b075c0948f94999b01ec3e8913324be33343e78f8d0b1e06c46e381db181a0fcc7824ccd8afe497c6668f371e6b03fc12b4ccd999a497c79a8e8324653336738925f80f61f4492f87cf036244cc0ef81db02521c946068ccd0db2472485d85911f2a397428d875d0eca368c18391af016a02c47728b971d12342c86f8169024a05ec0bc91db1af62ee437e90431f861f2c5f185e5172547262ca91c8999b33342c890ba999b42ec3e8925f0f9e06c40ed83f303be30348998169024a1f2c78291270fc2333489d8dc501fe3b9479c8fe8999b04a43e887cf036233349108ef69e0b1f443e781b1098a3c1477b8ee5843e3b92666c513199a147292fc07b2266497c36c858124da431c637851b0fb204a46f98e3aa4db040485d926d025237cc89f91d2a4db1f44899925f24da42ec2c086d90a2604046d185810db202c45f683071bea04940bc87cb08fa1f6417d8e8d1ca149b692f858122661b6432f925ca4bf44cc92f90bb0af249b438090c70dea1f6c02d91432136457e6d183050161450e8a1851502521b6c8af87d909c2409a936d0bb0af2426c93690bb0af2426c85d913f23a52e8e61c8ba2a4bf15fc0d48f36a26701ec89987d124be3ba43e7520d81fe48327c3cf871a1d3bde3e78ef71a15497e92f90bb0afa30e46944ce181fe338292fc7d12266497c755903f195642ec849811d1dd23efc6f99165060e358c07f865d01f203f43ec838d1e2200d46db81591b222e0c7a6839f07c20f9c5e48c3e9e9b3d341528f1aa2cb39b408e8df322ca15f465591e11fb21d8c6c29239073e0f8478681ff04160d346ac52398fc236dc7a6834d2471424e89990930202358a849d1331d56424c0918381073e37cc1f08c77055a1f6a849d1332176424c6f187e10fa244cc6558ded24be15f475590171b623c0c0a98df4a02f405c3ed4de38afa374a849d0bb2186474c3929164a07f160c32f903f212619e4340867f0fb634d46f187e124b2089407f82569bc73f648e78cf2a4731f846f692391bc5424e2c18f370b0640fc082909304ae483476291d2a07f1f4c7c6903f1d8a301a755c1a72265405e08e8df3202d497e89987d124be040475581a719560e24932911f0d022e2471c91a920661f6c02980b7016203046d88b7d21b13aae09183f11b05499689c9265034e1f4c65583891d5645946b891990fc216dc8364d719ae232ac1c4811d1b6e327465c87d91a6a1f6c30e8e6d0982132483a8dcb0f9633747dd847d0bb236bc929905507ce3c348cb850309c23e4467581670fc219742db9025188232a47da4eaba2721f6493281a70fa632ac1c48eab22de360c3e58123239a36c465291470196030482e90d917a700940584eab8e4a0fcc8cc91f1229e3aac3f08bd305e616dc05b87310cba15f480980a320be30d476a52678fa637149338c38a29f1c941f98c77229e1f6a932c0ff22721f6493281ad01fe095c1118cab0712447c3408b891c7246a48e287db00a63dd41008db1004a076c1f890d8a4cb06b407f8257218649943e5916d1a6a04748918cdd1b9545b693287cb22da47c40ed8201228d497e32f913324be1f4c26281a70fa2479c90487e0a3cf32ac1c4919922de075c09191e71bda1f6c1f18e81056a1f2c3a890b6a3331c941f88ded1d01497e899925f035a15ec79a80ff177949968f8916ea4bf44cc0d680ff207944ce89990ba9d8b08947a38ec49def1f442068ef69d8b1f843e787310e4233cc762925e9def102c7468d7b1dee41ea899cfbd22661f449328d430cbe198432e87d90eaa46642db87570e9601ec2bc906b183e35d489e91831eea44fc805850b1b461f2c93e8e00a333197c3ab866124ca350c2bc81010fc201ec7b48d71233202dc0588e5b1b4641ac2898f470252075c8bc83f30836428c7b08f58a4cb350c32e87d90cbe49943e5807b235e1a543ab9120a26744cc7148d430af216dc2e951339c523ef43e8807b2332131403d8d711b8a44fc6a187310af249b43b4924d22661f643b5879b216636bc37b8fd29a971f446b881df041607fc6484fd39fa61f6a7b4d1991ae237b272dc1a919c135c609383f103ad38a63f08fbd1a8615e43e88e291b8a131403d8d71227e49b48e98c890f2e303c72f8d0f1e8e44cc3b48d850aba3244866812707e2396c3e551339b8a15e436e86d31b1a1f646cb82ff226549b639287511be63f54094926c9ae301ec6e28d710e4a1d447b48fd524db49b48a64d71898a37142bc8c770fb6451c82e80b11b4635c46354e299a8615e48ef81a91aa638a2670c22504ad3ef67de8d430b5a15e494085d30352371403d90c3227e1e446d58df319e6095c38f91d90252338439f851aa49f33ac6f68eb49f7b350c7de81a91ba2493c34d8d4b0e4a493c03d8dc50fc2350c2bc8fbd104a1f445ea8bd9024e07647a5817f244238e4728820d21621f6436e875f06923d0a858c1270e4a371403d913f06fe3a3c8588def0f961f6c244870d0bd21a748064f4b824e1f44262807b0e4a3d2c6e2913f099213042bc81a9104a06ac0d191011e423efc3e583cf07820f446f88f550f961f44392807b03b206ec80e871f1b8a1f6485882610fb642e434e83010bd23bfc66e900d20aa1bdc74290f71b1a1cfc6e0926920ad2f663e884c500f61c947a58dc50fc2) (ReplayFast.packedGroup 6 0x3c4c0f481e30fa237ac7b05077a24201ec923908f1e6a1f6c90f8d431f563e9c83b8d8f223633a409487d10f96144c8cf8e0d1b4607a40f18f731bb637ac7b04f35a24201ec73d521f8b221f4c0d48bca9cfb43f43e751c98dba47226a1cd430fa603fc73e4d43823a360c6a1921e9edb35442e98f6d1e69487e890921f0b26197c7d591e11e02361a6a1c11d243e197c890859300f61b647d3521f823a487c07f807b1a861f4476c92670f9d487e90f811d00f6358c8908d430fa232ac6f28d8303be3b6439283f90f9e15f47ec91e10ec61f846c2842d240237b47a2922104020f9c22090329a87350c3e980ff243d3c4667887d89a8701ec6a183071ac619746e280ff0fb23c4408e807b1d0e1f3c01a81df03ce0e340d381589a87350c87387cf023a16b42be8f9500f644846f28d831be646b46fa83f9088647847ec87e10db206b41f38ce11bda31a46578d8ca1cf04746a180ff230601ec8908d8303be37cc1fd8445215e400c873879d233a40ca7cac0ff230601ec890811d034a495c7ca92471bca44fc0ef8df31f62110c3ce87db031e06243b79003213a2edc3f087cf1f76443c3ec86d9236d350e8909257087601ec08e8df303be379492390710f9e06cc2c88d0f0ec637ac7418d851e89448689092571a85379e3e7808f1bcd448689090c31a860e343ec8725084633c2861d0c31b8a03fc8ef50c3a1861c948908e99181e474c03d913e9d333a646a190c320a21c9492f91212216438469a87db1c0a395472f906f20e23012837c5931d1641bc1a68eb0980b350c3e7872524be44848618e991a6a1f6c70287e120a201ec602510b8e4a3e748e9807b227d3a660d38d42a0e315f494052018b224802837c4c50b2641ba861d0c31b8a03fc8ef50c3a1861c9463b87db20e21c0c15691e4a0e3448439291d300f644fa861c1a71a8541468288d430e4a497c89090c3023a41c474c87e100f6077c8858daf1f3a063c5db9198a21744846a18f9b1a6a1f6a838d07101fe460a838cd4301fe01ec83850c3a0a20fc4890925f2186442c6d787090e060f9c65287e11c4637ac3a68e2c994b350c92f912121861c9463b87db22161c0c6528daf20a20f9c6ec87cf08360fc48ee83c31d0641b2885d25f2242430c6ec872508360fc46a18ee722163aa43f08e8324163572861d0c320d201ec07f913ea0a3069c6a1506da4be4484903807b0e1236bc3928c770fb610941f98d4320da343c6e287590eb63dcc77d8cf9016e414489680370fb2453c0498f67063a40ac908901f057a444c886902e9d5301ec6a1906d1b8a41c274cc5af1d321dbc754807b227d453e1f987e10b5e1dbc8368ea90d22453c88f916100b63674818919d20cd44863e98105243e350e6a185912242355407f9121a242350c2c8925f1b563ef436c9245250236fc8ef8d0f0f9e3a0c03d913f211e456438086f50dfa1f6c02d91471c722ff41969007225e39a487151598f221e543928df31cbe45640938f831c0e3d126d5d1211a86164492f807b23063ef489f86d91b5645ec3c8923b0e4a1c7c6798df30ede397c8ac8bb3024e146c8ec8f449a871f4c07f87d3035240f28bdd1210db236143af8e5d060e197c07f872522f601ec05891591b46144a890c101224242ec6a18c5d22e21c0c6d78e770f963edc0948e3ca2e345c403d91f1227e37148ef51f1a24242ec6a1807b23e245647ea87cb209a44ec8eb517198ba44843e7807b01fe3cd489f900323061e5262ed1212176350c62e807b03ae04a47ea87cb020238f603d913b23ad317603d8c5d020244fa62ec7250f2e44843e7925f0ede1f8472f90bb1a861c9462e87db1c7a45c46df807b0dfa1bd402d83f30e360f548c48f4f19f2451c71c8bf9173e44dc73a8bd7036a33da8b8c24b230538f602d925f0f9e35cc77390690ede1f842048e3d1b7e01ec2c891709c7b1f3c3f08409223e0fcc123824b1c7a38e46b081c919f5493e08c8127249d448692f90bb0af216b468785d31b8a460c03d913f0f2247c46d58fd522b21f2c2bc913b224231c47bd525fa4be164485d525fa4be44cc3e8807b183e483408e8e6d1aa237146f44c1fa4be01ec85d8c1f1dca04746fa81011ac53b963e8925f21763b946a885d318723d1c0d682569dcb497c03d8dc520e13e560d28f34983f1b64899520d834a3e727c6c3a704b6049c1bf8deea4bf44cc3e8925f1f1a1b649068591183e1f3c0d8807b19d2386467981290eba1d947ca851b235e3b945d18c0d0dfa437a5d1c5910fa21f3c0d8807b19e62e8a60fd25f22661b649068591183e3edc8638ecc983f497c9068591183e3cd46a88f8d24be44cc36c920d24ba01ec8938df302521c947ea87cb247e1f642c88f951b46371418080b0a24f497c906807b0b222e8a60fd13324be483403d85911d06307c89f91270e4a3f548ac87cb247e2e1c18087d8a24f497c906807b0b223a0c60f913f0f2149762c8865f00f64972906c7d301fe40f27c6d25f22661f4485d8f8d0f9e06c49068ce91c320fc41f991271b5e1c0438187db00b6440c763906d1ace3d1c20591daa24f1f447c687cf036233a41f983f1224e1f8485d8ccd1dce3052666c7d12266333485d8f8d0f9e48f492f920d20d948f603d8dc524793e36666807b1f1a457c07f92669f1b01ec85d857922663e34392913300f6))) (q (q (ReplayFast.packedGroup 6 0x338c85f91d920b5306e3e0907118361f428b9c7c11dce46f2718c11d03be1c94718917303c63b9c7a2504ba23e0d1c3cd8e5f2095437686e9276a5070c1c3ae4e5d9cba1f043e981a91ce1397672e87d3035239c272ec1011cba164c9419259244a06a45de528380f61c9472e92831cf244842c991ef0fb20ad48718c0d1c8604947818f8b1d3605e48ca87e11fae3c3c7288e0506421f446828ebd1d1a100c1a98bef19aa345a871d28321c6164c8f787d9056a077c6ca87cb1cee06a476990750fa13656941859323de1f6415a847918c246146ca8d9f223e37343e88b8303621bdc3e7917524f636326e6ced323061e426cad28318c2164c8f787d9056a1d7463c8f8b03523b4c3e88b830362494c93d87ce9da7448470292810fc21f3c0da8ed29cf3164c36c87010eba367c88f8790970744845c15283a2423f5c3ed50e38b2647bc3ec82b5071a069c1f090911f3a1d746cf911f0f212e0e0dd91c91705397672e87c11789397685d9121020201ec3928e5d0fb6438c9018d2b1c72315c75987d91ea236841838f9900aa48563e584eb2429438e3928e5d0fb6438c2c89121020201ec9418e790fc238143e88d950fb2435c6e68c57056a0c043e5911f06360c848c2917f1b52401c8bc900f0f9e04a488885b70a3a34b46cb92530ed61e6a6cac59102021b7488a8d950f9e3e6470c81290a2539e639290e325064484080807b1cf21f6486b8dcd18ae0ad418087cb06360c846da917f200e45e43e78129232a46348a64e798e4a438c9418e5d0fb61644890810100f61b747a891b11cf20c1c6c280b701623e647788d751f662df42898c830252494c8bc8db505760ad48e187cf0ac647548b38bf3014a029c7e78eef0075470e03d81df0e4a423c80381e31c320ffc3e88ded1c0a3b9c6ae5283a242040403d90eb1e1a069c08e87d903123d440268051060e02dc0588b7d02ae0f841f382a7177e3cec3f187cf1f664a0a72ed12102020c947fb8c571ea21f62871c5912242040403d87250db2438c72e875d0eca0c1c7fb80b10fb62df438091c31cde360488f91ed1dce459c1a88b8920661c745d582a705760f4c3f1879f1aba1f84741822f1a1d470e890810100f60c1c0588da31fee1f6c36c8591238639e428a91d7190604a48bc8c8f06a244a61908da8991f1c0436c82bd07be0ad438e8e7703121f643e58ee1230a323c64f51c38fb61c04080807b060e02c46d18c4b0db243ac6bb815102aa055c3ec87cb0312470c2ec918519ba1c748248ee118fa309c647912897073b4c3f051c99c0a3ffc8e7d1cf0fa1487e6da87e0a2431efc8904dc5a3d239ca890d1210746371490f859500f647240d490911705371690f85951b8a392c8e487d3208e41aa6e2d21f098a37147074e4b8fc2472490f8595224201ec72581a91706491c7514b839c86075a725cdbf243d42d67508e830f9e423c85a8e4b17064362684c7752115472690f912107da1c948e487d90b2a197c7d58d091b7d487e080921f0fa606a45e5524783ae491c8c9521fa242487c6ac90471e6a1b743ec86d910aa3c0c03d83a31daa11246b58d0f215606a40eb81db248e435c0f183e7023248a276ad121243e35648238f350dba1f6442a807b063e0cbc0ed8ed521ad356690f8f35224235643f086d91e0601ec1d18ca708923de471c87cf1ff2075c9238e16994f3a0c1d187e10dba1f6436c8f0300f60c7c1978faf0f9e3de42d68ed10fa2432c6ed8c9922822fdc5f880b9024e37bc13e8f8b07d2068c1e090cf01820d0c6534d598fc2487c79a86d91e0601ec89083a31ab206a40eb924723260f9a6accf3510aa343a70bc1791c2d2fae5f58bf31ab1487e89083fb1e6a1b743ec86d91e0601ec90f8e8320e616bc2db87d10f9e386486a91c0a0e73a0c1fd83f900f641cc3e78f790b5a1f448658ed11f52350a839c7e107f60fe484790d71bda41cc5fc90069a872fc464c521fa2423cd436e87d91a123cd442a8d0e9f5f01ec8d090d69e6b040479a4edb8fa23a0c1f683f907f61d946c28edb0b6e3a843e78faf1fd6484a79acf35243e01ec6a1912119d21f3c8ad83070cba45547ba8d750fb21f2c6d1802700661434289812909d613dc7098f0b03ae37940ef90f7009a05ac0ba872507f22edc8558cbb1f121d948e38c9d21b2361413a83772001456e67487cf1e6a487c03d8d4322423eac7d381db0252144c6d18f7501762e848ad807b07463f5422487cb08fa44ec3ec8cfd17a2376a8adc07b063e0cbc8ad4ce99e6a487c03d8d4319d20c1c7ba80b71b46144c0948c2503c642aa674cf35243e01ec6a191211f563e9c67481290a26368c05d81e32155441618387cf22221e743ba8777193e3e4c90785451b4632b482d910501713b5680e8ed497ef2fcc5fb8eb09e6b3cd43e9921f00f6350c89083a320ee1f3c6898f61219a11247bc913f1dde2f9c3e550cd9ec2344c83b87cf22423cd43e9921f00f6350c39283ed07f21d946c2873125023b6c741913f20d63bbc26084c90d3243343e54f61865244825f3c7d320d613042648699219b4334281850b0fb646149298be69a2741dc3e791210746487c7d58d131eae1122689d21f224201ec6a1831f065e456e7d58fa703b6456c0948d12a0ef448490f807b1a86423c9239077060e02c405b8da3013e144c09481df1c32) (ReplayFast.packedGroup 6 0x1f4c2c88e5d06520e8c3e090710892343c3928eda9dd31f4c774859119a61f4c8908d8f060e397419483571d92077c3f08ea11e81334e094812519a6144a774c07b1dd1374e38682ad0fb53ba63e991211b1e0c1c72e832906ae3ba43e7857d1ba61f847398f791f563a7c1fd83a3089139ce3e987c11a1d3ba608e87d32242363c1838e5d06520d5c77481d703be3b243e883fb036a1f842d787b91ce6343c7b58749066a31327d5ce830b5a3b4268dced70fa1363e6c787d30352346a701d0230f95363e6c78e0302021f048908e5d06520d441808591224239743ec86dd1f563f543e5917f00f6075c09485129c07397408e85910f82380c84c86d900f63e9a701c11d1cba1f6436e8fab1b05495e15a8f01057a468c92b4ec9a2420ca47648e03173a3c4a7ebcc190891363e15687db057a1f0472e8591056a3c048d18fab1b1e1f2a738c3e31ce20f82918d02324af0ab43ed4c4d8ede16bc626514b9b5e494c8f2818f195e0dfc8a54e71873e37b26becd6f1af9355e38f8d569cbb39743e981a91ce13976080807b1cba495c2c992311faa1f2c0eb81db1fae1f6c63090231c86420c08c81270f823c0c74d919519d61f848e48ea11de61db43b791ce9cbb495c72e9257246201ec3e091831b5e3f543e581d703b63f5c3ed90230dee340a894cc8324a5340e84181270b26390c7398fe71a053f5e8908fd6a1b71f0486d52578202436c9188fd50f96495c03d81d70252076c2c891290fb21b7423e8512a46348c43e9810521b548c608092309cbb04142c987c11aa948c691887c11cba10941f9872522423ff43ed92810e1a480c62883570d0a01ec71c9033174a060c0ef4ba58f8247245d28cc8a503448472e84251ffa1f6c91887c108460fcc1f8841b0e4a4a040e79083024a1f2c8118c6106a20d4c74d91950fc2381491387d123aa420c09287cb023a408c74d91950fc20464675918508f204a42c987c10dee47940d581791c86147481487472282365c5d590b520c54a068908e5d084a3ff43ed92310f82108c1f8841b0e4a4a046728077010a07243e58c6108f246148d991730fa2408c1a891ff223e037477e87e10f362fa46598fff0ed632e464d8f6f193d408e15e82b51e02468c33187d8a36744847fe87db010a1f2c8c280770f8236bc38091b320460d441a98b9923fe0fa406e8efd0fc2388c761833b176a38942db8c12a503448472e84250f821c940ef92811d2a0d4488f87909d2b077c94091211cba10947fe87db24621f041f983f108361c9415e82b51e021f6433184811d2a407c3e585d500aa472476187e11de22edc6f65281a24239742128ffd0fb648c42c987c108461c946d791830e021bdc38391b3204647941f492810fa23da43f08ea119454a0639292811caa488463a87cea047164c3e082bd056a3c043ec866309021da48118c81185e494a8d9cdaf034e391c8f291b321221f2c3ec8663216d3bc60ef8ef120962e9481950838252047409290830f9548c63e08e5d084a0fcc392912100f6040405b80b11b46395c3ed923122f23d8c8ab91d506a1455e08e81290b223c042894f63a242040472b87db024a1f2c8c2842500f602c46d1811d0252164405b83f30dee3d8c6d4808f22ae14727b1c101084a01ec0588da3023a04a42c88f010a2548c6890870d23aa48c28bcd1211cba1094080807b016e0fcc8bc8da91e020af40ef91290fb2395c3ed859101622df46d187c107e2106c3928f631c4e45cc3e881b11f7e1f3c67c8d4b07963bc475087311ffe364c7964d4b80f6077c3e881b10fb244840808e570fb6164473b8189031e1f2c66e8ee11a9617648d1900d18b641f4810865718a933e689081011b520aec15387c103460f443f18ef1012e41f2713d1210202395c3ed85910f82303c38086f70e0e040403d85151b2e1f3c7138cf91cea078c6f5918e9ec7448472e8425020201ec05b83f322f236a478082bb057a077c89487d91cae1f6c2c880b116fa368c3e0842307e2106c3928f6302aa39943e5874b1ade195c2ec9021171645cc718926b07963bc483e8fff18a949ae3e881df1e1a06246b48d4b19ba49ac6c99048971736bc3808f0d07ce06245db8b8b1bda43643f08097012641f2778d1210fc2412c7788e08a2e70fcc392912123aa35cc1ab876f1991397672e9173104a39c2604cd850f423d128b9c10122e543463e08e05217e1f848688d8ca2e739748b985930f8236bc392912123de1f648ea8c56a2e71f0472e8daf0e4a01ec080917323aa061c71c5173a24204043e08e5d1b5e1c948b987d918ae447c3c85173a2e6302409287cb0252164436e847d0a25302672e8c0900f60e6c2c887250f820e9c3ed9121020236bc0ef901d211e1f3c89487d923623d4488a83070fc202dc05891791de236d47d98b7d172a475415383cb1dce46f47418cdb0fa23efc9154cdb8f9e1f0485f8cdb19c63bbc82d87cb230a365a894d121020201ec86b82b518ae0c045d09128a11f01ec0ef912102021c948478e19036a32743e88e051dce1f846da8ded08223d3c6ae834b233545ce72e8c0900f6164439287c1074e1f6c89081011b5e43ac08e87d903be46c46c28f51060e02dc6bb91790f96461471887cf222a1f847788db50796412c8b94c1b984e41228b9c7cf203a1f0439291731d06306c72d90dd0fa2)) (q (ReplayFast.packedGroup 6 0x162418387451f423dca853c7c11cba3ccc2c48723214e0c746dc9283225a13c493050f38f82303c7278daf1cba16243918d010ec643cc180921f212143ce72e85890e461f0463c8ba91c9e36bc6e48c0f1a023f9c3ed9253195e3c0c8798e7d056a479273ed11f0f8239743918f3318121e5c7d7831f087e1f3c7d58dda98131f0472e8f330b12488417d87230ec6361472f8f8718122fec7478ddb0f963eac73e4fe7a23e3e34155833119121e5c7f38f870fc143ce72e85891a023c0c39187c118f2303c7278dc91b5e2ea494187db24a643cc7174f438a861562879c7c11cba16243918763223e48847998f7f0f2e3ebc197831f087e1f3c7d590f31e853dfe3e08e5d1e6616249108caf0e461d8c6c28d011e06397c7c38bdf18122fec0938e8f1bde1f2c13090fd0f9e3eac879c503193237048795283a23e1f0472e8723214e3e341558331063a32248968fe71b2137263e08e5d0b121c8c6e486d9250543ae8758e4ea3631f0472e87231ea20c1c8d84c83a27e3c32727ce5d0e461f043ec8e4f19060c1c7a84c838f8239743918cf11ea23ff432591d52436347471c4f0d8f221e741d18d6b9ad61122708ce370fb63e6c7578e109c9f397439187c10fb246c41838f50a3631f046078daf1cba1c8c2c491b11c9e33c436e8ffd0fb61c1c37b8f0d1cee3e943e585d908fa145c6418d9724a61f3c61b9037016e3374047809f1efd3c3636e8e5d0b123ab471c921f8f8239747998ffd0fb61c8c1908329063644b472a87cf1cbe3ee43d08fab243d393e7278daf023a3c340d380b7016206245be8031009a2e847e68f3106ae0d4415392709e631f0472e872319e13f360d38bbf07ce0de41c08fcc974336bc08e81a71c6e1f6c05b8ba903c22e84058803116fa397439187c10b1246c4798832106520c6c77e912d1b5239545f980950f9e0a9c72f91c71e853cc639187c119e1393e72e87230f82162471d8e4f0e021f6c19282ad06a134e669c86d906a20c1c3ae4dc99cba162436c8fa1016149ce2c48723191234bc6c68d00a3df14ec8f79272a37f1f442d791bf0ede447c6e48f31206542ee88f84450f213ee66c287d30b1248841e88fb91e65347602a8f2f1a3947be39c853b19353ab672e805502d61f2c7be8eac9a3b397466e8055240a34743e54eaf80aa1f2c66e913f224544a661a912897532ea475791ef21761f641808be4a17742ec72e872321b6460c1838f50a30739742c48e670e46436c8f791830f22322c6bc8eaf17520d4415681a90fb6095c89a8bbb1dde3e7a8f7ceaf175247bc3ec83011cc70ad41a851bd9cba1c8c6d786f71cee062466e8f9e97773974733872321b62ea47fe87db1caa397c757835105760af41ab8bc70b1246c40e681d3016e3dcc5d78b7d1b462eec6d7879119163bbc71c87cb1ea248146258d1c977736140c78189238e01343f18bbb177e46f468551ef9cba1c8c86d87d323de0c1c7a851ef8fa6397486d8f331d061c8c2c491b11d5e2ea41ab835123de398a7dcc7a11ab9398e5e38d851cba436c73381d30e4602dc7b98baf16fa2e547fe87db1caa397c3d087e11aba0f0c1e583d11cc53abe72e90db0e463abc8c191d49d5f447c5d48e5d1cce07340e987230fa61f046448eaf0f2d3e7e3e58e5d18fe198c70e8c791f3d3abe3e987c11cba16243918f331d5e1f647dc8307068a42127dcce5d0e461f4c3e08f8123aa36bc7fa82b51e663a0c72f83250fb61c1c2c4832106360d4c7dc8c7f21e239242cc85591c8a3e947be816b173640a27fac1a71fe943c61908e5d1dfa3a7c878926f0fc139168bf84f122ea147472285589f73435c8968da91f561f3a757ce831cbe397439187c10b120c848d88d8517be1e843f08e9f1f56318a5d4ce5d1cce1c8c3df913f0f22303c5d48e5d1cce1c8c3df913f0fa616243cb8e5f19123abc79192071e663ee45ee869b206602dc74187d9173e34043b183ff1f9232bc6044ba99cba1efc7338723227e1e44607879706922f763e985890f7e1c8c7918f330d3642165ef87629f7339740e98e670e4644fc3df87911f721f4c2c48daf191207349039085206638e45c490d717ba0ffc5d480511ee6009c7d08f031b1a32bc8a490d9219e068c7404fb99f6e3ee40b58e389e7b1efc3918797237e1ddc91687e1241e326c1e087630e723cf2842c7bf227e397439187d30f2e397c6448589240e3ccc7419085060e0bc43ff90151f0e3eb45fd90712439421672e8efb20163dcc3e58da31f4213c46c686d30a3a454467a8c351a1642142ac8d851f5a126c69790fea2431b647d050ed8fb612248764e418b1e39026c0c7c31b0137463da8dd0990b40dc6428c3724a5397672e91211b1e2f1442e8c590fb134663ed87cb0fb2176423e90210252049c81d8c851a321f3c281925323f2306a68cc7d90f9611f43ed85d9016244b481680b71a3202647e8803f00752f16080807b178a3ba48908d8f060e39741948d6f0b222f9478f87d91f32144c09481d707f634526b7cee92242363c1838e5d06520d5c1a88bc7057a35bc7fb8be51e3e0aec85781ad0fb61f647ba8f891aee02dc01b80250f96176476d8dd31d66412460d8cad0252360c6f281df0e4a0fec0f18e9f0f9e1f843dc91149db704741d191c69dd301ec72e87d30b223ba43e78edb0f823d5a76dcee90f9e) (ReplayFast.packedGroup 6 0x327a75cc07b1cba162436c8eb9060e3ab47d080b09d5b1b6475c83070fb23ab46af8e5d0e461f0c7c09145223a192c1568d1d1c713ae672e858921d63ae43ec8ead1abe397439187c321d638cc09491d51c220c141a883d91f4938ce87583051d5a357c72e85890e461f0c7b98da31c66475c3e58d3523aa1f6c69d8eec9abf1c046af8e5d0b1236bc8e58f9d1cee04a468f87ca9d5b39742c487c30e4643ac75c87d90dae0f6c0d38eac9d73397418491211ee53ab67568f811c71481e0d49206a1d701ec5d4cba90fa606a481e4ba99752397439185890f8243ac75c91bd23ee1f6469c8d9f1a023c0c72e8c7f0f821c8c6418d27056a0d44717882507460e7c1d383e30fb643445fc8d1a9c5f1f042c487231c5e06a46a88f331dde2fe476b8fd70f961f446bc84f10b32156269cc7c1056a34e26b5cd6b0f213e6e89f8f9b1ad735ac3ce51bd8f8243ac72e91bd23ee1f6475c8e5d18fe1f042c48723181e481c62990331dde0ad43ed87cb06a21bdc2788ebd1a6e15643e8853f1b1946f68de87d9034e36bc7ce8ff4a37b46f48754eb98f82397439191d521d62ea43e08e5d1d7247dc3ec8723191236bc63f8589181e48dc64387db0e0e354425991751b1a137c2ac8c350a3948de91b87c11cba47dc3ec8c7f0b121c8c68087631fce36346c287db2122137c91085590a7e30d46e183290f9639547478e5f1f0e324275ccdaf237a1f647fa92378f8239743918f80a37b39742c4811d0f82069c8de9236992700ac7d087cb1b1a324c75c4c6598ca3ae2875d0eb1c9e1f0472e858917521c8c5ef83071df636e46e487910f3a3c3419884471f5e0cbc62c831f0fb639dc7d287cf0caa1f2c8c28b87220a1d147108eb9192631946cb920f23de30a42ac51058f823c343c88447234a1f6c8c287cf0eca1cc43f083b9232a06240c78cdd220a1f446b4816106fe37bc6ff8e70a20b1f3c3e0879d0b5a1dd46cb91049a0f48bc7994db9860e3bec3e08e5d0b121c8c91081a9104a37246a88f330f221e7478683311f5e0cbc62c843f063e36e43ed87cf0d323eac6838dd120e2326478186d321962fdc5f880b9024e3a3c6f78da30f9617a471a917697bf43ac72787c11cba16245d487231a023c0c5ef86d91b921e447868447056a0f825efc7c11cba162439187631b0a340478190eb1c9e2ea491081a3035220947998f511b921e443ce8f0d1f5e0cbc62c843f1f0e2f7c18f87cf1b223ee46ae8bcd20e23eac8ca87d11bb632645c68bef0686433c8324dc9a23e44fc62b4c89a23e1bdc7e08c88a1d7393c8758dc91b5e1f0472e858917521c8c60790f318ae44fc63c83071f8a469473b8fa51f1a1f2c3ed8707225211246018c110f9e3644888842d232a1f447a48fca9823315c0588c1121fa479413f902c9807300c81951298fb636bc8d28c570f82162439187971cbe44a43e78d9122224654929914b031232bc29c82bd105e33746f685591bde36b48e351298dee0c1c62b8daf0f82162439191291a0e36347c58c11196a483c6d68f429f8b0c1c6e48c57227e36bc3e08e5d0b1206ac0d18f331dde38e45c487cb00b63f140bc87db201611247f58f570f9e43f486b81e12496349479d81b31e064522805c6f709e216243e083070e461e5c72f900b0f9e44446cb901924a5402e37b84f10b121f0491087232252402c6c68d0698f3393c6e490f30f82303c6d78e5d0b122ea46808c792121304605890fd04fa40b263cce5d0b12340478187230f8231e462b913f1b5e06ac0d18f331dde38e45c487cb00b605e43ed9253195e30443cb8c091efd304662b84491fd63d5c3e790fd21ae30448a48f3aa1e71f046078e4f21d636bc72e85890e46447c879830723623c547fb82b506420c6c64487970fb644b472f87070f9e44446cb8c9f1b8239dc84887cb22fe3e4a6e0c2b50f8239742c4922120e237047688da9017146c687983070f82303c72790eb1b9246c46d78e5d0b122ea439190a7234a3e343ed87070dee3cf47d7832f0f0e0c7c3e78d9122220f0c8ca83c1193e06248a58caf009a014441790b31bde09f405c8b850fc6022c04a8c989e7b2ea472790eb1b921f0460790f3214e3e343ed86f70e0e36bc73b87cb1cba3e948d28649060e447c2c487230f2e3cf46838f031b1a38846578cef0f9e36446cb8539232a37b482b8559031237bc6118cdd238f17a46cd920e99df3e2c15b82a51e06397439180b121ae33bc13e8093238e049c868910921b1471e3e08e5d223e1c8c3cb8e5f1b4e07846f791c7237e07a47a24f3d8f82397488f87230f2e397c5d48e4f21d6372460790f3214e3e343ed86f70e0e36bc73b87cb1f4a469432a83070b121d1489487cf1b2244446cb83c3232a327c7c98189031e14e46d1804d00a2156405c8f3d08da414c3e851298e8a361432483070f82162439180b11b46145c8948559093634bc79487d1249246aa7c6cf8d0556319a853c3071b9236bc3e08e5d0b121c8c79990a70fb61c1c37b90c51f5e0cbc18f843f0f9e44446cb8dd11f56327c6e08c9924c32fdc05c50c59cba16240d181ab0f824884183911f0e461e5c72f8db91a0e3c0c6c6900b0f9e36446cb90710a72415c6e087d10172450404b809d21531f8c1e090a8a017137c18380b1201637043e58c350ab2126c69787d1036243146d34db99cba)))) (q (q (ReplayFast.packedGroup 6 0x359c1c387d91cba161478191eb1f3201ec72b87db18420df41ba838917d2395470290bf1cbe1ddc67a87cf1b32365c6c285171aba35b267ac7e102020e1c3ec8e5d0b0a3c0c8f58f9900f6395c3ed8c2106fa0dd41c484091aba35b428b8d9719ea379c6da82bd07ae0f3473b8f4f0f963a7c2ec922d1962312464d4d6d9f3239742a992051ad935761e792211ab935b627887cb025235b460b8daf07ae078485d835097d31c8c72e4c479cba04a42788c4717d1315e7cc85129acf1f046b38e5d0b0a0404391920318ae1f6436e91eb1ffa0d443ed82bd1a55489668e8e389a5739743918d2b0dba161403d90bd1d7e48947328d771b421f2c2449214a44b39742c29225234e069c5de51eb860e0c146804d678f8204048758e570fb6397418287230b0a01ec72a8e5f1ace3dcc05b8da316fa47ac0d381a90356068c4129221175e475418d8321243e1c1c8038efd0f9e37445f54baf820239741a88357054e3c045d790330a261f8c5c88f7ca3d7040487583051ee6368c03d80b71afe395c3ed8e5d0e4616148f58dc9057a0aec1538f010fb230845cf91d506360c846448daf200e39dc7d287cf0f96365c2ec91a32076312432b90e9184d2e7e72e810121d6395c3ed87d918420c147b9807b016e2df46d1858506ae2ebc8198b9f19620fcc7e38bcf084e176c6c28c49203e36643e88cbd0fc6057478487cb09e238e466e8c278fb6309c60d8c9b10be366a6ccc7cf0b5a1dd46cc4bcf8fb21f6c5e783f31f8e109c2ed8f851892407c0f09081024a34626b3ce5d020243ac18287231afe395c3ed8e550b0a359c0d381a91a1e477c25a8eef23aa0c6c1908c890e0e3a443e790711ba245443e890110fc13a4672e8c7f21d6161403d9007017a3a443ec802b1f421f2c6c684f122fa4062748ce5d0b0a3a4436e8ec31f021452777c3511dde380a6b3c10121d6395c3ed8e5d060a1c8c03d91eb1ace408c7b84efd8f9e39742c291d519123bf46cb900f1f56417a6b3ce5d18fe040487583051b921f642409205031236bc8ea8e38a3d747948f54ec39cbe1f4472e812909be13c427987cb010a01546d38ec307e2106c6b391ab197243ba808ce5d0b0e40443ed8e551cbe35fc09484f10f9601547618165192a021485681011a7942b602a8e5d0b0e48840d48dd1215a40a26e4c1011b9236ca69ecd3d1c1647545ce50119afe404484d8ffca15b48d4856826b06420fbc043902c9c3b1f2c27c8e1c9c1701547054e1d891238726bfce5d0b0a35fa6adcbc91e7535fe3e18c391afe1f0c72e8d5b0ba63a0c0d482569aff35fc2628d551d71401625190049aaf01ec89f4f8199ea37da6bfce5d0e4635fc3e18d531f0235548754cbd809a032c0754c658fb619ec632879c9cc7397c21687989b7b36f46b34f8182020c143e18f811aaa01ec7318cbc9dcf39742ac807b023a40740f04d7f8b0a39726aace5d09d235527c3c79d1cbe3e1c72e4d559aaa397439187c3020a3e0403d8e391cba1c0c6bf87230b12355477387c31f02041466e805b00aa14c43ed87cb0a4a14846ab8d4f193e0c1c35f8e4d0eca31f438e4ee780f6355472e87d11b161c8c3e18f81020a38e40bf82569aab39743e18d7f0e4616246aa8ee71f021c0c799807b1c7247d466e80550fb614c43e5908d1ff6355c29085970b3a36746a785590f3a1afc621849b1bc21d92773c7c31afe39747998e830b12355439187030fa23b9c71d8e1f0fb201ec6948c6b0f3a397c79191211b9e485c7c3cf871ad5373e6e792609f0f036c0bb90789ad71e7472f8e3902ee061c78e81cd1ad53c8e7998f231f0e1e9434c86d90e393b9e72e87c30e0635fc3918f811dce1f8403d87d11cba3ccc74185891aaa38e481991f519ba01540bb80c7019a1f6c3e58db51bae375415e83571e4a3c7474f8559039a06c46188c7f09361f3c5c38bdb0bd235f48248eec9dcf1f0c72e87230b123ccc7508f811d0601ec6aa87031c72060c0bb8f1d1dce07826bfce5d0b0a1f0c6a98e5d1afe01ec8f984e9060a02c46d191d69aff35fc72e91f309d2317c3e19097098a2ef40bf8dc51c7202143e586d91c8135fe8f9830518be35fc03d80b11cba47cc2748da323ad35fe72e87c31f020d446bf82b50fb147ce1828c5f23e63e5c03d87cb227202c405b87d9006e44c48e6805b1c72447c1988e6ea2631f64898807b0f863e041a8835722d235440d28f6ca2d31f0c7c087cb1cba1f648b484f90e061f0c71c903319ba016c5cf85310fb643b46588eb72112176433d849b206e326c61d8ead189147ce3e191f3212e13142e98e83035a095a6e2d11f065239ba8f9ce5d060a317c38187c31f020d5c1c491f309d2397463f85590a6e1f3c6e2903519ba05fc29882570b2e16840c391070ba635cc7eb50359cba38e481a81d518023caa6e2cd0f1b8a16646b98426a3e7397427487d11cba47cc6c58ce6a3e7397463f8c5f0ab21f443e18703060a3e041c483571aa2343c74191f319ba32347928e5f183236028f9ce5d1c7247cc0ea8f2a98bf1c8c72e4e0b9c1647ce18d80cd2069382e02a8e0b23e532f672e8eb90e461f6465e87c318be1f2c8ea80551c71317e75c87d908f61f0c65e8e5d18fe47549028e38997b39742c387c31b5e1c043ed805b197a317c72e87c31ab6337c83f4c5f98be04747db4ead8d82) (q (ReplayFast.packedGroup 6 0x38e488f85b71d06395c3e28c6b186e408282ecf171cba41749318f03070e0e243ec8f991d7d498e82e91e30b6e1f842d687d121ca01ec5de8e570f8a35fc05880b716fa38e47288f5f0196498c8fec3e107ce2e548fe52639b5e111c635505da3c616b43e8807b20ba394278bd1e30b5a1f442db8e8321ca01ec5de8e570f8a35fc6b28f17034e068c0d58e391ca2498c8a08f5f019a3df45c28f03070e45347cc87d8970b1f8403d8b850a16140c7b980b716fa1f8c1e083e9178e0a8482787db24a6398a5c2d1530a3a1f646d180b9170a42a27bec0c7019a1f8472e812909e23df40b28161042239ac91a906107820fa45e3904ea0c31f2c3f19061004609ac6e78c989e2f395c87291e30b5a1f446bf8d650b6e1f840c6818902ca3c5a8f1d1e3240605fc9018e570f8a478c61c8e5d00f62ef48f487d123a202c46d18db1240647a479751d19cae1f1461c807b06120bf417991d10fb147a69018e570f8a478c61c8e5d0f9e439403d8bbd1afe47a42d787e1060a02c405b8da3012602648868db19e060e2475f510d884e44343ed83ed18ed44368868db0a407395c3e291e31872439403d92031c7144de04f808f234244dc8ae51e38f9e3a0c72e90e500f62ef472b87c51afe35948f1909b034e068c0d58c6302f205ac02a805b009a1f2c89f8f7d0fb644ec28e85131e062fec3e88305016202dc04f80931e762e040f4907b1e3a3a3472f879707d6369a5c0cf031d06109c36e87d9054a0fa41e08b810fc235347508c0b196d2fee3e78e8323d216bc5fd8e0d084e0fcc8964e0d860e0c247064c639cae478c72e87c50356068c0d3909b21ca35943e7807b177a318c781837506fa0f7479b8da30a26145427984f1188e44643e587d11bee47a42d7809f1d4e35743408e5f212a1e5a631ce5723c61f1484d90e51aca1f3c741807b177a318c3e892631c7244fc72880b723421e5c066809f200e397c8958be1084e361420581e9249a3c743ec81691b79318e72b91e30f8a426c3e78e8300f62ef48f485af18c6109c7b283f3225935966d783a7074635928c8c37d06ea46447754c2d8f96126c2ac8c2d2071448e781838707121f646109122a3c71f3c7418e5d21ca01ec5de8e570f8a35fc61c91e30fa244fc8a08305016202dc6d190c900aa1f2c2788f2f23cb3c0c1c485129e5f1f3c5de8e570f8a30e4872807b0fa244fc18280b70132024c8a08d7f1e5e1f643e282b507c247941d187909e5f397402a87cb00a2016c3e88e8300f6395c3e28d7f1e5e3abc802849b1b5e47941f38bc90fc605741e18bc1078e1f847508da51e3a3ddc68550c9813e1f443e292170f2e474c72f8daf219206340b2815d231639ac5ca8d5b07cd478e72b87c51cba30e43e78e8300f62ef48f491e3060a3c0c1c4837506fa02c46d185150a2604a427984f122321f2c6858055182d478e2d791e90f9e395c3e28c391d062ef41828427016e2fec1f9900698c70bcc17e85af23d2395c3e28c391d063d946318c98a1cb1c8c72e4c379cbe3de43ca50219b9e485a8e8c05523a21f2a891c7d919ba016c02a87db0f961a0430e847d0bb2448c28b903720421bdc61b90e49e6f3a0c05880bb05fa107493190070fa216bc7b2520580b61f6c37b8eaea4471f6c8a992231d5e140c9294f2f9cba01547979204977b395c5de81a91e6d2ef672b84c50f8a36fc61c8bbc9caf397472b87c123c647dc3918d6718b21f6408090eb00f616247a886dd060e02c46d181551d7d478e6b383291cae040487591e30fb61c3472e872300f631643ec87c11ea20c1c325921b1a3a38e28f1c1011cba16246bf8d6723c63ff478191eaa3ef395c72e8d6718b21f643e091f69caf1f0472e85850202359c1828e5718b21f645f481a70dba315a72bcd670202395c3ed8c1d0e1a0ca47939231060a0d4415e8c590fb22fa472e8c9f00f630cc7cb80b10f96368c76f85d90936128c6328c9b1e023122619cc1d1cba2fa46b383290202395c3ed8f2700f61c341828351057a31643ec8c2122a6488c2988e391866325c7704c9f8e46397264bcc97193d30766b383ed1ace0e8c918810106520c141a882bd1cae1f6c1ab8c590fb22fa42248c1d1e060e2475287cb234642f423e85d919ca38e428b902119ba321260ecd671afe0e8c19484491cbe30749188101060a0d4415382bb06ae2fa472e83e7089e1f846d68e470f963b9c213849b094633946c28b89199640cc5e98ebb174e49d26d6cd671afe0e8c194844902020c141ab83e7089e1f8472f923106a20af472b87db18b21f645f48e5d184242f46728dad0dba39843e585d924ae128c23e8e3918921d2c665851719ba347475d90370dee3e3a730c1011cc142f672e807b217a02dc9028bf3212930763918e5ca3471f6c3ec8f031d4a1f2c2ec91a308fa312468e818d031230745d88e6aa463359c0808e570fb631643ec8be91cba31fc1f692311c3a01e48dc8559203a34828dcc7231cb948c66b3810106520c141a883a31cee48c43e54be98202359c72e84f11cc21f2a6b3cd671e0639742c28be92372340439187c1060e480c6a9876506a23ff462582bd056a1f6c3ec870d00f648928dccbe91cba16146b38f03070e0e243ec8ebf060a04047cc4be997d204048754be99cba16146b3837506fa04045f48c4723712fa63e087d10202) (ReplayFast.packedGroup 5 0x395c6b287c51cce3ebc7cd52739e2e01ec0808ba8a03b395c3e28f1700f630e45d451259cba3c5c3918e570f8a33c43ec807b1afe35948928559203a150429f92731cce46948ca81e0a24b397472b87231aca3e9288fd11f066244926d7cdaf223e111c8e950e580f638e278bce570f8a3c5c87281a91a1d43968728f1723c63f0466e8e570f8a397471f807b177a35fc6b2805500b60134028912307c20f9c7d287cb0fb62f24182913b016202dc6168b7d175a1f8c8fe83c7214a3ad25d6cf171cae01ec3e28e3f177a0c1405b8bad1d2d3f068f18e570f8a397478b8e3f21ca01ec5de8fc11a1e3a5c71c8e5117fa362c3e84bfd97fa447c6878e5d09d238fc03d8537040e4104634879106620cbc6ef8da3236a3afc36991509f83478c72b87c51e2e38fc872807b177a35fc6b28fc1031206345d8918b227e39dc3e8919102ba058c1f38bc9060a3d7c05880b7172a33b273bc18d03122ec48c582bd1c7e01ec72e85371cee04742ac87cb0936128c89d8e511df2493c8fd91a507ce416464d87d91e0639ac2858c491976177c7c9513f977a439478b913f1f83397472b90e51aca3e928f1ce570f8a3c5c8f181a91a1d478e8f187cf1cae1f1478b90e51f82343c74b90032116016c3ed4fc1a3c61f3c72b87c51cba3c5c71f90e500f62ef46bf8d6500b60134028912307c20f9c3ed8bc91f823cec5e18bbf07862f041e3818f1c5a0c146c28e5f1caa3bd421d84269b0b071c78e4e2d9c5a36140e38d0a9f830c1405b51e39cae1f1478b91e30352343a8f1c7cf1cae1f1478b8e3f21ca01ec8f18d0f1d2e38e4801911f21163f043cb51e3a3c61f3c8728f17177a44fe72b8d650f8a38fc03d8d0f227e38e474b81891a46400c8d08e7b0f3a435c05d87db0dee1c1c3ec81512036454a8f1ce5d1cae43946b28fa49e2f040478b91e30b5a16cc2da8e831cba439403d8bbd1cae1f1402a805b227e1f2c3ed84f1060a47940b581a724461f647bc90791e3a036c0e68f732276320c63d8fa10d8e49027bcce5f1ef1448e72e80550f9613c402d91230fb5479672e90e500f6478c78b830500aa1f2c2788d7f1cae35942db87e1177a1f1489d91e500f602c405b8b7d00aa1f2c89d8e5d09e2016c3ed804d19ba0f848fe82bd0126025c63d91390fb2481461085d92012365c8509037187a1d1c82b4c7b80f601543e5913b1cba13c402d87db227e488c8a6851d0fb231ec281925319261e7278bc1011e2d3de67bc87969e2f478c2db87e10b5a1f4472e90e500f62ef472b87c51e2e13a482e8305016202dc6d181551d7e147463d850321f634a473191d317ee485a635c5ad0fa2))) (q (q (ReplayFast.packedGroup 4 0x385474e8699245e174a615ce570f8a39743ed8fa50e1a1a048928c3918561f4484591b51b7e362c12b508b98561f4472b87c51cba3c5c39191251f4a1f6c80e8cf10fb230e4386908b0d0233fc6838dbf0da6368c6498c6d22a136fe72b87c518723974391807b1a1e36fc7418f8718d530ae72b87c51cba3c5c39191251f4a1f6c63b8cf10fb230e4386908b00f61a0461585ad0a6e4234684876f1bb2131473387e121ae36ec8dd8ce320b6140c6cb8c93189e0c1c7ba501d9cba13a47d2c1011e2e43aa892d1251f4a407472e87cf1cae1f146c48c391e2e1c8c67887d900f606c472f87db00b6439418e9137065a484c74590d69cbf422c63b8e5f1cce3c740b98da6a03b395c3e28c391e2e43aa7d2ce5d1cae3c5c3918d65224a3e943e28cf10fb201ec3e78c391b1240743ed90ab18fe46047d050ab8ab2166c8558d0ea03b395c3e2901d1872397478b8723224a01ec8458ba90b3e1f8472d8d0e9f4338547d083070161449672e8e571e2e1c8c3e887c500f644942d78e3f17521f6c02d911f1c7e38e25d4c76f1cba1c8c8458ba8a24b397478b87231cae1f1467887d900f635fc6b2912505560f847818ecb1c2a0c1c61c8e58a24b1f8472e8f170e46395c3e28cf10fb201ec3e887cf0fb61a048928c7f24e631dc61c870d1cba) (ReplayFast.packedGroup 3 0x37647678f791ca238e43e88f1d019a07346ed90d725062fac3ed921718ed43ae72b87c5203a426c78b90ea9f4b397472b87c5203a3e943ec87230f9e38dc84d807b240e05fc86b91371c713e9672e8f170e46395c3e28cf09c6f395c3e2901d21363c5c875501da03a3c5c6bf8e5d1cae38dc391807b1f4a1f146788c390fb2386c6d781871c71407672e8f17203a01ec7d291251cae460470ac7230f8a3854917914d235e174a71bcfa51cba3c5c3918e570f8a35fc71b81d31f1a3c4280ecfa51cba04a42748e369f4b39743918e570f8a1f6c7d28c77074640748928e5d1e2e1c8c72b87c51afe30ac15e8e2107c2)) (q (ReplayFast.packedGroup 1 0x3fc0d4903c9cbb39742c2901d034e397472b8f171f4a43ac274872300f640746bf87c52136488470a8cf10fb206a46b2920702fe05b46ab926f1a1e) (ReplayFast.packedGroup 0 0x3e68e5d0fa6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x2200000000000000100102001000000100020002000000001120200002000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2200000000000000100102001000000100020002000000001120200002000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x2200000000000000100102001000000100020002000000001120200002000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [25, 45, 53, 56, 60, 97, 113, 128, 156, 169, 176, 188, 249, 253] 0x2200000000000000100102001000000100020002000000001120200002000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 12 ≠ false
    have hv : Q7.OrbitH7.ext p d 12 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 11) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
  · change Q7.OrbitH7.ext p d 30 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 29 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have heq : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using heq⟩
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 48 ≠ false
    have hv : Q7.OrbitH7.ext p d 48 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 84 ≠ false
    have hv : Q7.OrbitH7.ext p d 84 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 19) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 88 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 23) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 23 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j12.mp hpred)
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
    exact (j10.mp hpred)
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

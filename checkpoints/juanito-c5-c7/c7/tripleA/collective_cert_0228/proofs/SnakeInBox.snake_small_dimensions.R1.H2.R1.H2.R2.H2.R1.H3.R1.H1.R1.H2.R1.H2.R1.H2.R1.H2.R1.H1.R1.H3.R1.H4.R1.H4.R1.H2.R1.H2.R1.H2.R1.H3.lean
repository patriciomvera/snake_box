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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0x1fa3ec768dd)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x17e1041f83b) (leaf 0xe2dbe24e)) (leaf 0x1171bf))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0xb65652c8)) (leaf 0x1c62ac528a3)) (.fork (.fork (leaf 0x1be1fc3085f) (leaf 0x10fe18268)) (leaf 0x1fe37c6b85f)))) (.fork (.fork (.fork (.fork (leaf 0xa605c0a813) (leaf 0x1322540c815)) (leaf 0x1a626c49883)) (.fork (.fork (leaf 0x1a615429813) (leaf 0xf8dea25a)) (leaf 0x1ae34c49853))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0xcf597242)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0x1da1c43682d) (leaf 0x13c8c8)) (leaf 0x1fa3b46686d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x42004)) (.fork (leaf 0x3105209411021441004) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xaa13422805) (leaf 0x12b8a6)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0xce0a413807) (leaf 0x11e80c)) (leaf 0x1d22c4548a5)) (.fork (.fork (leaf 0xee19c31827) (leaf 0x11e635468)) (leaf 0x1ee39c718c7)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x19231444885)) (leaf 0x17627c4e89b)) (.fork (.fork (leaf 0xbe1742d853) (leaf 0x104e02262)) (leaf 0x1f236464859))) (.fork (.fork (.fork (leaf 0x7e0dc19817) (leaf 0xd95ab354)) (leaf 0x1f22e45b899)) (.fork (.fork (leaf 0xf21d432835) (leaf 0x1408d0)) (leaf 0x1f23dc7a8e9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(up h 126 [125, 118, 110] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 95] (by decide)),(inc h 14 4 (by decide))⟩,(bitC h 30 1 5 (by decide))⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(prev h 1 6 (by decide))⟩,(up h 81 [82, 85, 113] (by decide))⟩,⟨⟨(up h 47 [48, 63, 111] (by decide)),(inc h 27 3 (by decide))⟩,(up h 111 [107, 127, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 11, 41] (by decide)),(cycle h [10, 12, 74, 76] (by decide))⟩,(up h 73 [77, 65, 105] (by decide))⟩,⟨⟨(up h 41 [42, 9, 105] (by decide)),(inc h 20 6 (by decide))⟩,(up h 105 [107, 73, 41] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(inc h 8 7 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(up h 54 [56, 22, 118] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 118 [126, 102, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(filled h 1 (by decide))⟩,⟨(low h 66 [65, 68, 74, 82, 98, 2] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 2] (by decide)),(pinD h 18 1 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 3, 51] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 84 [82, 88, 116] (by decide))⟩,⟨⟨(up h 51 [49, 59, 19] (by decide)),(prev h 31 4 (by decide))⟩,(up h 115 [113, 123, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(cycle h [66, 68, 98, 100] (by decide))⟩,(up h 77 [78, 79, 93] (by decide))⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(inc h 24 2 (by decide))⟩,(up h 108 [100, 124, 44] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 11] (by decide)),(prev h 11 6 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩,⟨⟨(up h 58 [60, 50, 26] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 124 [123, 122, 116] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e03c04807) (leaf 0x1fe3ec5f87f)) (.fork (leaf 0xfe1dc2f83f) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x10b13f) (leaf 0x1298a2)) (leaf 0x1ca32462885))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0xbbd70238)) (leaf 0x1ca2a452885)) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x13683c)) (leaf 0x1c234450861)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0xa213424845)) (leaf 0x16a2744a885)) (.fork (.fork (leaf 0xc21642b849) (leaf 0x12f8ae)) (leaf 0x1ee35c69897))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0xd4da2246)) (leaf 0x1ee2dc59837)) (.fork (.fork (leaf 0x1de1c43784f) (leaf 0x13165b27a)) (leaf 0x1fa3e47a8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0x3906a0cc19021022)) (.fork (leaf 0x15a27446885) (leaf 0x2bd))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xf45e13c0)) (leaf 0x3b0680cd1943104604c))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0xc8589310)) (leaf 0x17e2c45788f)) (.fork (.fork (leaf 0xda1ac3182b) (leaf 0x125643274)) (leaf 0x1f63b4758e3)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x119882)) (leaf 0x3705e0a013a2504601c)) (.fork (.fork (leaf 0x1ba1842e84d) (leaf 0x10a60d418)) (leaf 0x1fa3746d89d))) (.fork (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x12681c)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (.fork (leaf 0x105177) (leaf 0x14968b288)) (leaf 0x1fe3f47d8eb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 35] (by decide)),(up h 127 [125, 95, 63] (by decide))⟩,⟨(up h 63 [59, 47, 31] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(pinD h 16 1 (by decide))⟩,(up h 98 [100, 114, 66] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(inc h 3 3 (by decide))⟩,(up h 82 [84, 66, 114] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 112 [104, 80, 48] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(cycle h [34, 36, 38, 40] (by decide))⟩,(up h 74 [78, 66, 90] (by decide))⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 107 [105, 123, 75] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(inc h 10 4 (by decide))⟩,(up h 91 [89, 123, 27] (by decide))⟩,⟨⟨(up h 55 [56, 39, 119] (by decide)),(inc h 36 7 (by decide))⟩,(up h 122 [124, 126, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 70 [66, 78, 86] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 19 4 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(prev h 6 7 (by decide))⟩,(up h 87 [88, 95, 71] (by decide))⟩,⟨⟨(up h 53 [54, 49, 21] (by decide)),(inc h 33 4 (by decide))⟩,(up h 117 [118, 113, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(pinD h 0 1 (by decide))⟩,(low h 78 [80, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 46 [48, 38, 110] (by decide)),(prev h 25 6 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 21] (by decide)),(pinD h 13 0 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨⟨(bitC h 58 0 2 (by decide)),(inc h 43 6 (by decide))⟩,(up h 125 [126, 127, 117] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0x4007e8fa1e83705e07c)) (.fork (leaf 0x2003e87a0e81b02e03c) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xe5dc4386)) (leaf 0x20230458841))) (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0xb8d6a2d2)) (leaf 0x2c8550a614828c41022)) (.fork (.fork (leaf 0x1c21842f851) (leaf 0x113e2026a)) (leaf 0x1c23746c861)))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a805) (leaf 0x1c628c31823)) (leaf 0x16a2744a893)) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xfb5ef3dc)) (leaf 0x1be3646b8d3))) (.fork (.fork (.fork (leaf 0xe210418829) (leaf 0xd259d244)) (leaf 0x16a2944a835)) (.fork (.fork (leaf 0x1de1c43786b) (leaf 0x12de544a6)) (leaf 0x114a27))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a03405805) (leaf 0x6604c)) (.fork (leaf 0x19224444885) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xd212422809) (leaf 0xf1ddc256)) (leaf 0x1da3446688d))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0xc458123c)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0xf21a432849) (leaf 0x12163b272)) (leaf 0x1f23a4728a9)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380320580a008) (leaf 0x1f23dc5c8b7)) (leaf 0x1b62ec4d81b)) (.fork (.fork (leaf 0xfa1842e85b) (leaf 0x108609264)) (leaf 0x1f636c698cb))) (.fork (.fork (.fork (leaf 0xee0fc1b827) (leaf 0xdbdb024a)) (leaf 0x1f23045c899)) (.fork (.fork (leaf 0xfe1e43b867) (leaf 0x14267d284)) (leaf 0x1f23a46c879))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(low h 126 [125, 128, 122, 110, 94, 62] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 46, 30] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(prev h 15 3 (by decide))⟩,(up h 96 [88, 128, 32] (by decide))⟩⟩,⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(prev h 2 4 (by decide))⟩,(low h 81 [82, 83, 85, 89, 65, 17] (by decide))⟩,⟨⟨(up h 48 [47, 40, 112] (by decide)),(inc h 28 4 (by decide))⟩,(up h 112 [110, 108, 48] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 2] (by decide)),(cycle h [17, 49, 81, 113] (by decide))⟩,(up h 74 [73, 78, 90] (by decide))⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 21 4 (by decide))⟩,(up h 107 [108, 105, 111] (by decide))⟩⟩,⟨⟨⟨(up h 24 [20, 32, 56] (by decide)),(inc h 9 6 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩,⟨⟨(up h 55 [56, 53, 119] (by decide)),(prev h 35 7 (by decide))⟩,(conC h 9 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 2, 22] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 68 [66, 72, 100] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 18 6 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(inc h 5 6 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(inc h 32 3 (by decide))⟩,(up h 116 [114, 124, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 4, 28, 44, 76] (by decide)),(cycle h [91, 92, 123, 124] (by decide))⟩,(up h 77 [93, 109, 13] (by decide))⟩,⟨⟨(up h 46 [45, 48, 62] (by decide)),(inc h 25 2 (by decide))⟩,(up h 109 [105, 101, 125] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 59] (by decide)),(inc h 12 4 (by decide))⟩,(up h 92 [96, 76, 124] (by decide))⟩,⟨⟨(up h 59 [60, 63, 51] (by decide)),(inc h 41 6 (by decide))⟩,(up h 124 [116, 108, 60] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404807) (leaf 0x2023fc7e8f9)) (.fork (leaf 0x2003f87a0ec1b82f03e) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x3004004107c0f01c030) (leaf 0xec5d1254)) (leaf 0x1ae32463887))) (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0x11d88a)) (leaf 0x16e2a453887)) (.fork (.fork (leaf 0xea1a432863) (leaf 0x11a62d26e)) (leaf 0x1da394718a5)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b807) (leaf 0x1ae34c2b853)) (leaf 0x16e27c4b817)) (.fork (.fork (leaf 0xb215424819) (leaf 0x1015fb260)) (leaf 0x1f23646a8c9))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x124898)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0x3c0400710dc1a028030) (leaf 0x134e6227c)) (leaf 0x1fe3e47b8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e04407807) (leaf 0x11e22c0780b)) (leaf 0x1622844888f)) (.fork (.fork (leaf 0xe21842884d) (leaf 0x12d8aa)) (leaf 0x1a233464851))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0xcbd90240)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x128e4a492)) (leaf 0x1fa3c4768cd)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x11a804)) (leaf 0x1c23045089f)) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x10ce12422)) (leaf 0x1ba3546689d))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xe05b924c)) (leaf 0x1fe3045f8b7)) (.fork (.fork (leaf 0x1f21e43a869) (leaf 0x15069928c)) (leaf 0x1fe3ec6d8bb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 12, 36] (by decide)),(up h 128 [127, 126, 124] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 31] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 64, 96] (by decide)),(inc h 17 2 (by decide))⟩,(up h 99 [100, 107, 67] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 83 [84, 91, 67] (by decide))⟩,⟨⟨(up h 50 [49, 52, 58] (by decide)),(inc h 30 3 (by decide))⟩,(up h 114 [113, 118, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 43] (by decide)),(cycle h [41, 43, 105, 107] (by decide))⟩,(up h 75 [79, 91, 11] (by decide))⟩,⟨⟨(up h 44 [42, 36, 12] (by decide)),(inc h 23 2 (by decide))⟩,(up h 108 [106, 100, 124] (by decide))⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(pinD h 11 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(low h 56 [55, 52, 64, 40, 24, 120] (by decide)),(inc h 37 7 (by decide))⟩,(up h 123 [124, 127, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 3, 71] (by decide)),(cycle h [5, 7, 69, 71] (by decide))⟩,(up h 72 [71, 80, 88] (by decide))⟩,⟨⟨(up h 40 [38, 48, 56] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(inc h 7 7 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(prev h 34 4 (by decide))⟩,(up h 118 [120, 126, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 80 [79, 96, 112] (by decide))⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(prev h 26 4 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(inc h 13 6 (by decide))⟩,(up h 95 [96, 91, 127] (by decide))⟩,⟨⟨(up h 60 [58, 52, 124] (by decide)),(inc h 45 6 (by decide))⟩,(up h 125 [127, 109, 93] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0x1fa3d46e87d)) (.fork (leaf 0xfa1d43685d) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xfe1041f82f) (leaf 0x128820)) (leaf 0x1822fc50841))) (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0xb7567236)) (leaf 0x1c629c51883)) (.fork (.fork (leaf 0xc217c2e851) (leaf 0x111e1c268)) (leaf 0x1c237c6e8d9)))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0x14226410819)) (leaf 0x13a2644a893)) (.fork (.fork (leaf 0xb215429815) (leaf 0xfa5ed25c)) (leaf 0x1b235469895))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0xd0d9a244)) (leaf 0x16a2cc52835)) (.fork (.fork (leaf 0x1da1f43682d) (leaf 0x12ce524a2)) (leaf 0x1fe3c4778eb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c0680b) (leaf 0x60040)) (.fork (leaf 0x3105209411822042882) (leaf 0x15687c))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0xf0dda256)) (leaf 0x1d63346588b))) (.fork (.fork (.fork (leaf 0x1520a413809) (leaf 0xc2d7e23c)) (leaf 0x1622a444829)) (.fork (.fork (leaf 0xf21a433829) (leaf 0x11f63746c)) (leaf 0x1f23a4738c9)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1422744c895)) (leaf 0x1b62ec4e89b)) (.fork (.fork (leaf 0xf617c2d853) (leaf 0x106605262)) (leaf 0x1ba36c6989b))) (.fork (.fork (.fork (leaf 0xee0dc19827) (leaf 0x12589a)) (leaf 0x1f22e45a8a9)) (.fork (.fork (leaf 0xfa1d432835) (leaf 0x13ee764ea)) (leaf 0x1f23dc74879))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(up h 126 [122, 110, 62] (by decide))⟩,⟨(up h 62 [58, 54, 46] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 63] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 96 [95, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(inc h 2 1 (by decide))⟩,(up h 81 [83, 65, 113] (by decide))⟩,⟨⟨(up h 48 [47, 46, 40] (by decide)),(inc h 27 7 (by decide))⟩,(up h 112 [111, 110, 108] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(cycle h [12, 16, 76, 80] (by decide))⟩,(up h 74 [73, 76, 78] (by decide))⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(inc h 21 2 (by decide))⟩,(up h 106 [105, 108, 74] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(inc h 9 3 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩,⟨⟨(up h 54 [62, 22, 118] (by decide)),(prev h 35 5 (by decide))⟩,(up h 119 [120, 117, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 13] (by decide)),(filled h 31 (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 82, 98] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(inc h 18 4 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 84] (by decide)),(inc h 5 3 (by decide))⟩,(up h 84 [88, 68, 20] (by decide))⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(prev h 31 6 (by decide))⟩,(up h 116 [115, 124, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(cycle h [74, 76, 78, 80] (by decide))⟩,(up h 77 [78, 93, 109] (by decide))⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(inc h 24 5 (by decide))⟩,(up h 109 [110, 105, 77] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 59] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨⟨(up h 58 [62, 50, 26] (by decide)),(prev h 40 6 (by decide))⟩,(up h 124 [123, 116, 60] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0x4007f8fa1ec3785f07e)) (.fork (leaf 0x3f84007f0f41b82f03e) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x300400410780e018020) (leaf 0xea5cd252)) (leaf 0x19a31442845))) (.fork (.fork (.fork (leaf 0xc210410819) (leaf 0xbcd722e2)) (leaf 0x1161a5)) (.fork (.fork (leaf 0x1c619431823) (leaf 0x11862926c)) (leaf 0x1ce38c51863)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x19a32c2684b)) (leaf 0x1aa2d44a885)) (.fork (.fork (leaf 0xf21642b819) (leaf 0xff5f725e)) (leaf 0x1b235c64899))) (.fork (.fork (.fork (leaf 0x105133) (leaf 0xd5da4246)) (leaf 0x1ee2dc53897)) (.fork (.fork (leaf 0xe21bc34851) (leaf 0x133e6027c)) (leaf 0x1f23d46a8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x11221404805)) (leaf 0x3183305609011a2284200c)) (.fork (.fork (leaf 0xe214427849) (leaf 0xf55e33c4)) (leaf 0x1de37c6788f))) (.fork (.fork (.fork (leaf 0x1560ac1180b) (leaf 0xc9d8c240)) (leaf 0x1822c454891)) (.fork (.fork (leaf 0xd618c2582b) (leaf 0x13b846)) (leaf 0x1de3ac718ab)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0xb1d5c2b6)) (leaf 0x2f05009d1342504601c)) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x1338b6)) (leaf 0x1fa3846e8cd))) (.fork (.fork (.fork (leaf 0x760cc1581b) (leaf 0xdedb636a)) (leaf 0x1822fc5d8b7)) (.fork (.fork (leaf 0x1f21e43b875) (leaf 0x14ce9228a)) (leaf 0x1fa3ec758bb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩,⟨(low h 63 [64, 61, 55, 47, 31, 127] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(low h 32 [30, 28, 24, 16, 64, 96] (by decide)),(inc h 16 5 (by decide))⟩,(up h 98 [102, 66, 34] (by decide))⟩⟩,⟨⟨⟨(up h 16 [12, 32, 48] (by decide)),(prev h 3 5 (by decide))⟩,(bitC h 17 1 4 (by decide))⟩,⟨⟨(up h 49 [50, 17, 113] (by decide)),(inc h 29 6 (by decide))⟩,(up h 113 [115, 81, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(cycle h [37, 38, 101, 102] (by decide))⟩,(up h 74 [66, 90, 106] (by decide))⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 22 5 (by decide))⟩,(up h 108 [107, 100, 76] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 2 (by decide)),(inc h 10 6 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩,⟨⟨(up h 56 [55, 52, 40] (by decide)),(inc h 37 5 (by decide))⟩,(up h 122 [124, 106, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(cycle h [2, 4, 66, 68] (by decide))⟩,(low h 70 [69, 72, 66, 86, 102, 6] (by decide))⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(prev h 19 6 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 5, 85] (by decide)),(inc h 7 3 (by decide))⟩,(up h 88 [84, 96, 72] (by decide))⟩,⟨⟨(up h 53 [49, 37, 21] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 117 [119, 113, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(prev h 0 4 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 110 [112, 102, 126] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 13] (by decide)),(prev h 13 3 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨⟨(up h 60 [59, 58, 124] (by decide)),(inc h 44 6 (by decide))⟩,(up h 125 [126, 117, 93] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0x1fe3ec7b8ef)) (.fork (leaf 0xfe1ec3783f) (leaf 0x14d86a))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xe75c738c)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x11c808)) (leaf 0x16a2b4548a5)) (.fork (.fork (leaf 0x380400610b816028020) (leaf 0x114e2226a)) (leaf 0x1c236468861)))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a805) (leaf 0x16a2cc1a833)) (leaf 0x1aa2744c895)) (.fork (.fork (leaf 0xee17c2b853) (leaf 0xfc5f13e0)) (leaf 0x1ee37c6b8d3))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x123816)) (leaf 0x17e2dc59897)) (.fork (.fork (leaf 0x1de1c437867) (leaf 0x13065927a)) (leaf 0x1e23b4688b1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x2702e03c04005006)) (.fork (leaf 0x15222442809) (leaf 0x2b5))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0xf35df258)) (leaf 0x1da3344684d))) (.fork (.fork (.fork (leaf 0x1560b415823) (leaf 0xc6585308)) (leaf 0x1d62ec5582b)) (.fork (.fork (leaf 0xe21a424829) (leaf 0x12363f272)) (leaf 0x1f23a4648a9)))) (.fork (.fork (.fork (.fork (leaf 0x1601c0200320580a008) (leaf 0x2023e4708d9)) (leaf 0x13a26c4a88d)) (.fork (.fork (leaf 0xfa1842e855) (leaf 0x10960b414)) (leaf 0x1fa3846e8db))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xdcdb224a)) (leaf 0x1f62fc5d89b)) (.fork (.fork (leaf 0xf21dc2b837) (leaf 0x145e84286)) (leaf 0x4007c8f61e83605c078))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(up h 127 [125, 123, 119] (by decide))⟩,⟨(up h 63 [61, 55, 31] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(prev h 15 6 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(pinD h 3 0 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨⟨(low h 48 [46, 44, 40, 64, 16, 112] (by decide)),(inc h 28 6 (by decide))⟩,(up h 112 [108, 104, 48] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 42] (by decide)),(cycle h [25, 26, 89, 90] (by decide))⟩,(up h 74 [76, 78, 106] (by decide))⟩,⟨⟨(up h 43 [41, 47, 59] (by decide)),(prev h 21 6 (by decide))⟩,(up h 107 [105, 111, 123] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 91 [89, 95, 75] (by decide))⟩,⟨⟨(up h 55 [56, 51, 119] (by decide)),(inc h 36 5 (by decide))⟩,(up h 120 [118, 104, 88] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 68 [66, 84, 4] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(inc h 19 2 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 85] (by decide)),(prev h 6 3 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩,⟨⟨(up h 52 [56, 36, 20] (by decide)),(inc h 32 7 (by decide))⟩,(up h 116 [124, 100, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 44] (by decide)),(cycle h [108, 112, 124, 128] (by decide))⟩,(up h 78 [77, 74, 70] (by decide))⟩,⟨⟨(up h 46 [48, 42, 62] (by decide)),(prev h 25 4 (by decide))⟩,(up h 110 [109, 112, 126] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(inc h 12 6 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩,⟨⟨(up h 59 [60, 43, 27] (by decide)),(inc h 42 6 (by decide))⟩,(low h 124 [123, 122, 128, 108, 92, 60] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206404805) (leaf 0x2023f47c8e1)) (.fork (leaf 0x12621441803) (leaf 0x153876))) (.fork (.fork (leaf 0x18a13424845) (leaf 0xeddd4254)) (leaf 0x3a06c0d019231044048))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0xbfd7823a)) (leaf 0x1622a4538a5)) (.fork (.fork (leaf 0xde1a433863) (leaf 0x11c63126e)) (leaf 0x1d239c718a7)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0c817) (leaf 0x1ce38c33863)) (leaf 0x1b22644a819)) (.fork (.fork (leaf 0xf21842c819) (leaf 0x1035ff260)) (leaf 0x1c236464899))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0xd85a9350)) (leaf 0x1822e45b8a9)) (.fork (.fork (leaf 0x3c0400710dc1b034050) (leaf 0x13766727e)) (leaf 0x1f23dc5b877))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c07807) (leaf 0x15e23c1780f)) (leaf 0x1a62cc4a893)) (.fork (.fork (leaf 0xe218428811) (leaf 0xf7de825a)) (leaf 0x1c234464851))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0xcd593242)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0xfa1c43682d) (leaf 0x129e4c496)) (leaf 0x1fa3b4728ad)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0xb45612c0)) (leaf 0x1822844e821)) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0x10de14426)) (leaf 0x1fa3744e85d))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x12781e)) (leaf 0x1fe2fc5d83f)) (.fork (.fork (leaf 0xfe1f43d85b) (leaf 0x153ea028e)) (leaf 0x110a1f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 68] (by decide)),(up h 128 [126, 124, 112] (by decide))⟩,⟨(up h 65 [66, 73, 1] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 98] (by decide)),(inc h 17 5 (by decide))⟩,(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(inc h 4 4 (by decide))⟩,(up h 84 [83, 82, 88] (by decide))⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(inc h 30 7 (by decide))⟩,(up h 115 [116, 113, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 43, 75] (by decide)),(cycle h [49, 51, 113, 115] (by decide))⟩,(up h 76 [74, 108, 12] (by decide))⟩,⟨⟨(up h 44 [48, 60, 12] (by decide)),(inc h 23 6 (by decide))⟩,(up h 108 [112, 100, 76] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(prev h 11 4 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 64, 40, 120] (by decide)),(inc h 38 5 (by decide))⟩,(up h 123 [124, 91, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [3, 39, 71] (by decide)),(cycle h [7, 23, 71, 87] (by decide))⟩,(up h 73 [74, 89, 105] (by decide))⟩,⟨⟨(up h 40 [48, 56, 8] (by decide)),(inc h 20 4 (by decide))⟩,(up h 104 [100, 112, 40] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(inc h 8 3 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 54 [56, 62, 22] (by decide)),(prev h 34 6 (by decide))⟩,(up h 118 [114, 126, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(prev h 1 2 (by decide))⟩,(up h 80 [78, 96, 16] (by decide))⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(prev h 26 6 (by decide))⟩,(up h 110 [126, 78, 46] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 95 [93, 127, 31] (by decide))⟩,⟨⟨(up h 61 [62, 63, 45] (by decide)),(inc h 46 6 (by decide))⟩,(conC h 7 (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0x1fa3ec6e87d)) (.fork (leaf 0x1f61fc3d83b) (leaf 0x15b6af55c))) (.fork (.fork (leaf 0xfe1041f837) (leaf 0xe3dc024e)) (leaf 0x1822fc588a1))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x11b806)) (leaf 0x1c62ac538a3)) (.fork (.fork (leaf 0x1be1fc2f857) (leaf 0x110e1a268)) (leaf 0x1141df)))) (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x13225c0c817)) (leaf 0x1a62cc49883)) (.fork (.fork (leaf 0x1a615c29813) (leaf 0xf95eb3d4)) (leaf 0x1ba3646a8d3))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x122894)) (leaf 0x16e2cc49833)) (.fork (.fork (leaf 0xda1942682d) (leaf 0x12c6514a0)) (leaf 0x3d83c0768ea1c83305606c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002403004) (leaf 0x5b036)) (.fork (leaf 0x3104a08c11021441004) (leaf 0x1558fa))) (.fork (.fork (leaf 0x18a13422805) (leaf 0xf05d9256)) (leaf 0x19e3346584b))) (.fork (.fork (.fork (leaf 0x14e0dc13807) (leaf 0xc1d7c23c)) (leaf 0x1d22e4588a9)) (.fork (.fork (leaf 0xe21a433849) (leaf 0x11ee3646a)) (leaf 0x1ce38c638a7)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x19a31446885)) (leaf 0x13a26c4981b)) (.fork (.fork (leaf 0xba16c2981b) (leaf 0x105603404)) (leaf 0x1be3746d8d3))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0xd9dac356)) (leaf 0x1f23045c8b5)) (.fork (.fork (leaf 0x1ea1e43a835) (leaf 0x13b66f280)) (leaf 0x1f23dc7a879))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(up h 126 [125, 110, 62] (by decide))⟩,⟨(up h 61 [63, 29, 125] (by decide)),(prev h 48 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 63] (by decide)),(inc h 14 6 (by decide))⟩,(up h 96 [95, 88, 80] (by decide))⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 81 [83, 85, 113] (by decide))⟩,⟨⟨(up h 47 [43, 63, 111] (by decide)),(inc h 27 5 (by decide))⟩,(bitC h 46 1 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(cycle h [11, 12, 75, 76] (by decide))⟩,(up h 73 [65, 89, 105] (by decide))⟩,⟨⟨(up h 41 [43, 9, 105] (by decide)),(prev h 20 7 (by decide))⟩,(up h 106 [105, 108, 110] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 89 [91, 73, 25] (by decide))⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(prev h 35 4 (by decide))⟩,(low h 118 [117, 120, 114, 102, 86, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 4 [3, 2, 8, 20, 36, 68] (by decide)),(filled h 26 (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 98, 2] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 2, 98] (by decide)),(inc h 18 3 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 3, 83] (by decide)),(inc h 5 1 (by decide))⟩,(up h 84 [88, 92, 116] (by decide))⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(prev h 31 5 (by decide))⟩,(up h 115 [113, 99, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(cycle h [66, 70, 98, 102] (by decide))⟩,(up h 77 [78, 73, 13] (by decide))⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(prev h 24 3 (by decide))⟩,(up h 109 [110, 111, 105] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(prev h 11 7 (by decide))⟩,(up h 92 [90, 96, 124] (by decide))⟩,⟨⟨(up h 58 [60, 26, 122] (by decide)),(inc h 39 6 (by decide))⟩,(up h 124 [123, 122, 60] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e05c07807) (leaf 0x4007f8f61dc3785f07e)) (.fork (leaf 0x1fe1fc3785f) (leaf 0x14f86e))) (.fork (.fork (leaf 0x1821041f831) (leaf 0xe95cb252)) (leaf 0x1aa33462885))) (.fork (.fork (.fork (leaf 0xc21041081d) (leaf 0xbc571238)) (leaf 0x1ca2d452885)) (.fork (.fork (leaf 0x2003085e0b816028020) (leaf 0x11762726c)) (leaf 0x1ce39471863)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0xc216428849)) (leaf 0x13a25442815)) (.fork (.fork (leaf 0xc21642b819) (leaf 0xfe5f525e)) (leaf 0x1f23846c8d7))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0xd55a3246)) (leaf 0x1ee2fc5b897)) (.fork (.fork (leaf 0xe21bc36869) (leaf 0x13e84c)) (leaf 0x1fa3e47a875))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b406805) (leaf 0x10a20c02803)) (.fork (leaf 0x13a2344280d) (leaf 0x63e))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xf4de23c2)) (leaf 0x3b06e0d019a3286204c))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x120890)) (leaf 0x1822c4568a9)) (.fork (.fork (leaf 0xde1ac3182b) (leaf 0x126645274)) (leaf 0x1da3ac718ab)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0xb0d5a2b2)) (leaf 0x3705e0a013a2684601c)) (.fork (.fork (leaf 0x1ba1f43085d) (leaf 0x10ae0e41a)) (leaf 0x1fa3846e8d5))) (.fork (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0xde5b524c)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (.fork (leaf 0x10c177) (leaf 0x14585a)) (leaf 0x1fe3f47d8bb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 19] (by decide)),(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 63 [55, 47, 127] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 96] (by decide)),(inc h 16 3 (by decide))⟩,(up h 98 [102, 106, 66] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 32, 48] (by decide)),(inc h 3 4 (by decide))⟩,(up h 82 [90, 66, 114] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 64, 16] (by decide)),(inc h 29 4 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(cycle h [36, 40, 44, 48] (by decide))⟩,(up h 74 [78, 66, 10] (by decide))⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 22 3 (by decide))⟩,(up h 108 [107, 112, 124] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(inc h 10 5 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩,⟨⟨(up h 56 [55, 54, 52] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 122 [124, 126, 58] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 70] (by decide)),(cycle h [1, 2, 65, 66] (by decide))⟩,⟨(up h 70 [66, 78, 6] (by decide)),(finish h)⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(prev h 19 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨⟨(up h 53 [55, 49, 21] (by decide)),(inc h 33 6 (by decide))⟩,(up h 117 [118, 113, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(prev h 0 2 (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 46 [48, 62, 110] (by decide)),(prev h 25 7 (by decide))⟩,(up h 110 [112, 106, 126] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 13] (by decide)),(inc h 13 2 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨⟨(bitC h 58 0 5 (by decide)),(pinD h 44 0 (by decide))⟩,(up h 125 [126, 127, 93] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10a11404805) (leaf 0x4007e8fa1e83b06e07c)) (.fork (leaf 0x1fe1fc3d877) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xe6dc6250)) (leaf 0x400608be1782e050040))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0xb9d6c2d6)) (leaf 0x15229451885)) (.fork (.fork (leaf 0x1c21842e821) (leaf 0x11462126a)) (leaf 0x1c237468861)))) (.fork (.fork (.fork (.fork (leaf 0x12a0740c815) (leaf 0x1762ac1d82b)) (leaf 0x13a2644a885)) (.fork (.fork (leaf 0xee1642b853) (leaf 0xfbdf03de)) (leaf 0x1ee3646b8d3))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0xd2d9e244)) (leaf 0x1ea2d44a835)) (.fork (.fork (leaf 0xe21bc3384f) (leaf 0x13d8ca)) (leaf 0x1e23bc688b1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0xf3)) (.fork (leaf 0x19226444885) (leaf 0x18ff182b0))) (.fork (.fork (leaf 0x3203405809211822008) (leaf 0xf25dd3b8)) (leaf 0x1da3346288d))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0xc4d82302)) (leaf 0x1762ac5182b)) (.fork (.fork (leaf 0xf21c434849) (leaf 0x12263d272)) (leaf 0x1f23c4748c9)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0200320580a008) (leaf 0x1f23a46c8c9)) (leaf 0x1422744d88d)) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x108e0a412)) (leaf 0x1f636c6989b))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0xdc5b124a)) (leaf 0x17e2ec5989b)) (.fork (.fork (leaf 0xfe1e43b837) (leaf 0x143856)) (leaf 0x4007c8f61d03605c078))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 34, 66] (by decide)),(low h 126 [125, 128, 122, 118, 110, 62] (by decide))⟩,⟨(up h 63 [61, 59, 127] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(inc h 15 5 (by decide))⟩,(low h 96 [95, 94, 92, 80, 128, 32] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(prev h 2 6 (by decide))⟩,(up h 82 [81, 84, 66] (by decide))⟩,⟨⟨(up h 48 [46, 16, 112] (by decide)),(inc h 28 5 (by decide))⟩,(up h 112 [110, 104, 48] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 74] (by decide)),(cycle h [21, 29, 85, 93] (by decide))⟩,(up h 74 [76, 78, 66] (by decide))⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(prev h 21 5 (by decide))⟩,(up h 107 [108, 105, 123] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(inc h 9 7 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩,⟨⟨(up h 55 [56, 51, 39] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 120 [119, 104, 88] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(forced h 56 1 (by decide))⟩,⟨(up h 68 [66, 76, 100] (by decide)),(inc h 63 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 44, 52, 4, 100] (by decide)),(prev h 18 7 (by decide))⟩,(up h 102 [98, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(prev h 5 7 (by decide))⟩,(up h 85 [81, 93, 21] (by decide))⟩,⟨⟨(up h 52 [56, 60, 36] (by decide)),(inc h 32 5 (by decide))⟩,(up h 116 [120, 124, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 44, 76] (by decide)),(cycle h [100, 108, 116, 124] (by decide))⟩,(up h 78 [77, 80, 70] (by decide))⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(prev h 25 3 (by decide))⟩,(up h 109 [105, 125, 77] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(inc h 12 5 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩,⟨⟨(up h 59 [60, 63, 27] (by decide)),(pinD h 42 0 (by decide))⟩,(low h 124 [123, 128, 116, 108, 92, 60] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404805) (leaf 0x2023fc7c8e1)) (.fork (leaf 0x14622c42883) (leaf 0x1528f4))) (.fork (.fork (leaf 0xca13424845) (leaf 0xecdd23a2)) (leaf 0x19231c43847))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0xbed7623a)) (leaf 0x16e2a453827)) (.fork (.fork (leaf 0xea1b432863) (leaf 0x11b62f26e)) (leaf 0x1de3a4738e3)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1f23643c859)) (leaf 0x1ae2dc4b817)) (.fork (.fork (leaf 0xf21842c849) (leaf 0x1025fd260)) (leaf 0x1f23646a899))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xd7da8248)) (leaf 0x1722dc5a8a9)) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x13f84e)) (leaf 0x1f23dc738b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e07c07807) (leaf 0x12223c0880f)) (leaf 0x1a626c4a893)) (.fork (.fork (leaf 0xe214424811) (leaf 0xf75e725a)) (leaf 0x1c234466851))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x121892)) (leaf 0x16e2d459833)) (.fork (.fork (leaf 0xe21b43282d) (leaf 0x12964b494)) (leaf 0x1fa3c47686d)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0xb3d60234)) (leaf 0x1822844e891)) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x10d613424)) (leaf 0x1fa3746689d))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xe0dba24c)) (leaf 0x1fe2fc5d8b7)) (.fork (.fork (leaf 0x2003c8760e81a02c038) (leaf 0x14785e)) (leaf 0x3f43f87d8f21d43685d07a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 20] (by decide)),(up h 128 [127, 124, 112] (by decide))⟩,⟨(up h 65 [66, 69, 81] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(prev h 17 3 (by decide))⟩,(up h 99 [100, 67, 35] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(inc h 4 2 (by decide))⟩,(up h 83 [84, 91, 19] (by decide))⟩,⟨⟨(up h 50 [49, 54, 58] (by decide)),(inc h 30 5 (by decide))⟩,(up h 115 [116, 113, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(cycle h [44, 60, 108, 124] (by decide))⟩,(up h 75 [91, 107, 11] (by decide))⟩,⟨⟨(up h 44 [48, 36, 60] (by decide)),(inc h 23 4 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(inc h 11 3 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 123 [124, 115, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [3, 15, 71] (by decide)),(cycle h [7, 8, 71, 72] (by decide))⟩,(up h 73 [74, 77, 105] (by decide))⟩,⟨⟨(up h 40 [36, 56, 8] (by decide)),(inc h 20 3 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨⟨(up h 54 [56, 50, 22] (by decide)),(prev h 34 5 (by decide))⟩,(up h 118 [120, 126, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(inc h 1 1 (by decide))⟩,(up h 80 [78, 72, 96] (by decide))⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(prev h 26 5 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 13 7 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 52, 44, 28] (by decide)),(pinD h 46 0 (by decide))⟩,(low h 125 [127, 121, 117, 109, 93, 61] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10601c02803) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1fa1f43a85d) (leaf 0x14b866))) (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0xe55c3250)) (leaf 0x1822e458841))) (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0xb8569236)) (leaf 0x1c62ac51883)) (.fork (.fork (leaf 0xc217c2c851) (leaf 0x1358ba)) (leaf 0x1c237c68861)))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0xc21741081d)) (leaf 0x16a2644a893)) (.fork (.fork (leaf 0xea1742a853) (leaf 0xfadee3da)) (leaf 0x1ba35469895))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0xd1d9c244)) (leaf 0x16a2cc4a835)) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x12d6534a4)) (leaf 0x1fe3bc7586f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0xc3)) (.fork (leaf 0x18e23c44887) (leaf 0x15787e))) (.fork (.fork (leaf 0x18e15c24847) (leaf 0xf15db256)) (leaf 0x19a32c4584b))) (.fork (.fork (.fork (leaf 0x1a01c03005209812008) (leaf 0xc3d8023c)) (leaf 0x3a05c0a914c29044028)) (.fork (.fork (leaf 0xe21a432849) (leaf 0x11fe3846e)) (leaf 0x1d239c648a9)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640a008) (leaf 0x1822e4588a9)) (leaf 0x1b62744d81b)) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x107607262)) (leaf 0x1f637c6d8d3))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0xdb5af24a)) (leaf 0x1822e454899)) (.fork (.fork (leaf 0x1ea1f43a835) (leaf 0x142854)) (leaf 0x1f23d474879))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 65] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 62 [58, 46, 126] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 63, 95] (by decide)),(inc h 15 2 (by decide))⟩,(up h 96 [92, 88, 32] (by decide))⟩⟩,⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(inc h 2 3 (by decide))⟩,(up h 81 [85, 65, 113] (by decide))⟩,⟨⟨(up h 48 [47, 44, 40] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 112 [111, 104, 48] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(cycle h [14, 16, 46, 48] (by decide))⟩,(up h 74 [73, 76, 90] (by decide))⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(prev h 21 3 (by decide))⟩,(up h 106 [105, 110, 74] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(inc h 9 5 (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(prev h 35 6 (by decide))⟩,(up h 119 [117, 127, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(forced h 32 1 (by decide))⟩,⟨(up h 67 [68, 71, 99] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 99] (by decide)),(inc h 18 5 (by decide))⟩,(up h 101 [102, 69, 37] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 52] (by decide)),(inc h 5 5 (by decide))⟩,(low h 84 [83, 82, 92, 68, 116, 20] (by decide))⟩,⟨⟨(up h 52 [50, 56, 36] (by decide)),(prev h 31 7 (by decide))⟩,(up h 116 [115, 100, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [10, 16, 4, 28, 44, 76] (by decide)),(cycle h [84, 88, 92, 96] (by decide))⟩,(up h 77 [78, 109, 13] (by decide))⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(inc h 24 7 (by decide))⟩,(up h 109 [111, 105, 125] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(inc h 12 3 (by decide))⟩,(up h 92 [96, 84, 76] (by decide))⟩,⟨⟨(up h 58 [62, 26, 122] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 124 [122, 116, 60] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3202403805) (leaf 0x4007f8fa1ec3b86f07e)) (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x3004004107c0f018020) (leaf 0xeb5cf252)) (leaf 0x19e32463847))) (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0xbdd742e6)) (leaf 0x15229c51827)) (.fork (.fork (leaf 0x1c61ac31823) (leaf 0x13783e)) (leaf 0x1ea3b4728e3)))) (.fork (.fork (.fork (.fork (leaf 0x12e07c0c817) (leaf 0xe21b42884d)) (leaf 0x1ae2dc4c897)) (.fork (.fork (leaf 0xf21842c855) (leaf 0x1005f925e)) (leaf 0x1c23646a8c9))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0xd65a5246)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0xe21b434851) (leaf 0x13466127c)) (leaf 0x1fe3e47b8e7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10d) (leaf 0xb21240c809)) (leaf 0x1622444788d)) (.fork (.fork (leaf 0xc214426849) (leaf 0xf5de43c6)) (leaf 0x1c2344668c9))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0xcad8e240)) (leaf 0x1822c454831)) (.fork (.fork (leaf 0xe21b43582d) (leaf 0x128649276)) (leaf 0x1fa3b4758cd)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0xb2d5e2ba)) (leaf 0x1be2fc4f88f)) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x10c611420)) (leaf 0x1fa3846e89d))) (.fork (.fork (.fork (leaf 0x1760ec1982b) (leaf 0xdfdb824c)) (leaf 0x1fe3045f8bb)) (.fork (.fork (leaf 0x1f21e43b869) (leaf 0x14685c)) (leaf 0x1fa3ec5d87b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 12] (by decide)),(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 24, 16, 64, 96] (by decide)),(inc h 16 7 (by decide))⟩,(up h 99 [100, 103, 35] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(prev h 3 7 (by decide))⟩,(up h 83 [84, 81, 19] (by decide))⟩,⟨⟨(up h 49 [53, 17, 113] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 114 [113, 118, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 75] (by decide)),(cycle h [38, 40, 54, 56] (by decide))⟩,(up h 75 [76, 91, 107] (by decide))⟩,⟨⟨(up h 44 [42, 48, 60] (by decide)),(inc h 22 7 (by decide))⟩,(up h 108 [106, 112, 100] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(inc h 10 7 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 56 [54, 52, 40] (by decide)),(inc h 37 6 (by decide))⟩,(up h 123 [124, 127, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 5 (by decide)),(cycle h [4, 12, 36, 44] (by decide))⟩,(up h 72 [71, 70, 88] (by decide))⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(prev h 19 7 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(inc h 7 5 (by decide))⟩,(up h 88 [84, 96, 24] (by decide))⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(inc h 34 3 (by decide))⟩,(up h 118 [117, 126, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(prev h 0 6 (by decide))⟩,(up h 79 [71, 95, 111] (by decide))⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(prev h 26 3 (by decide))⟩,(up h 110 [112, 126, 78] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 93] (by decide)),(inc h 13 5 (by decide))⟩,(up h 95 [96, 93, 127] (by decide))⟩,⟨⟨(up h 60 [59, 52, 124] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 125 [126, 93, 61] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c04807) (leaf 0x1fe3ec7b8bf)) (.fork (leaf 0xfe1dc3785f) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x27c2f83f03f0740d81701e) (leaf 0xe7dc838e)) (leaf 0x19a32462845))) (.fork (.fork (.fork (leaf 0x420740c811) (leaf 0xbad6e238)) (leaf 0x16a2a452885)) (.fork (.fork (leaf 0x380400610bc17028020) (leaf 0x11562326a)) (leaf 0x1c236450861)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0xfe1dc1f837)) (leaf 0x1aa2644a885)) (.fork (.fork (leaf 0xee15c29817) (leaf 0xfcdf23e2)) (leaf 0x1ee35c698c7))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0xd3da0246)) (leaf 0x1ee2dc598a7)) (.fork (.fork (leaf 0xfe1c43782f) (leaf 0x130e5a27a)) (leaf 0x1e23a4688b1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x3905a0ac15021012)) (.fork (leaf 0x1922a444809) (leaf 0x2b9))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xf3de03be)) (leaf 0x3b06e0cd1943104604c))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0xc758730c)) (leaf 0x15a2944682d)) (.fork (.fork (leaf 0xde1b435863) (leaf 0x13a8c4)) (leaf 0x1f23a454869)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x2023fc7c8f7)) (leaf 0x1ba2844e88d)) (.fork (.fork (leaf 0xfa1842e84d) (leaf 0x109e0c416)) (leaf 0x1fa3746d8cd))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xdd5b324a)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (.fork (leaf 0x1ee1fc3b837) (leaf 0x144858)) (leaf 0x4007c8f61e83a06c078))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 11] (by decide)),(up h 127 [125, 123, 95] (by decide))⟩,⟨(up h 63 [59, 55, 47] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(low h 31 [29, 27, 23, 15, 63, 95] (by decide)),(prev h 15 7 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 8] (by decide)),(inc h 3 1 (by decide))⟩,(up h 82 [84, 90, 66] (by decide))⟩,⟨⟨(low h 48 [47, 46, 40, 64, 16, 112] (by decide)),(inc h 28 7 (by decide))⟩,(up h 112 [108, 80, 48] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(cycle h [27, 31, 59, 63] (by decide))⟩,(up h 74 [76, 66, 106] (by decide))⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(prev h 21 7 (by decide))⟩,(up h 107 [105, 99, 123] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(inc h 10 2 (by decide))⟩,(up h 91 [89, 83, 123] (by decide))⟩,⟨⟨(up h 55 [56, 63, 23] (by decide)),(inc h 36 6 (by decide))⟩,(up h 120 [116, 104, 88] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(prev h 19 3 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(prev h 6 5 (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩,⟨⟨(up h 53 [54, 55, 49] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 116 [124, 84, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(cycle h [123, 124, 127, 128] (by decide))⟩,(up h 78 [80, 70, 110] (by decide))⟩,⟨⟨(up h 46 [48, 38, 62] (by decide)),(prev h 25 5 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(inc h 12 7 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 59 [63, 27, 123] (by decide)),(pinD h 43 0 (by decide))⟩,(low h 124 [123, 122, 128, 116, 108, 60] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206408809) (leaf 0x2023f4788c1)) (.fork (leaf 0x3105209411822042804) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xca12422805) (leaf 0xeedd63aa)) (leaf 0x3a06c0c918c31044048))) (.fork (.fork (.fork (leaf 0x6e0a413807) (leaf 0xc0d7a2f2)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0xee1bc33863) (leaf 0x11de34270)) (leaf 0x1de39c718c7)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1f23a43c869)) (leaf 0x1b22844c819)) (.fork (.fork (leaf 0xf216424819) (leaf 0x131832)) (leaf 0x1f23846c859))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xd8daa352)) (leaf 0x1f23045c8b7)) (.fork (.fork (leaf 0xfa1e43a865) (leaf 0x13866927e)) (leaf 0x3ec3f87b8f21cc3585b076))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x3205c0a813)) (leaf 0x1a625c49883)) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xf85e925a)) (leaf 0x1aa34c49853))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0xce595242)) (leaf 0x16a2cc51893)) (.fork (.fork (leaf 0xe21b42682d) (leaf 0x12a64d498)) (leaf 0x1da394668ad)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0xb55632c4)) (leaf 0x1c230450899)) (.fork (.fork (leaf 0xfe1842f84f) (leaf 0x10e615428)) (leaf 0x1fe3846f8d7))) (.fork (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xe1dbc24e)) (leaf 0x37c3f85f8ba16c2b84f03e)) (.fork (.fork (leaf 0x1f61fc3e87b) (leaf 0x1546a1540)) (leaf 0x1fa3ec7a8dd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 36] (by decide)),(up h 128 [126, 120, 96] (by decide))⟩,⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 50, 2] (by decide)),(prev h 17 7 (by decide))⟩,(low h 100 [99, 98, 108, 116, 68, 36] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 3] (by decide)),(prev h 4 6 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(up h 51 [49, 55, 59] (by decide)),(inc h 31 3 (by decide))⟩,(up h 115 [113, 119, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(cycle h [52, 60, 116, 124] (by decide))⟩,(up h 76 [80, 108, 12] (by decide))⟩,⟨⟨(up h 44 [36, 60, 12] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 108 [112, 124, 44] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(prev h 11 5 (by decide))⟩,(up h 92 [91, 96, 124] (by decide))⟩,⟨⟨(up h 58 [60, 62, 50] (by decide)),(inc h 38 7 (by decide))⟩,(low h 123 [121, 127, 115, 107, 91, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(cycle h [9, 10, 11, 12] (by decide))⟩,(up h 73 [75, 65, 105] (by decide))⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 20 5 (by decide))⟩,(up h 105 [106, 73, 41] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(inc h 8 5 (by decide))⟩,(up h 89 [90, 81, 73] (by decide))⟩,⟨⟨(up h 54 [56, 38, 22] (by decide)),(prev h 34 7 (by decide))⟩,(up h 118 [114, 102, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(prev h 1 4 (by decide))⟩,(up h 80 [76, 96, 112] (by decide))⟩,⟨⟨(up h 47 [48, 39, 63] (by decide)),(prev h 26 7 (by decide))⟩,(up h 111 [112, 107, 127] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 15] (by decide)),(inc h 14 2 (by decide))⟩,(low h 95 [93, 91, 87, 79, 127, 31] (by decide))⟩,⟨⟨(up h 61 [62, 63, 125] (by decide)),(prev h 46 7 (by decide))⟩,(up h 126 [125, 122, 110] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0x1fa3ec7687d)) (.fork (leaf 0xfe1ec3583b) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0xe35bf24e)) (leaf 0x118a2f))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0xb6d662ca)) (leaf 0x1c629451883)) (.fork (.fork (leaf 0x1be1fc2f85b) (leaf 0x110619268)) (leaf 0x3bc3806f8da1ac3384f05e)))) (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0x13a2540e815)) (leaf 0x1a62cc4d893)) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xf8dea3d2)) (leaf 0x1b634c49853))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x122814)) (leaf 0x1762dc59833)) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x12c651278)) (leaf 0x1fa3b45686d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x4e01c)) (.fork (leaf 0x3105208c11021441004) (leaf 0x15587a))) (.fork (.fork (leaf 0xca13422805) (leaf 0xefdd8256)) (leaf 0x1d633c668cb))) (.fork (.fork (.fork (leaf 0x14e0dc13823) (leaf 0x11e88c)) (leaf 0x1622a452829)) (.fork (.fork (leaf 0xf21c434867) (leaf 0x11ee36270)) (leaf 0x1ee39c718a7)))) (.fork (.fork (.fork (.fork (leaf 0x1320840c817) (leaf 0x13a25446885)) (leaf 0x1762744d893)) (.fork (.fork (leaf 0xf61742d853) (leaf 0x105603262)) (leaf 0x1f23644c859))) (.fork (.fork (.fork (leaf 0xee0fc1b833) (leaf 0xd9dac248)) (leaf 0x1822e45a8a9)) (.fork (.fork (leaf 0xf21d42a835) (leaf 0x13ae6e280)) (leaf 0x1f23dc7a8d9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(up h 126 [125, 118, 62] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(inc h 14 5 (by decide))⟩,(conC h 11 (by decide))⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(prev h 1 7 (by decide))⟩,(up h 81 [82, 65, 113] (by decide))⟩,⟨⟨(up h 47 [45, 63, 111] (by decide)),(inc h 27 4 (by decide))⟩,(low h 111 [112, 109, 107, 103, 79, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,(up h 73 [77, 89, 105] (by decide))⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(prev h 20 6 (by decide))⟩,(up h 105 [109, 73, 41] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(inc h 35 4 (by decide))⟩,(up h 118 [126, 86, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(filled h 13 (by decide))⟩,⟨(low h 66 [65, 68, 70, 82, 98, 2] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 2] (by decide)),(inc h 18 2 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 83] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 84 [82, 88, 20] (by decide))⟩,⟨⟨(up h 52 [51, 56, 60] (by decide)),(inc h 31 5 (by decide))⟩,(up h 115 [113, 123, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 76] (by decide)),(cycle h [66, 70, 74, 78] (by decide))⟩,(up h 77 [78, 73, 93] (by decide))⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(inc h 24 3 (by decide))⟩,(up h 108 [124, 76, 44] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 59] (by decide)),(inc h 11 7 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨⟨(up h 58 [60, 42, 26] (by decide)),(inc h 39 5 (by decide))⟩,(up h 124 [123, 122, 108] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c03803) (leaf 0x1fe3dc6f8bf)) (.fork (leaf 0xfe1bc2f83f) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x10ca17) (leaf 0xe8dca252)) (leaf 0x19231442845))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0xbbd702de)) (leaf 0x16a2b452885)) (.fork (.fork (leaf 0x380400610bc1702c050) (leaf 0x116e2626c)) (leaf 0x400708de1b8360680a0)))) (.fork (.fork (.fork (.fork (leaf 0x3205c09807) (leaf 0x19231c24847)) (leaf 0x1aa2744a885)) (.fork (.fork (leaf 0xf21842c857) (leaf 0xfddf425e)) (leaf 0x1c23646b8c9))) (.fork (.fork (.fork (leaf 0x6a0cc11813) (leaf 0xd4da2342)) (leaf 0x17e2dc53897)) (.fork (.fork (leaf 0x1de1c43782f) (leaf 0x13165b4b4)) (leaf 0x1fa3e47a8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b406805) (leaf 0x790ea1cc390610a2)) (.fork (leaf 0x19a27446885) (leaf 0x2bf))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0xf4de2258)) (leaf 0x370680cd1943104604c))) (.fork (.fork (.fork (leaf 0x1560b41580b) (leaf 0x120810)) (leaf 0x1822c4578a9)) (.fork (.fork (leaf 0xf61bc35863) (leaf 0x125e44274)) (leaf 0x1da3ac718cb)))) (.fork (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0xb0559232)) (leaf 0x3705e09d1342504601c)) (.fork (.fork (leaf 0xfa1842e81d) (leaf 0x10ae0e264)) (leaf 0x1c23746a8cd))) (.fork (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x12689c)) (leaf 0x3e85f0bc1762c85503a)) (.fork (.fork (leaf 0x106a0b) (leaf 0x149e8c288)) (leaf 0x1fe3f47d8db))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 11] (by decide)),(up h 127 [123, 111, 95] (by decide))⟩,⟨(up h 63 [55, 47, 31] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(inc h 16 2 (by decide))⟩,(up h 98 [100, 66, 34] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(prev h 3 3 (by decide))⟩,(up h 82 [86, 90, 66] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 64, 112] (by decide)),(inc h 29 3 (by decide))⟩,(low h 112 [111, 110, 108, 104, 128, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 3] (by decide)),(cycle h [35, 36, 99, 100] (by decide))⟩,(up h 74 [78, 66, 106] (by decide))⟩,⟨⟨(up h 44 [43, 48, 60] (by decide)),(inc h 22 2 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 9] (by decide)),(prev h 10 4 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩,⟨⟨(up h 55 [56, 23, 119] (by decide)),(prev h 36 7 (by decide))⟩,(up h 122 [124, 126, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 38] (by decide)),(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 70 [66, 78, 102] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(inc h 19 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 85] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨⟨(up h 53 [55, 49, 61] (by decide)),(inc h 33 5 (by decide))⟩,(up h 117 [118, 113, 101] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(inc h 0 1 (by decide))⟩,(low h 78 [77, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 46 [48, 62, 14] (by decide)),(inc h 25 7 (by decide))⟩,(up h 110 [112, 106, 102] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 13] (by decide)),(pinD h 13 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨⟨(conC h 2 (by decide)),(inc h 43 7 (by decide))⟩,(up h 125 [126, 127, 109] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a03404805) (leaf 0x4007e8fa1e83b05e07c)) (.fork (leaf 0xfe1ec3b86f) (leaf 0x14c868))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xe65c5250)) (leaf 0x20230450841))) (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0xb956b2d4)) (leaf 0x16a2a4528a3)) (.fork (.fork (leaf 0xc21742c851) (leaf 0x113e2043e)) (leaf 0x1c2374688a1)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x15229c14827)) (leaf 0x16a25449885)) (.fork (.fork (leaf 0xbe1642b853) (leaf 0xfbdf025c)) (leaf 0x1b235c698c7))) (.fork (.fork (.fork (leaf 0x1621c420831) (leaf 0xd259d338)) (leaf 0x1ea2d452835)) (.fork (.fork (leaf 0xfe1c437867) (leaf 0x13d84a)) (leaf 0x1e23bc768d1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x73)) (.fork (leaf 0x15226444885) (leaf 0x158880))) (.fork (.fork (leaf 0x19214424809) (leaf 0xf1ddc3b6)) (leaf 0x1da3446684d))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0xc4581300)) (leaf 0x1762bc5582b)) (.fork (.fork (leaf 0xf21a432829) (leaf 0x121e3c272)) (leaf 0x1d2394648a9)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1a2334648c5)) (leaf 0x1422744d895)) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x108e0a264)) (leaf 0x1b634c6589b))) (.fork (.fork (.fork (leaf 0xee0fc1b817) (leaf 0xdbdb035e)) (leaf 0x1f22e454899)) (.fork (.fork (leaf 0xfe1e43b857) (leaf 0x142e7e284)) (leaf 0x4007c8f41d03605c078))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 34] (by decide)),(low h 126 [125, 128, 122, 118, 94, 62] (by decide))⟩,⟨(up h 63 [61, 59, 55] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(inc h 15 4 (by decide))⟩,(up h 96 [80, 128, 32] (by decide))⟩⟩,⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(prev h 2 5 (by decide))⟩,(up h 82 [81, 84, 90] (by decide))⟩,⟨⟨(up h 48 [46, 44, 40] (by decide)),(prev h 28 4 (by decide))⟩,(up h 112 [110, 104, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(cycle h [19, 20, 83, 84] (by decide))⟩,(up h 74 [73, 66, 90] (by decide))⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(inc h 21 5 (by decide))⟩,(up h 107 [108, 105, 99] (by decide))⟩⟩,⟨⟨⟨(up h 24 [32, 56, 88] (by decide)),(prev h 9 6 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩,⟨⟨(up h 55 [56, 51, 63] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 120 [119, 118, 104] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(forced h 56 0 (by decide))⟩,⟨(up h 68 [66, 76, 84] (by decide)),(pinD h 63 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 4, 100] (by decide)),(prev h 18 6 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(prev h 5 6 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(inc h 32 4 (by decide))⟩,(up h 116 [114, 100, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩,(up h 78 [77, 80, 74] (by decide))⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 25 3 (by decide))⟩,(up h 109 [105, 101, 77] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 59] (by decide)),(prev h 12 4 (by decide))⟩,(up h 92 [84, 76, 124] (by decide))⟩,⟨⟨(up h 59 [60, 63, 43] (by decide)),(inc h 41 7 (by decide))⟩,(low h 124 [122, 128, 116, 108, 92, 60] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3204404805) (leaf 0x2023fc7e8c1)) (.fork (leaf 0x14621c42883) (leaf 0x152874))) (.fork (.fork (leaf 0x2002083e0780e018020) (leaf 0xecdd2254)) (leaf 0x1ce32463847))) (.fork (.fork (.fork (leaf 0x2881902a04c09011802) (leaf 0xbe57523a)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0xd219431845) (leaf 0x11ae2e26e)) (leaf 0x3d0760e81ca31052064)))) (.fork (.fork (.fork (.fork (leaf 0x12e0640b807) (leaf 0x1b634c2d853)) (leaf 0x16e25c43817)) (.fork (.fork (leaf 0xf21642a819) (leaf 0x101dfc260)) (leaf 0x1b235464899))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0xd75a7248)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0x3c0400710dc1b028030) (leaf 0x134e624c2)) (leaf 0x1fe3e47b877))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e03c05807) (leaf 0xda1341680d)) (leaf 0x1a625c4a893)) (.fork (.fork (leaf 0xe218428849) (leaf 0xf6de625a)) (leaf 0x1e2384688cd))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x121812)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0xe21b43284d) (leaf 0x12964b276)) (leaf 0x1fa3c4768ad)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x11a884)) (leaf 0x1822844e899)) (.fork (.fork (leaf 0x1be1842f85b) (leaf 0x10d613266)) (leaf 0x1fa3746a89d))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xe05b9370)) (leaf 0x1822fc5b83f)) (.fork (.fork (leaf 0x1f21e43a859) (leaf 0x150e9a28c)) (leaf 0x1fe3ec5d87b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 8, 12] (by decide)),(up h 128 [127, 126, 96] (by decide))⟩,⟨(up h 65 [66, 67, 81] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 64] (by decide)),(inc h 17 3 (by decide))⟩,(up h 99 [100, 115, 35] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 1, 81] (by decide)),(inc h 4 1 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(inc h 30 4 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 75] (by decide)),(cycle h [41, 45, 105, 109] (by decide))⟩,(up h 75 [67, 91, 11] (by decide))⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 23 3 (by decide))⟩,(up h 108 [106, 100, 76] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(inc h 11 2 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(low h 56 [55, 54, 64, 40, 24, 120] (by decide)),(prev h 37 7 (by decide))⟩,(up h 123 [124, 127, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 3, 71] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,(up h 73 [74, 75, 105] (by decide))⟩,⟨⟨(up h 40 [36, 48, 56] (by decide)),(inc h 20 2 (by decide))⟩,(up h 104 [102, 112, 120] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 54 [56, 50, 38] (by decide)),(inc h 34 5 (by decide))⟩,(up h 118 [120, 126, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(pinD h 1 1 (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩,⟨⟨(up h 47 [48, 45, 111] (by decide)),(inc h 26 5 (by decide))⟩,(up h 110 [106, 126, 78] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(prev h 13 6 (by decide))⟩,(up h 95 [96, 91, 31] (by decide))⟩,⟨⟨(up h 60 [58, 44, 124] (by decide)),(inc h 45 7 (by decide))⟩,(up h 125 [127, 93, 61] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x4007e8f41d83705e07c)) (.fork (leaf 0x1fa1f43a86d) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xfe1041f81f) (leaf 0x1288a0)) (leaf 0x1822e4588a1))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0xb7d68236)) (leaf 0x1c62cc558a3)) (.fork (.fork (leaf 0xc217c2e821) (leaf 0x13583a)) (leaf 0x1c237c6c861)))) (.fork (.fork (.fork (.fork (leaf 0x3205409805) (leaf 0x13a26c0e81b)) (leaf 0x13225449885)) (.fork (.fork (leaf 0xba15429845) (leaf 0xfadee25c)) (leaf 0x1ba354698c5))) (.fork (.fork (.fork (leaf 0xe21041882d) (leaf 0xd159b244)) (leaf 0x1ea2d459895)) (.fork (.fork (leaf 0xfe1c43786b) (leaf 0x12d653278)) (leaf 0x1fe3c4778e7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c0680b) (leaf 0x43)) (.fork (leaf 0x12e23c44887) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x10c145) (leaf 0xf0dda3b2)) (leaf 0x1d63346584b))) (.fork (.fork (.fork (leaf 0x1521a414809) (leaf 0xc357f2fc)) (leaf 0x1d22c454829)) (.fork (.fork (leaf 0xf21c434865) (leaf 0x11fe38270)) (leaf 0x1f23a4738a9)))) (.fork (.fork (.fork (.fork (leaf 0x1321640c815) (leaf 0x1722d44c895)) (leaf 0x1762744d81b)) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x106e06262)) (leaf 0x1be36c698cb))) (.fork (.fork (.fork (leaf 0xee0dc19817) (leaf 0xdadae24a)) (leaf 0x1f22e45a899)) (.fork (.fork (leaf 0xfa1d42a835) (leaf 0x13f6774ec)) (leaf 0x1f23dc6c879))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(low h 126 [128, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 62 [58, 54, 126] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 15, 63] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 96 [92, 88, 80] (by decide))⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(inc h 2 2 (by decide))⟩,(up h 81 [85, 89, 113] (by decide))⟩,⟨⟨(up h 48 [47, 46, 16] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 112 [111, 108, 48] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 2] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,(up h 74 [73, 76, 66] (by decide))⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(inc h 21 3 (by decide))⟩,(up h 106 [105, 110, 98] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 56] (by decide)),(inc h 9 4 (by decide))⟩,(up h 90 [89, 74, 122] (by decide))⟩,⟨⟨(up h 55 [56, 53, 63] (by decide)),(inc h 35 6 (by decide))⟩,(up h 119 [120, 115, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 21] (by decide)),(forced h 32 0 (by decide))⟩,⟨(up h 67 [68, 71, 75] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(prev h 18 4 (by decide))⟩,(up h 101 [102, 117, 37] (by decide))⟩⟩,⟨⟨⟨(up h 20 [4, 52, 84] (by decide)),(prev h 5 4 (by decide))⟩,(up h 84 [88, 116, 20] (by decide))⟩,⟨⟨(up h 52 [50, 56, 60] (by decide)),(inc h 31 7 (by decide))⟩,(up h 116 [115, 124, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 44, 76] (by decide)),(cycle h [74, 76, 90, 92] (by decide))⟩,(up h 77 [78, 93, 13] (by decide))⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(inc h 24 6 (by decide))⟩,(up h 109 [111, 105, 101] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 59] (by decide)),(inc h 12 2 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨⟨(up h 58 [62, 42, 26] (by decide)),(prev h 40 7 (by decide))⟩,(up h 124 [123, 108, 60] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e09c07807) (leaf 0x4007f8fa1ec3b85f07e)) (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0x1508f0))) (.fork (.fork (leaf 0x3004004107c0e018020) (leaf 0xeadce252)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0x14210410819) (leaf 0xbd5732e4)) (leaf 0x16e2a4538a3)) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x118e2a26c)) (leaf 0x1da3a4728e3)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0xc21742884d)) (leaf 0x16e2644b893)) (.fork (.fork (leaf 0xc21642a849) (leaf 0xffdf825e)) (leaf 0x1f23646b899))) (.fork (.fork (.fork (leaf 0xea0d419815) (leaf 0xd5da4346)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0xe21bc28831) (leaf 0x133e604be)) (leaf 0x1fa3d4728b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302601c02003405004) (leaf 0x11e21c07807)) (leaf 0x11518d)) (.fork (.fork (leaf 0xe21842884f) (leaf 0xf5de4258)) (leaf 0x1a233c668c9))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0xca58d240)) (leaf 0x1e2304588a9)) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x13b8c6)) (leaf 0x1f63ac718cb)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0xb255d2b8)) (leaf 0x17e27c4d88f)) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x10c611266)) (leaf 0x1c23746689d))) (.fork (.fork (.fork (leaf 0xf60ec1982b) (leaf 0xdf5b724c)) (leaf 0x1822fc5d89f)) (.fork (.fork (leaf 0xf21dc34859) (leaf 0x14d69328a)) (leaf 0x1fa3ec6d8bb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 19, 35] (by decide)),(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩,⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(low h 32 [31, 28, 24, 16, 64, 96] (by decide)),(inc h 16 6 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 16 [12, 32, 80] (by decide)),(prev h 3 6 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(inc h 29 7 (by decide))⟩,(up h 114 [113, 116, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(cycle h [38, 40, 46, 48] (by decide))⟩,(up h 75 [76, 73, 91] (by decide))⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 22 6 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 58] (by decide)),(prev h 10 6 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 56 [55, 40, 24] (by decide)),(prev h 37 5 (by decide))⟩,(up h 122 [126, 114, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 38, 70] (by decide)),(cycle h [3, 7, 67, 71] (by decide))⟩,(bitC h 5 1 4 (by decide))⟩,⟨⟨(up h 40 [39, 48, 56] (by decide)),(inc h 19 7 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(inc h 7 4 (by decide))⟩,(up h 88 [84, 96, 120] (by decide))⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 117 [113, 125, 101] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(prev h 0 5 (by decide))⟩,(up h 79 [77, 71, 95] (by decide))⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 26 3 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 61] (by decide)),(inc h 13 4 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩,⟨⟨(up h 60 [59, 52, 44] (by decide)),(inc h 44 7 (by decide))⟩,(up h 125 [126, 109, 93] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e02403803) (leaf 0x1fe3ec7b8df)) (.fork (leaf 0x1fe1fc3d85f) (leaf 0x14d8ea))) (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0xe7dc8250)) (leaf 0x19a32462885))) (.fork (.fork (.fork (leaf 0xc21041081f) (leaf 0x11c888)) (leaf 0x15a2a452885)) (.fork (.fork (leaf 0x380400610bc16028020) (leaf 0x114e22442)) (leaf 0x2023846c861)))) (.fork (.fork (.fork (.fork (leaf 0x12a0640a805) (leaf 0x7e0ec1b833)) (leaf 0x16a2644a885)) (.fork (.fork (leaf 0xbe15c29817) (leaf 0xfcdf225c)) (leaf 0x1be35c69897))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x123896)) (leaf 0x1ee2fc5b8b3)) (.fork (.fork (leaf 0xfe1c43784f) (leaf 0x1306594b0)) (leaf 0x1e23b458871))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x670ae13c24045086)) (.fork (leaf 0x1922a44c889) (leaf 0x2b7))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xf3de0258)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0xc6d8630a)) (leaf 0x1da2b45582d)) (.fork (.fork (leaf 0x1d21c434849) (leaf 0x13a844)) (leaf 0x1f23a464869)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x2023f47c8f5)) (leaf 0x1ba2844e895)) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x109e0c264)) (leaf 0x1c23746d89d))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xdcdb2362)) (leaf 0x1f62ec5989b)) (.fork (.fork (leaf 0xfe1dc33837) (leaf 0x146685286)) (leaf 0x4007c8f61e83a05c078))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 1, 7] (by decide)),(up h 127 [125, 123, 111] (by decide))⟩,⟨(up h 63 [61, 47, 127] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 63, 95] (by decide)),(inc h 15 7 (by decide))⟩,(up h 98 [100, 102, 66] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 32, 48] (by decide)),(pinD h 3 1 (by decide))⟩,(up h 82 [84, 86, 66] (by decide))⟩,⟨⟨(low h 48 [47, 44, 40, 64, 16, 112] (by decide)),(prev h 28 6 (by decide))⟩,(up h 112 [108, 128, 48] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 74] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,(up h 74 [76, 66, 90] (by decide))⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(inc h 21 7 (by decide))⟩,(up h 107 [105, 111, 75] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 91 [89, 95, 123] (by decide))⟩,⟨⟨(up h 55 [56, 63, 39] (by decide)),(prev h 36 5 (by decide))⟩,(up h 120 [118, 88, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 68 [76, 84, 100] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 19 3 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(prev h 6 4 (by decide))⟩,(up h 86 [85, 118, 22] (by decide))⟩,⟨⟨(up h 52 [56, 36, 116] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 116 [124, 100, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(cycle h [122, 124, 126, 128] (by decide))⟩,(up h 78 [80, 74, 110] (by decide))⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 25 5 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(prev h 12 6 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩,⟨⟨(up h 59 [63, 51, 27] (by decide)),(inc h 42 7 (by decide))⟩,(low h 124 [123, 122, 128, 116, 92, 60] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206408809) (leaf 0x2023f47c8c1)) (.fork (leaf 0x12a22442883) (leaf 0x1538f6))) (.fork (.fork (leaf 0xca15424845) (leaf 0xee5d5254)) (leaf 0x3a06c0d019231844048))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0xc057923a)) (leaf 0x15229c52829)) (.fork (.fork (leaf 0xd219c31827) (leaf 0x138840)) (leaf 0x1ee3bc738e3)))) (.fork (.fork (.fork (.fork (leaf 0x420640b815) (leaf 0x1d638c35863)) (leaf 0x14226444819)) (.fork (.fork (leaf 0x1b21842c819) (leaf 0x103e00260)) (leaf 0x1f23846c899))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xd8daa248)) (leaf 0x1822e45b899)) (.fork (.fork (leaf 0x2003886e0d81a028030) (leaf 0x137e6827e)) (leaf 0x1fe3dc6b8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x19e23c2780f)) (leaf 0x1a626c4b893)) (.fork (.fork (leaf 0x1a21c430851) (leaf 0xf7de83ce)) (leaf 0x1b635469853))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0xcdd94242)) (leaf 0x1762d459833)) (.fork (.fork (leaf 0x1da1f43886d) (leaf 0x12a64d276)) (leaf 0x1fa3b47286d)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0xb4d622c2)) (leaf 0x1c22844e821)) (.fork (.fork (leaf 0x1be1842f857) (leaf 0x10e615266)) (leaf 0x1fe3846f8db))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0x12789e)) (leaf 0x1fe2fc5b83f)) (.fork (.fork (leaf 0xfe1f43d83b) (leaf 0x1546a128e)) (leaf 0x1fa3ec7a8ed))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 20] (by decide)),(up h 128 [126, 124, 96] (by decide))⟩,⟨(up h 66 [65, 68, 74] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 17 6 (by decide))⟩,(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(inc h 4 5 (by decide))⟩,(up h 84 [83, 82, 20] (by decide))⟩,⟨⟨(up h 51 [52, 49, 19] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 115 [113, 119, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 16] (by decide)),(cycle h [49, 53, 113, 117] (by decide))⟩,(up h 76 [80, 68, 12] (by decide))⟩,⟨⟨(up h 44 [48, 12, 108] (by decide)),(inc h 23 7 (by decide))⟩,(up h 108 [112, 124, 76] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(inc h 11 5 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 64, 40, 24] (by decide)),(inc h 38 6 (by decide))⟩,(up h 123 [127, 107, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(cycle h [7, 39, 71, 103] (by decide))⟩,(up h 73 [75, 77, 105] (by decide))⟩,⟨⟨(up h 40 [48, 56, 104] (by decide)),(prev h 20 4 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(inc h 8 4 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨⟨(up h 54 [56, 62, 118] (by decide)),(inc h 34 7 (by decide))⟩,(up h 118 [114, 126, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(prev h 1 3 (by decide))⟩,(up h 80 [78, 112, 16] (by decide))⟩,⟨⟨(up h 47 [48, 43, 111] (by decide)),(inc h 26 7 (by decide))⟩,(up h 111 [112, 109, 127] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 95 [91, 127, 31] (by decide))⟩,⟨⟨(up h 61 [62, 63, 29] (by decide)),(inc h 46 7 (by decide))⟩,(up h 126 [125, 122, 118] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0x1fa3d47687d)) (.fork (leaf 0x1fa1f43d875) (leaf 0x14a864))) (.fork (.fork (leaf 0x17e1041f837) (leaf 0xe45c124e)) (leaf 0x1822fc58841))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x11b886)) (leaf 0x1c62cc538a3)) (.fork (.fork (leaf 0xc217c2e859) (leaf 0x11161b268)) (leaf 0x116a2b)))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0b813) (leaf 0xc216410819)) (leaf 0x2c84d09612824c41012)) (.fork (.fork (leaf 0x1a616c29813) (leaf 0x12e8ac)) (leaf 0x1b2354698c5))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0xd0599244)) (leaf 0x1762cc51893)) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x12ce52278)) (leaf 0x1131ed))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b109) (leaf 0x5d03a)) (.fork (leaf 0x2904a08c11021441004) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0xf05d93b0)) (leaf 0x1b63346584b))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0xc257d23c)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0xe21a433829) (leaf 0x11f637270)) (leaf 0x3d8770e81ce31853066)))) (.fork (.fork (.fork (.fork (leaf 0x1320840c815) (leaf 0x1ba3344e88d)) (leaf 0x1762744d88b)) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0x105e04262)) (leaf 0x1ba36c698cb))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x12581a)) (leaf 0x1722d454899)) (.fork (.fork (leaf 0xfa1d432855) (leaf 0x13be704de)) (leaf 0x1f23dc748d9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(up h 126 [122, 118, 62] (by decide))⟩,⟨(up h 62 [61, 58, 126] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 95] (by decide)),(inc h 14 7 (by decide))⟩,(up h 96 [95, 88, 32] (by decide))⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(pinD h 2 1 (by decide))⟩,(up h 81 [83, 89, 113] (by decide))⟩,⟨⟨(up h 48 [47, 46, 44] (by decide)),(inc h 27 6 (by decide))⟩,(conC h 10 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 25, 41] (by decide)),(cycle h [12, 16, 44, 48] (by decide))⟩,(low h 73 [74, 75, 77, 65, 89, 9] (by decide))⟩,⟨⟨(up h 41 [45, 9, 105] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 106 [105, 108, 98] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(inc h 9 2 (by decide))⟩,(up h 89 [93, 81, 73] (by decide))⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(inc h 35 5 (by decide))⟩,(bitC h 53 1 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 3 0 5 (by decide)),(filled h 28 (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 82, 2] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(prev h 18 3 (by decide))⟩,(up h 101 [102, 109, 37] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(inc h 5 2 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(inc h 31 6 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 76] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,(up h 77 [78, 69, 93] (by decide))⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(inc h 24 4 (by decide))⟩,(up h 109 [110, 105, 101] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 92 [90, 84, 76] (by decide))⟩,⟨⟨(up h 58 [62, 50, 42] (by decide)),(prev h 39 7 (by decide))⟩,(up h 124 [123, 116, 108] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e05c07807) (leaf 0x4007f8fa1dc3785f07e)) (.fork (leaf 0x3f84007f0ec1b82f03e) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x1821041f821) (leaf 0xe9dcc252)) (leaf 0x1ca33462885))) (.fork (.fork (.fork (leaf 0xc20840c811) (leaf 0xbc5712e0)) (leaf 0x3483905a0ac14a28842024)) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x117e2826c)) (leaf 0x1d639c71863)))) (.fork (.fork (.fork (.fork (leaf 0x12e0640b813) (leaf 0xe21a428849)) (leaf 0x1aa2d44e895)) (.fork (.fork (leaf 0xb215c24819) (leaf 0xfedf625e)) (leaf 0x1f23646b8c9))) (.fork (.fork (.fork (leaf 0x2642c83903a06c0cc11012) (leaf 0xd55a3344)) (leaf 0x1ee2fc5b837)) (.fork (.fork (leaf 0xe21bc36851) (leaf 0x13e8cc)) (leaf 0x1f23d4728b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x3205404805)) (leaf 0x19a2b44e88d)) (.fork (.fork (leaf 0xde17c2780f) (leaf 0xf55e3258)) (leaf 0x19e32c6388f))) (.fork (.fork (.fork (leaf 0x760ac1180b) (leaf 0xc958b240)) (leaf 0x1e2304588ad)) (.fork (.fork (leaf 0xf61ac3182b) (leaf 0x126e46274)) (leaf 0x1f63bc758e3)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0xb155b2b4)) (leaf 0x3705e0a013a2684a01c)) (.fork (.fork (leaf 0x1ba1842e81d) (leaf 0x133836)) (leaf 0x1c23746a89d))) (.fork (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0xdedb624c)) (leaf 0x3e85f0bc1762c85509a)) (.fork (.fork (leaf 0xf21dc3a869) (leaf 0x1458da)) (leaf 0x1fe3f47d87b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 35] (by decide)),(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩,⟨(low h 63 [64, 59, 55, 47, 31, 127] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 96] (by decide)),(inc h 16 4 (by decide))⟩,(up h 98 [102, 114, 66] (by decide))⟩⟩,⟨⟨⟨(up h 16 [12, 8, 48] (by decide)),(prev h 3 4 (by decide))⟩,(low h 82 [81, 86, 90, 66, 114, 18] (by decide))⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(inc h 29 5 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 75] (by decide)),(cycle h [36, 40, 52, 56] (by decide))⟩,(up h 74 [78, 90, 106] (by decide))⟩,⟨⟨(up h 44 [43, 36, 12] (by decide)),(inc h 22 4 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩⟩,⟨⟨⟨(low h 25 [27, 29, 17, 9, 57, 89] (by decide)),(prev h 10 5 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩,⟨⟨(up h 56 [55, 54, 40] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 122 [124, 114, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(cycle h [2, 4, 10, 12] (by decide))⟩,(up h 70 [78, 86, 102] (by decide))⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(inc h 19 6 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 5] (by decide)),(inc h 7 2 (by decide))⟩,(up h 88 [86, 96, 120] (by decide))⟩,⟨⟨(up h 53 [49, 61, 21] (by decide)),(inc h 33 7 (by decide))⟩,(up h 117 [119, 113, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(prev h 0 3 (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩,⟨⟨(up h 46 [48, 14, 110] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 110 [112, 106, 78] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 93] (by decide)),(inc h 13 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨⟨(up h 60 [59, 58, 52] (by decide)),(pinD h 44 1 (by decide))⟩,(up h 125 [126, 127, 61] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0x4007e8fa1e83b06e0bc)) (.fork (leaf 0xfe1ec3785f) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0xe75c7250)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0xba56d2d8)) (leaf 0x16a29451885)) (.fork (.fork (leaf 0xc216428821) (leaf 0x114621440)) (leaf 0x1c2364688a1)))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a805) (leaf 0xe21b41882d)) (leaf 0x16a2744c895)) (.fork (.fork (leaf 0xb215c29817) (leaf 0xfc5f125c)) (leaf 0x1b235c69897))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0xd2d9e33a)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0xe21bc3382f) (leaf 0x12fe5827a)) (leaf 0x1e23bc58871))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a04406805) (leaf 0x7f07e)) (.fork (leaf 0x1922a444885) (leaf 0x2b3))) (.fork (.fork (leaf 0x3202c05009211822008) (leaf 0x12c828)) (leaf 0x1da3346284d))) (.fork (.fork (.fork (leaf 0x5a0ac1180b) (leaf 0xc5d84306)) (leaf 0x1762ac4582b)) (.fork (.fork (leaf 0xf21c434829) (leaf 0x122e3e272)) (leaf 0x1f23c4748a9)))) (.fork (.fork (.fork (.fork (leaf 0x2601c0200320580a008) (leaf 0x1fa3b46e8cd)) (leaf 0x1ba2844e89b)) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x10960b264)) (leaf 0x3e86f0dc1b63284d05a))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xdc5b1360)) (leaf 0x1f62fc5d8b3)) (.fork (.fork (leaf 0xf21dc33837) (leaf 0x1438d6)) (leaf 0x3e47b0f41d03605c078))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(low h 126 [125, 128, 122, 118, 110, 94] (by decide))⟩,⟨(up h 63 [61, 55, 47] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(inc h 15 6 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(prev h 2 7 (by decide))⟩,(up h 82 [81, 90, 66] (by decide))⟩,⟨⟨(up h 48 [44, 40, 16] (by decide)),(prev h 28 5 (by decide))⟩,(up h 112 [108, 104, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 26] (by decide)),(cycle h [22, 24, 54, 56] (by decide))⟩,(up h 74 [76, 78, 90] (by decide))⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(inc h 21 6 (by decide))⟩,(up h 107 [108, 105, 75] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(prev h 9 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(up h 55 [56, 51, 23] (by decide)),(inc h 36 4 (by decide))⟩,(up h 120 [119, 88, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 2, 22] (by decide)),(filled h 62 (by decide))⟩,⟨(up h 68 [66, 84, 100] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 4, 100] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 102 [98, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 5] (by decide)),(prev h 6 2 (by decide))⟩,(up h 85 [93, 69, 21] (by decide))⟩,⟨⟨(up h 52 [56, 60, 20] (by decide)),(inc h 32 6 (by decide))⟩,(up h 116 [120, 124, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 76] (by decide)),(cycle h [102, 110, 118, 126] (by decide))⟩,(up h 78 [77, 80, 110] (by decide))⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(inc h 25 4 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(prev h 12 5 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩,⟨⟨(up h 59 [60, 51, 27] (by decide)),(pinD h 42 1 (by decide))⟩,(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404805) (leaf 0x2023fc7c8c1)) (.fork (leaf 0x14624c42883) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x9a12422805) (leaf 0xed5d3254)) (leaf 0x1ce35c63847))) (.fork (.fork (.fork (leaf 0x5209c11807) (leaf 0xbf57723a)) (leaf 0x1ce2a453827)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x11be3026e)) (leaf 0x1ee3a4738e3)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0c817) (leaf 0x1ca38c32863)) (leaf 0x1b22644b819)) (.fork (.fork (leaf 0xc216424819) (leaf 0x102dfe260)) (leaf 0x1f23846c8c9))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xd85a9248)) (leaf 0x1f22e45b8b5)) (.fork (.fork (leaf 0x3c0400710dc1b034030) (leaf 0x13f8ce)) (leaf 0x1f23dc6b8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc07807) (leaf 0x13e23c0f80f)) (leaf 0x1a625449883)) (.fork (.fork (leaf 0x1a21c428849) (leaf 0xf75e73cc)) (leaf 0x1e2384688c9))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xccd92242)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0xfa1c43684d) (leaf 0x129e4c276)) (leaf 0x1fa3b4728cd)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0xb4561234)) (leaf 0x1c23045089d)) (.fork (.fork (leaf 0xfe1842f857) (leaf 0x10de14266)) (leaf 0x1fa3746685d))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xe0dba372)) (leaf 0x17e2ec5b83f)) (.fork (.fork (leaf 0xfe1f43d86b) (leaf 0x1478de)) (leaf 0x10f1fb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 36] (by decide)),(up h 128 [127, 124, 96] (by decide))⟩,⟨(up h 65 [66, 73, 81] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 2] (by decide)),(inc h 17 4 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 3] (by decide)),(inc h 4 3 (by decide))⟩,(up h 83 [84, 115, 19] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 30 6 (by decide))⟩,(up h 115 [116, 113, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 75] (by decide)),(cycle h [49, 50, 113, 114] (by decide))⟩,(up h 76 [75, 108, 12] (by decide))⟩,⟨⟨(up h 44 [48, 36, 12] (by decide)),(inc h 23 5 (by decide))⟩,(up h 108 [112, 100, 124] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(inc h 11 4 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 64, 24, 120] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 123 [124, 107, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [3, 23, 71] (by decide)),(cycle h [7, 15, 71, 79] (by decide))⟩,(up h 73 [74, 65, 105] (by decide))⟩,⟨⟨(up h 40 [36, 56, 104] (by decide)),(prev h 20 3 (by decide))⟩,(up h 104 [100, 112, 120] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(inc h 8 2 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 54 [56, 62, 38] (by decide)),(inc h 34 6 (by decide))⟩,(up h 118 [114, 126, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(inc h 1 2 (by decide))⟩,(up h 80 [78, 96, 112] (by decide))⟩,⟨⟨(up h 47 [48, 43, 63] (by decide)),(inc h 26 6 (by decide))⟩,(up h 110 [102, 126, 46] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(prev h 13 7 (by decide))⟩,(up h 95 [93, 91, 31] (by decide))⟩,⟨⟨(up h 61 [62, 63, 53] (by decide)),(pinD h 46 1 (by decide))⟩,(bitC h 60 1 1 (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10602c02803) (leaf 0x4007e8fa1d83705e07c)) (.fork (leaf 0x1fa1f43685d) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xe5dc4250)) (leaf 0x1822c450841))) (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0xb85692d0)) (leaf 0x1c62cc51883)) (.fork (.fork (leaf 0xc217c28821) (leaf 0x11361f26a)) (leaf 0x1c23746c8a1)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1422741081d)) (leaf 0x13a25449885)) (.fork (.fork (leaf 0xba15429815) (leaf 0xfb5ef25c)) (leaf 0x3d06e0d81aa3104a054))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0xd1d9c336)) (leaf 0x1ea2d459835)) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0x12de54278)) (leaf 0x1fe3bc7386f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c0780b) (leaf 0x64048)) (.fork (leaf 0x19222443885) (leaf 0x1578fe))) (.fork (.fork (leaf 0xa212422809) (leaf 0xf15db3b4)) (leaf 0x1da3346584d))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0xc3d802fe)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0xe21a432829) (leaf 0x139842)) (leaf 0x1f23a4728c9)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b008) (leaf 0x1f23a45c8a9)) (leaf 0x17626c4981b)) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x1328b4)) (leaf 0x1be36c6989b))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0xdb5af35c)) (leaf 0x1f23045c8a9)) (.fork (.fork (leaf 0xea1942a835) (leaf 0x1428d4)) (leaf 0x1f23d46c879))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 65] (by decide)),(low h 126 [125, 128, 118, 110, 94, 62] (by decide))⟩,⟨(up h 62 [54, 46, 126] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(inc h 15 3 (by decide))⟩,(up h 96 [88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(prev h 2 3 (by decide))⟩,(up h 81 [89, 65, 113] (by decide))⟩,⟨⟨(up h 48 [47, 40, 16] (by decide)),(inc h 28 3 (by decide))⟩,(up h 112 [110, 108, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,(up h 74 [73, 78, 66] (by decide))⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(inc h 21 4 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(prev h 9 5 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(inc h 35 7 (by decide))⟩,(up h 119 [115, 127, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 21] (by decide)),(filled h 35 (by decide))⟩,⟨(up h 68 [67, 66, 100] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(prev h 18 5 (by decide))⟩,(up h 102 [101, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(prev h 5 5 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(up h 52 [50, 56, 20] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 116 [114, 124, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 16, 4, 28, 44, 76] (by decide)),(cycle h [84, 92, 116, 124] (by decide))⟩,(up h 77 [73, 93, 13] (by decide))⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 109 [111, 105, 77] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(prev h 12 3 (by decide))⟩,(up h 92 [96, 84, 124] (by decide))⟩,⟨⟨(up h 58 [50, 42, 26] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 124 [122, 108, 60] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404807) (leaf 0x4007f8fa1ec3b86f0be)) (.fork (leaf 0x3f84007f0f41d83705e) (leaf 0x151872))) (.fork (.fork (leaf 0x3004004107c0f01c020) (leaf 0x12a824)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0xc60cc13823) (leaf 0x11d80a)) (leaf 0x16e2bc548a7)) (.fork (.fork (leaf 0xda1a432863) (leaf 0x1378be)) (leaf 0x1da394718c5)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b807) (leaf 0x1aa34c2a853)) (leaf 0x16e25c49817)) (.fork (.fork (leaf 0xc21642a819) (leaf 0x130830)) (leaf 0x1f23846c8d5))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0xd65a5348)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0x3c0400710d81a028030) (leaf 0x1346614c0)) (leaf 0x1fe3e47b8d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0440780b) (leaf 0x1322240c809)) (leaf 0x14224447889)) (.fork (.fork (leaf 0xe214426849) (leaf 0x12d82a)) (leaf 0x1e2344668c9))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0xcb58f240)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x128e4a276)) (leaf 0x1fa3c4768e5)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0xb355f2bc)) (leaf 0x1822844f89d)) (.fork (.fork (leaf 0xfe1842f85b) (leaf 0x10ce12266)) (leaf 0x1fa3746a8cd))) (.fork (.fork (.fork (leaf 0x1760ec1581b) (leaf 0xdfdb836e)) (leaf 0x1822fc5d83f)) (.fork (.fork (leaf 0xf21d434859) (leaf 0x1468dc)) (leaf 0x1fe3ec758bb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 12, 20] (by decide)),(low h 127 [128, 125, 123, 119, 111, 95] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 127] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 16, 64, 96] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 25, 49] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩,⟨⟨(up h 50 [49, 52, 54] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 114 [113, 118, 98] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 27] (by decide)),(cycle h [41, 42, 105, 106] (by decide))⟩,(up h 75 [73, 91, 11] (by decide))⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 108 [106, 112, 124] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(prev h 10 7 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(low h 56 [54, 52, 64, 40, 24, 120] (by decide)),(prev h 37 6 (by decide))⟩,(up h 123 [124, 127, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 71] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,(up h 72 [71, 68, 80] (by decide))⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(inc h 7 6 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(inc h 34 4 (by decide))⟩,(up h 118 [120, 114, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(prev h 0 7 (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩,⟨⟨(up h 47 [48, 45, 63] (by decide)),(inc h 26 4 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 93] (by decide)),(prev h 13 5 (by decide))⟩,(up h 95 [96, 93, 31] (by decide))⟩,⟨⟨(up h 60 [58, 52, 44] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 125 [127, 117, 93] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c04807) (leaf 0x1fe3ec7b87f)) (.fork (leaf 0xfe1dc3783f) (leaf 0x14e86c))) (.fork (.fork (leaf 0x10613f) (leaf 0x129822)) (leaf 0x1aa32462885))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0xbb56f238)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0x380400610bc1702c020) (leaf 0x115623444)) (leaf 0x20238468861)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a805) (leaf 0xfe1ec1f83b)) (leaf 0x1aa2d44c895)) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x12f82e)) (leaf 0x1ae34c63897))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0xd45a1246)) (leaf 0x1ee2dc59897)) (.fork (.fork (leaf 0x1de1fc3886f) (leaf 0x130e5a4b2)) (leaf 0x1fa3e47a8e5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a07406805) (leaf 0x790da1ac35061092)) (.fork (leaf 0x15623c4688b) (leaf 0x2bb))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xf45e1258)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0xc7d8830e)) (leaf 0x1da2b44682d)) (.fork (.fork (leaf 0xf61b435863) (leaf 0x124e42274)) (leaf 0x1de3b4758e3)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x119802)) (leaf 0x1ba2744681d)) (.fork (.fork (leaf 0xc21742681d) (leaf 0x10a60d264)) (leaf 0x1ba36c6689d))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xdd5b3364)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (.fork (leaf 0x2ec3d83f0770e41982b036) (leaf 0x1448d8)) (leaf 0x4007c8f61e83a06c0b8))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 19] (by decide)),(up h 127 [125, 123, 63] (by decide))⟩,⟨(up h 63 [59, 55, 31] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(pinD h 16 0 (by decide))⟩,(up h 98 [100, 106, 66] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(inc h 3 2 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 64, 16, 112] (by decide)),(prev h 28 7 (by decide))⟩,(up h 112 [104, 128, 48] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 26] (by decide)),(cycle h [29, 31, 61, 63] (by decide))⟩,(up h 74 [76, 90, 106] (by decide))⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(inc h 10 3 (by decide))⟩,(up h 91 [89, 75, 123] (by decide))⟩,⟨⟨(up h 55 [56, 63, 119] (by decide)),(prev h 36 6 (by decide))⟩,(up h 122 [124, 126, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 22] (by decide)),(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 69 [70, 71, 85] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 19 4 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(prev h 6 6 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩,⟨⟨(up h 53 [54, 49, 61] (by decide)),(inc h 33 3 (by decide))⟩,(up h 117 [118, 119, 113] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(pinD h 0 0 (by decide))⟩,(up h 78 [70, 110, 14] (by decide))⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 25 6 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(prev h 12 7 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨⟨(low h 59 [57, 63, 51, 43, 27, 123] (by decide)),(pinD h 43 1 (by decide))⟩,(low h 124 [123, 122, 128, 116, 108, 92] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a40c809) (leaf 0x2023f4708c1)) (.fork (leaf 0x3105209411821441004) (leaf 0x154878))) (.fork (.fork (leaf 0x18a12422805) (leaf 0x12b826)) (leaf 0x3a0680c918c31044048))) (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0xc157b2f4)) (leaf 0x1d22c4548a7)) (.fork (.fork (leaf 0xde19c31827) (leaf 0x11e635270)) (leaf 0x1de39c718a7)))) (.fork (.fork (.fork (.fork (leaf 0x1320640b815) (leaf 0x15229444885)) (leaf 0x3605c0a01322584a088)) (.fork (.fork (leaf 0x1b216424819) (leaf 0x1318b2)) (leaf 0x1f236464899))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0xd95ab248)) (leaf 0x1f22e45b8a9)) (.fork (.fork (leaf 0xfa1e43a835) (leaf 0x140850)) (leaf 0x1181f7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20840880f) (leaf 0x1a624c29813)) (leaf 0x1a62cc4b893)) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xf85e93d0)) (leaf 0x1b635c69853))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0xced96242)) (leaf 0x1762dc598a3)) (.fork (.fork (leaf 0x1da1c43684d) (leaf 0x13c848)) (leaf 0x1fa3b4668ad)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0xb5d642c6)) (leaf 0x1c230450891)) (.fork (.fork (leaf 0xfe1842f81f) (leaf 0x134838)) (leaf 0x1fe37c6d85f))) (.fork (.fork (.fork (leaf 0xfe1041f83b) (leaf 0xe25bd24e)) (leaf 0x1101bf)) (.fork (.fork (leaf 0xfa1ec3583b) (leaf 0x1488e0)) (leaf 0x1fa3ec7a87d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 36] (by decide)),(up h 128 [126, 112, 96] (by decide))⟩,⟨(low h 66 [65, 70, 74, 82, 98, 2] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 2, 98] (by decide)),(pinD h 18 0 (by decide))⟩,(low h 100 [99, 98, 104, 116, 68, 36] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(prev h 4 7 (by decide))⟩,(up h 84 [83, 88, 116] (by decide))⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(inc h 31 4 (by decide))⟩,(up h 115 [113, 119, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 76] (by decide)),(cycle h [66, 68, 82, 84] (by decide))⟩,(low h 76 [75, 74, 80, 68, 92, 108] (by decide))⟩,⟨⟨(up h 44 [36, 12, 108] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 108 [100, 124, 76] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(inc h 11 6 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨⟨(up h 58 [60, 62, 26] (by decide)),(pinD h 39 0 (by decide))⟩,(bitC h 58 1 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 16, 40] (by decide)),(cycle h [9, 41, 73, 105] (by decide))⟩,(up h 73 [75, 89, 105] (by decide))⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(prev h 20 5 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(inc h 8 6 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨⟨(up h 54 [56, 38, 118] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 118 [126, 102, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(prev h 1 5 (by decide))⟩,(up h 80 [72, 96, 112] (by decide))⟩,⟨⟨(up h 47 [48, 63, 15] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 111 [109, 127, 47] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 63] (by decide)),(inc h 14 3 (by decide))⟩,(bitC h 30 1 1 (by decide))⟩,⟨⟨(up h 61 [62, 53, 29] (by decide)),(pinD h 47 1 (by decide))⟩,(up h 126 [125, 122, 62] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3c426988429bfb27244e38a0b141225044a180f309aa210a6fccdf51bf2281a6fac9f91b8a27ea6fccdf91be637dc4fa89f713c2278c6fa898d135631d44ec8dfb938e222c4e44c7598ea26fa6fac9e313c2260c44189849bef37cc6fb89929be737cc63e897c9be737cc6e1896c9be737bc6f9895c9bf337ac6fc4def9bd637bc4a54deb9bd637a449b4deb9bd637c46f389211246246448d890b11ee23c443488f29bf337e46f78df31bee31f46e189df18ea26fc4ee89c9138e252c4ae896d12fa264c4d5898d131e260c4c2897b12d6256c4a48941128603d426c884298eb37dc6f58de91bde37cc6e18c7d1a2e31d46f68991124226a449b89c1129626944ae898d12da25f26fbcdf718fa25fa6fbcdf71b8625ba6fbcdf31bee257a6f9cdef1be6253a6f7cdef1bd224e26f7cdeb1bde249a6f5cdf11bd624326f8c9051b7e241a6f6cded136137e66fc8c7d1b8637dc6f98de91bde270c4e289b11a2e26a463a899112fe25bc4af894f127224946f6c91910de246a63ac9b1130622044c24d1793622664442899a9bf337e46f98df718fa370c6f48deb135a26bc4cc899b1a2e24e44a7895f12de25fc4c88993130625f44b6895d129624dc63a890d124202f448c4c75920a31d44834d179bde37ac49289271236243468b89069bf337e463e8dc31bee37cc6f48def1bd6379c4ca8997130625fc4b7895f129a253c4a08939124a249c48c890f002223c447b4df39bd237cc49d4de9925e37044984df998fa37e44c04c7d92e6372c4ba4df99b8637e44b84dc392c6370c4b24df99bee37e44b04df79bee37cc4a88953128224ec4978c7d126137e66fc8df712a937e66fc8de9127d37e66fc8ded125937e66fc8df1122d37e66fc8df5120537e66318c6111dd37de6f48df3127937a66f68de9125537b66f88ded122937c66fa8df1120137d66308c5f11d937ce6f48def125137a66f68de9122537b66f88ded11fd37c662f8c5d11d537be6f48deb122137a66f68de911f937b662e8c5b11d137ae6f48de711f537a662d8c5911cd379e62c8c5711c937966188853185d376e6ed8b589bc7376c5ab4de19bb62d526efcddb16a537765a88ddb90962d3a6ecc0091176002a6ebc0091172002a6eac009116e002a6e9c0051166001a6e8c0051162001a6e7c005115e001a6e6c0091122002a6e5c00510fe001a6e4c00110f6000a6e3c00110f2000a6e2c00110ee000a6e1c00110ea000a6e0c00110e2000a6dfc00110d6000a6dec855109a218a6ddc853109621826dcc84d10aa217a6dbc84b10a621726dac76b001536ce3b4800a9b631d9c0054daf8eca002a6d6c763001536ae3b0800a9b531d7c0054da78e8a002a6d2c7430015368e3a0800a9b431cfc0054d9f8e7a002a6cec73b0015366e39c800a9b331cdc0054d978e6a002a6cac7310015364e397800a9b231cb40054d8f8e56002a6c6c00b0e5200226c5c00b0e4e00226c4c00b0e4a00226c3c6d5000d361636980069b071b440034d818d9e001a6bfc6cd000d35f636580069af71b240034d798d8e001a6bbc6c5000d35d635080069ae71a7c0034d718d3a001a6b7c69b000d35b634c80069ad71a5c0034d698d2a001a6b3c693000d359634880069ac71a340034d618d16001a6afc689000d357634380069ab71a140034d59800e1a0c0024d57800e1a040024d55800e19fc0024d53800e19f40024d51800e19ec0024d4f8cd2000a6a6c6670005352e2b080029a93143c0054d478a1a002a6a2c50b0015350e284800a9a83141c0054d3f8a0a002a69ec503001534ee280800a9a7313b40014d3789d6000a69ac485000d34ce24180069a6312040034d2f88fe001a696c47d000d34ae23d80069a5311e40034d2788ee001a692c475000d348e23980069a4311c40014d1f88de000a68ec46d0005346e22f80029a3311340014d178896000a68ac3690011344e1b380089a230d940044d0f86c60022686c3610011342e1af80089a130d740044d0786820022682c33f0011340e19e80089a030cec0044cff8672002267ec335001133ee199800899f30cc40044cf7865e002267ac009065a002a679c0090656002a678c0090652002a677c009064e002a676c2cd000933ae165800499d30b240024ce7858e0012672c2c50009338e161800499c30b040024cdf853a001266ec29b0009336e14c800499b30a5c0024cd7852a001266ac2930009334e147800499a30a340024ccf85160012666c2890009332e0028287000d33260028285000d331e0028283000d33160028281000d330e002827f000d3306002827d000d32fe1338000997b09940004cbb84c6000265cc183000132de0c08000996b05fc0004cb382fa0002658c17b000132be0bc8000995b04c40044cab825e0022654c12d0011329e0898000994b04440004ca3821e0002650c10d0001327e0858000993b04240004c9b8112001264cc0870009325e0428004992b020c0024c9381020012648c07f0001323e03e8000991b01ec0004c8b800201e40014c89800201dc0014c87800201d40014c85800201cc0014c83800201c40014c81800201bc0014c7f809e000263ec04d000131ee025800098f301240004c778056000263ac029000131ce013800098e300940004c6f80460002636c021000131ae00f800098d300740004c678036) (q (ReplayFast.packedGroup 6 0x139278dcbd51ba22f5a78ccc0d1bae303a78bc2ef05a20c7a78ac8450bd215bc2648ef71ad635a42d74edd9dba2fa2789cedd17d53c465fa830117ed3c3e612839f184d3c362f485ed0bde211442b83d503ad3c2e41d8f050fa53c261d783b319f23bea783c2d905213c163d187a503653c0e16883f906f21042780ce8f0f623bb442b4eff9ba236da77ecdd5066d3bee1c9838b1b753be62f088469def12442538db89deb077c4224ef3877e06ca776cdd11dd9343e42b84271a1e0e4c6dd4ef187c606a2777c4cb01de211a776c2f7053d3bae4278255114e095a774c2b1054e36da773c2af054a36da70ec83b1c3938b642388450b0638b2772c53502862112771c17703d206f2770c6d90dca36e276fc19503793b765f28dd317cd39d62aa8e749db708141194ed9909204a41144d099a1234440ba4d0b9a16344c0ba4d0f884e343c2154ed7832a06fa76ac841012e005a769c6e91da31dfc4054ecf8dbe1bc46dc4ecd8f421bbc3474ecb9052215a764c6bb1d6d3b1e704849b092e3b1607e8ead80be210273ec7d711ba1f4a75bc6bf0d86213c754c2730631334e6498ebf19a60c626bfc857104a35fc4154e9783fe07ec1008e971d52064c3a88eb69d6734146dd4eb78252215c42287b110621e8c3ed87df116a08a428f8eb71d3a3acc2b58ec3109e09cc1aa83191cfa3b0475686f710a1365e231865a9d67215c3f18eb310521bfc18d4ec38d621a9c6dc4eb390ae1f8c41486ff1aee0c7c40b88ab0eee214273ec76f0ef60eba756c2e105ba202a753c03908b2210274ec6a51d393afe18d831919ba33846db4eb7908a15cc75b85ae9d533a5c10081fb03fe215c41888450f623aa40c58ebf117a1d64753884f0fc23ab44154ebf90ae21143d88e6f10621e8c3ef8ebf1b7a215c41888450f621f8441587890f1a36a44148d65116a1e8c3858eab109e1ac435f8129045239f440b82e51aee0c646dc82710ae621442d786f5095e210c04980d29d7f215c41887a3108a1ec43ef88b51bae14cc75f85b10ae63acc3c5878f1d3a3aac4278ec30d62365a761c12910ae1f8c4148d770dfe0c6c18f82711022205c428840f0efe0edc1a58e809d570d547554e9d90ae20c43578e9c9d67211442b87b10a6620c43d187df116a20944158d7f1d66356c35786b1109e04a411483550ad63b0613983af0632103c4058d9b8f020dfc4284d9790ae20c43d188450f6236e475f87df1b2e366c75988249d7f215c4228d6b1aca16ac6d088249d7b343468883b69d770c7c455831a9d730edc45683b09d6f348c2cb4eb59a4636e2759c8450b6216ac2b98eb19ade36e2754c85710621e8c42287b10fb21f6c754818b10ae20c442287b110562354427875d1d5a3a9a757c6fb1b713ab63c4878d1d5709cc1d84ea9908a1ec43d188310fb61f84753ce6f0e9636f2752ce6f1d4714cc6de4ea1895e16ba74fc857102a1c244144e9d9b721bec74dc7e310513a663a587511b793a5e2e285b7109207ec4224e9586f23a4e0c483ae9d2311144204e8f8f721ecc42283dd10ad3a3633688509d17024c0d94e8985c60b74421846710a13a1e01a809701993a161df83c510253a0e1fe87f310ad3a060ba8e7f82aa05746dd4e7d90ae1f84419882b1b52204a73dc6bd0d761adc066803f109d39e603388509cef10b442b4e758ab205646de8dd71b7539ce15682a31b6d39c621588569cdf211429585710b6139b662a8c6498eb31d45de4e6b98ea2eea734cc751771371e6e38aac9ccf371c5554e659b8e2aa2731cdc7154d39866e38aa49cbf371c5514df99bf228f26fecdfd145539766fe8a289cb737f45134e599bfa289272bcdfd144537d66fa8a049cab37d45014e539bea2802728cdf513fd393e6fa89fc9bef37dc4f94e4d9bee27c26f9cdf313ad392e6f989d49bdf37bc4d14e499bde2682705ce0b1311391e705898698fb31f44bc4e4598fa25da6e1cdc312d1390e6e189669bd737ac4ac4e059c0a251a720ce05128937a66f489349c7f37a44994df19be2242a71ecdf11211379e6f388f89c77379c47b4e3998ae238a71bc8550fe938d642a87bc9c67214c1ef4e3190960922717c84b048d38b642981a69c570e9c20e83229c5300644204e2783ba2112712c27306f2062c1d74e2383f60772710c5c50f461f6a70fc5cb1c3b1e8c3e94e1b8f621f5266ac31919aa0c7270cc0b501260aa40694e17908e13243f585dc9c2b14b429b8dbc9c271e8c3d281b89c231f944074e0f815e00c406c4e0d87220e646dd4c75976a37245db4dc7953e371c5504df79be6276c6fb8c749c0f02dc05c88451b6e12d46e78db89be737bc6f98e069bef37cc6fb89aa9bdf382c6f7898a9be737bc6f9898e9c17260c4c28e09812a210c252809b1081381e4d389bb137a345c4d04def9bde31f44bd4def9bde370c4b54def9bd637bc4ad4deb9c0a37ac4a44e059282250c6ffc0691086119403288409bf337f46fc8a2c9bfb287c6e68a209bf337e46fb8df3143628247018dfd137e26a44d58999131a02ec4c14dfd9bea37e46f58def1b8637cc63e8a1b1c0628745028e0113e227646fe894912b637fc4b5897b131d380e5058a09111226c2700ca0b1412278444789e29bff37ac6f78dc318fa282c50489d913b6271c4e489bb134e37f44a4895b12d625ec4c58983130a) (ReplayFast.packedGroup 6 0x14c7e550ab8d7617043ec50a99bfe019c02f88511082186c374865aa14f1dd43b88e7902d9429621a843310b5428e01f80410c714286033838702d9427e42380b5039e3e9c0fa509d879a0efc3e9509b90860b540738100a13306cc77983cd0fa5425e70484a1019a00d442050958a3a1464420805f02d9359642b8d651ad220a2849c5250a2e36f2848c51d1d5a3cb2847c45708ba210404880cca11b1ec43ed508b9c1206ca844cdff20fe3dec3709076a10f1b847e650858fb6420e3d88856a1033a8c6de85150a9941fe6ff806709c141f66d08dbca0f736846a18dbca0f302746db4e239c46211283bcd331b7141d60fd8230a0e71d5c3ae83aea0e332b40df506f822e034c6518232a0db07ec1008857108a1ec4414506b9a7e36f2834c77110a1419e09483189d530494754506589923be2831c85720c30fec423505f9d1e1054416505d9a523be282dc11f20b3024c0664e3b811a38ea82bc4c3099236e282ac19d0375414e22088409eb73d6c4205051840e17ec4224e4d99c633b40814df787f210aa71dc1a3037d379e27b84fb0451345e33a86731e613e664218f99020203ac6db4e03856e03326fac195034221142df87b11bd33a8c2d84e05836606ec0468fb11c033ebc42b4ded9bda26da6fccdf91bfb37f47008def1c1631f46e18deb1c0a37a46f8891f123237d450b8a091c9203044cc4e019c0237cc6fa8a171c0626da700cdf51432395450b8e0113d937b66f68d171c9226e26f6cded1be2247c6f48e051bd6370c63e8e0b1a2e267a6f8cdf11bce38e447088df1c7623c443288f29beb37d46fb8e4b1392271c72689e11116278a827cfc1155d41368268847209e21245978201165941368268857165e17e4596504f965e3e74596504d965e3e6c596504b979a373c5e75049a092210c5f782e717d941265f786f917d9411e6038dd51811411660a8ff11825410e60c8dd9183540fe6218c45207e41063f68846a07f31147bb8c42a07b30cc3d28c34a07730e47478c3aa07306540dc50379b763bec1a383b0a06b06740da50338faa35c431e50318ba23e32817c48b1b7140b677d8e76a05733ac6db50299d1e1ec47385027828204ec42c502596b618745ae502396d22dac31a862d10b54086422901f815202bc42c4f399e721594424501d8b5e211280dc847099e15e477c501988ae2102807c8470bd2403a80bc85108c6186c33050159ba636e2809c575034a2112808cc4f18a1403e2b78ef8a01b215c7ae8fe3109217ec116500b8dea203a6bbcd771b7140260fb8846a00b15e42b9900510893f9e0498fe6a00f04dc09a8858a00b211c10881a503ed400e0c48174a003062c7ffc37902e93f8e7f188569ffb017c0bb4ffb9b9636e27fcc3b319fe0eba7fbc17710e605d27faca3f0a6a29027f9c53110b53f660338fd89fe30d6c3ad884e9fdf214432f88d30cb93fb616982db1b6d3fae17d8fd09fd30adc7f3c03f01993f9621e88409fc71ec47ef4fe19bd238127e3c84300be3f1a7efc82b10ad3b363128ecc9fbb06540de4fdb96b618a45ae4fd990a237fc02f86611faf186c4204fd5832a06f27e2c84305563f146db808f02013f4e7dc82d105b23ebc6db8fd185420c6a7dcc31d06320aac7d74fbd9f7a3ee27e7c2731f8a0c627e6c4ab095a36e27e5c16f112e05da7e4cdff00ce3ee27e3c09f1e9d3f1615082ab1f4d3f0e41688569f8306342b688489f7f063c1bc81709f7b214446286649f7715640af88469f73197c4284fb7904e215a7ccc843011e038c0804f9d9f3a3e627dac3c5077e20427d9c75d0eae0eda7d8c5ed0be2211c0ca88449f5f0bbc17b8db69f5b15542a7818702e93eae02f816c9f2b3e547738f799ef202d40674fa9811a06e27d3c0e101ce36da7d2c6bb1d1e1f627d1c84703e6326c0fb4f799ec6033443e8f789f4306540dd4f9f8c86192442d4f9d842617bc4234f9b841a086c4248f998be621127cbc06701f93e56052808b01ad3e4e424820504553e4631586311e793e3e35486b31b713e36424812504513e2e16782ef06453e260768eef1b6d3e1e09c813d10b13e162f686149f0707d44234f819082111c460843e9eff096c4284f7d828e36ea7bdc4e910853de604c8db69eef1f9c20288569eeb1d5c74787da9ee713dc18f4f7184ba21427b7c8570bda1fbc4154f6d9d1e0f543ed4f6b820a210a7b4cd871b713d9e4228f610af606944234f658d823d427b1c0cf10ce034a7b0c1db10893d7e0fa88469ebb215c41b87b10be220aa7adc85104da3d6611b825a9eaf1ab43518db89eab210c27388c309c93d4e0b68177195234346dd4f518eaa1f4a7a7c0fd10853d361be816c9b1b36346c4839f1e7e215a7a5c8450ade17dc2d84f49840a07ec1038857108e1f944154f4790ae1f942f6883310553d1642184e7118e13a27a1c1ff04653d060ec88449e7f1e343c78dbc9a37211c42184c709ca346c2ee4f3d8982131c42d4ea38a563a8a79dc6770cf20eba79cc1930aca08a279bc84108c63cd630d843c9e6709bc1d74f3183160de41d74f2f9df60eda752c8451d4a16c2796c18b06f205b2795c6c1057e213a794c1d71089386e41a8e1a9e4f213c30d84570eb219b431c4f258dea3b42791c8430dd613dc2704f1b9e362f62790cf1b17b53c6678c8c109e3f210c36d8f1d8992))) (q (ReplayFast.packedGroup 6 0x356e876911f1ab635e46dc516f9a6a36e26f5cfaf207b39cc18f4fe1a26636b48764f3b9e7609dc4274e5990a21ba433a90ec9d7b3af41b68174a08f2d7c5b64ddf96be2dc2869d0d31bbd37768698ddca1ab2b4c86a50b395a642ca827d04f15853c6678c8a74a16f296c53a4f2194b629ea78dca331489395e5198a4a9c9f393c72b4e439c863c6c79090b7208e3c6678c9045a08a39647f0903c9d6f1aec75b4fe19bda3f8283ad075109137c66f88dea9c9337c47244def9be237ba825cdf12095390e6f88e429e3737c478d4f219be23c8285bcdf1216d411e6f890469e3337c478c50459be2411272ccdf11cb140f66f8903c9fc337c47f04ded9be237b28b6c6030f7d45ae383846aa2d31e443c351678ff21fda8b2c22307c9458e111824a9be70f8c1f04def9bde37ca825cdef13a13926724904a9bd737ac4e6504b9bd6274a6f6cdeb1bd940fe81f8c4aa07730a481d5043a086308a85cd0b92095458685c8bfa98eb2e8c63a4e45974639128afcba11c8945765be8b8ea2b72dec5c750bf96fa2e426edcddb16cd382e7058b66a18b431485f50cfa19e42fa866d0c52199456686790cca0832b345714e51959a2b926e3ca851b8d3b765428edc9bf337e45364e559bf229aa725ce4b1ca937ce6f98e509bd737ac4da4e39989a314271ec8f11c7938fe4798e3c9bcb23c46f24e4191e63792825d04b17f9370e8258bf89bd737ac4cf4def9bd637ba81fcc41207d40ee616903aa087300c82150b9978e42e263acbb318e939165d88c749cd72ebc7354c7d975a39aa734cbab1cd1391e5d48e689bb72d346ed4e0b9696376a6f1cb491bc5397e5a38de29bc32d146f050db968637826efcb411bbd436659f8dde9bbb2cf46ee50bf963e42fa866cb1d217d430658d90c0a1972c6486050c3962e430a85acb152185434658990d0a09b2c4486850d3961e434a862cafd2189433e57d90c4a18f2be486350bd95ee431a864caf5219142ee57990c8a1ab2bc486a50d795de4352721ce4321ad42ce57590d69c872bb47218ad09e372b54721ce4315813c867218ac49b8f2a6c6e34edd953a371a733ca991ccd3c4e54b8e669ccb2a54732504995263992731ca911cc539865478e62a16f42dc730504f95163982721ce43209d42de5468e439c8629ca823ca771c87390c52c4f1994ba390e7218a42a08b291c721ce43146139667218a349cbb285472e4e5b9426396a81ed03d1cb1395e5078e589c87390c72b503d9c86284272ac9ef1ca939464f68e549ca727ac7294fe19fc23942727c9e71ca1390e7218e4e9fc327a4721ce43139537b672189ce9bdf37bc6f64e499c9237b2721c9b31c8626726f8cdf11fc139b66298e6c9c7b237c71e4de591c238f281dd03b1bca40f2821d043208a3c646029046a17342e485b504ba096412285cd0b91e25412e8258edca17342e45f1504ba0962f8285cd0b91e41412e8258f1aa1732f2c85c504b9792412a85fd0bf2165430686090baa187430c85e50d1a1a2433a869d0d32099371e6e390b49ccf399c8654e659cca4332731ce6321b1398673090daa09f413c5448e5e9caf283472b4e4f93ca393a6f5cdeb1c15390e7218e469bd737ac63e4e439c8639126f5cdeb1b85390e72189571c82247471f4e3d9c7a38e447a4f779eee41028abc45b08ba3824066508980ce42227e2c2a11f89427e0e3909ea1231464848508b892e422a84bc497212d41b60ff906ca14f1dcc853508f88b6423a8aacf8510913b366e78ecc9e0f373c78351539bfe11a28a8cdff00d539367268842a0bf1f9c82f514f83f2211a8a6cdcd0265452e2138856a293179442351478c2a21228a2c5df108d450e4128856a283139c421513f8b56211289ec5e3108d44ee2d98844a27316c442251378b5a211289ac4e3108538ce7478e32a267198c42851319ba61b5a897c65d10a144b66e68510a257372c2434e07814e381a894cdd70e8d449e31e884ea24b10a442b512383e2211a890c42f10ad447e3308850a23b1904427511b9baa1cca88cc43f108138d67478e34a22f08c4424511584522122889c22f109144462728842a21f1384421510d888e2102885c443108144260808842a20f097c42851059b9e0a42881c26110a1440607f8842a1ff18ec42750fd8c7e213a87dc639109d41ae6d9906aa1f3210c37690f789ee139a73ac1651ce943d60cd8583108934fe4238d3f1a82178a879c84909ee1852878c271075d43be053808d01a543b632d8850a1d7025c01b80cc9d073ddc7418846a1d31d4c3a68dbca1cf029405a8db6a1cb373c34750e383f60814870c8470fca215a835cda120d535ee2708f7b1ab635ec83b50df85ba437613883189ecf15bc7b34df19be2247a827d04f1561436e8278ab2a1b3413c55a50d795fe2c0286acaff1605434e5908b22a1a32c84592504da09a2cc2867d04d166543368278ab6a197413c55c50c995fe2c12863caff160d431657f8b08a1872c8459350c196422ca285fcb21165542f68268b34a177413459b504ba0962f4285cd04b17a541268248bf0a16f41245f95047a08e302a822d045182d410e8218c1ca16b413c55d50b3a09a2ce281fd03f188d37f66fe8a3aa07b40f461b503ba07630f26fccdf914a942c67ef8301105d39e63bb8e78a15f09c41924cd799be335c06950ad82b6) (q (ReplayFast.packedGroup 6 0x215c1ea819720594b9e8878d2522214b967fc83b306964a4a971c06302d94b863cf926b1c2547061d783b106ea0db48e052df8a42189c88d4ea58b6a15bc75252dd908a16fc3e29138a59f1d4496752db84de0df41d752d99d02211a969c84308c64b4a96bc0a31b6d41f687181fb20f94b565e0827b177d4b4e91e910ea5a3334c06751c3a3863832938c2d724e14aee37a92bb10a135266a48db90c4a4462967c5bf0f621e7c3ef52cd82ba4022965cb6b11462da2964cb5b048a2d72963c8ab063d4b1604681bd1932034a961d05722694b0604b81b2a3db3a9c22b91ed01994afe0fd9112a57b272426589c69c5b078471652bb84da4ae269fc305060636da83ed07d1a7e3d246d28dbca57349b43768318a56f266405b899aa56b4a2c95652b395ae435a958c0310162033a957cb9511522e4a92ed13f1a5e4972956c51d0a994aae0ad805502e137966f284391c794aa65ad862316b94a9e310911aa54b0d246dd5289807e4a22951c1e51ed536767db8d9d1d954a865208e15147d4a7e5b5824d16d14606423857923014a76424819322294a6e424818b22294a667518844a52f438c4084e07895e381a94ac4df1e9d33fe67f92939a2236ea948cf4f1116041a947c4af1b714a3693686e90dda3e5c428528b88ae3a9c4279289857a0332943c7e90fc2485283ecd3f20f94a1628f85131b794a0e0538db69dd702c46398db7199e3baa8ffc03d23fd49a635b9268a50337fc887527fa1ce034a93ece09226949ee4cc84af133549e66688fa6a4ef14546de527590ae48046fa525f899a497a939c7e5102149c61678db6a46f21443369236a4df485c801526d8df21bdc42182df10a13ea60cc8fa8a403215c3f09200a4d71f943f08df5108d3a867508844a4d31d6470d526780be05b2932cf2710a1498e70a8dd91ef9498679586af01a636e46e990e6a4bf3e242628dd11b71497625a8db8a4b71ed43ed52598fa623443ee4f3386b23cca92bc61f21c9495602a805d10b1494e05c8db6a4a30dac6dd524f9086382404b910f08c22102835c74b0fa9490679582b724821f527f1c845108e215c3f287b11fc644f48359138a49b3abc765524b9f123d7a924c7d9119e1f72923c6f5248b09c442852439d461ed489c52418eb2213a828d05110ad405625a90151b6d46d6420861b236a3cda71acf2b0fa545b6300916d1c6948fe6ff8067226948f624784a31b7148ee66d8f60a44348846de522b90ae130c91590569d633604758523997ea2fdc17982fb1b6d48de30d90ec9de31bd44284e2d996232b410e8e2d1de2087a91ac2b71fcd48ce30d90a2a46334c46dc522f9bfe05b2916c84902524842915ceaf0f5e3b2a914c7e51021489e35286af20ad48960cd81951df1488e6d38dbca44345146a28ef8a43f1284420521d908636e482b848f1ef5486e37488509d4316147505219a1c6204290bce9703c206f290ac85703fe211a909cdff08c63d3442852119092062c88a520f872a0e346dd520d81a621b406b520b812e06f2904c1fb108d481e05d8f60a40b06547095203899a13146dc52019b523f8a8ffc03110b144b60af912c9d8b124c7624ed5908200dc11b80631da947f6423819d02aa40228fdc37d10a134be89f8d2f227147e604b8f04a3e747cc42451f796b608e45ae51f594e2057c53751f38316445a8f8c7e90eda204a8f7c759231947b604b88409fe714bc7f951e9909204a48f44f3b9fe23cec83951eb908a1edc6b7913ea3d321240c59114a33f1f546d1884f233e234c89351e790863e9c8844ec79d8e125c42151e58bda3ec442382131c4d478e77d8e0d1eb947862ac85551b79477e0c58232a3bb36443e951db88a6116c420884f1eb321441378f58a3b30d1413783b4a3af1ea4371862521c9475624a910e9d1b3a3442751d390ae3e6c8a54cdf9f36215a649cc9319be36da8e8c84320ae3dea8e7c84320ae3d1274ac35904e63a528e6c49709363ab442151cb972a2e4c8db864510b54726520813f147d471e1e3823b1df9471602988589d5f1bf47574f7d9dca3df28e1cdcd1e7d47066818dbaa36309cc8d851bf8eb2463483951bd81863d827acc85100c63d628ddc7a70ea21f4a8dcc9c901d2271a8dbcb950c9a2e4a683cf611a0e3bd27accf5910a146d669e8e909d6334ac75850539082414c462910ca3671ec480e51b184f609c48d48850a35f3f343db901ca35b353442d51ab99563aca8b9cdff22e546a642784550c3643ea8d3c7d30faa1e843db8db8a3471d248d151a5832e06f28d1c74f1b7946860cb81baa05f1274817519f909e1d243ea8da321fd46763d3874f0c32446a8cdc66b10b546661a1834b1b75465e8318844a32b2fd48c38bf6a327309c79f8c24a31f37fc033805f231d3cd679a8840a3231f4c6cc87d8a31f3f9430d8850a31b09cc4274f3588aa3cd28c3c701230d462e1218efca04f0c7c452831ca07b08f477e4ca19942036c81e5007a00e409c6dd51898f5a1d243ea5171908e3a0c8319170a30f1bfc6dc5185830e08ca8c1c847230339d489e5161972a191c5c9515f96f22dd48af9160a2ff1eb43ed517d84e60d641d7516197162e1c5ce8b9918fa391c5e28bc322c2370c6009042a0c717a42f89062a2f7053c6dd517987ee0ffc8bbc85722eb17b442351738aba05b28b8c56f2279) (ReplayFast.packedGroup 6 0x445281ec34d2079439630b90e49c970d5c1d74dfb8dc23d663f5880ea3f747ec7ac4df99c1216540d950f5834243d44234e559bfa395452b8df9147e224c5204defa55237bc4f189e11bf6392a957cba5255e2e9a95acbdd05762f7a6b0cc211b36307a6feca2f1bf94aa648d92a9109e117448c52a99236010c48c4df994a237e2725d04b1c9547de8fb92a9109d4a762b2929c9ac7358c6b08fe4a52b37fc94a52758572471a948c093261a4c143bf8851100249b40c5928d00ce08cc0839051238e0a9494882af1f4d42ae3d890aaa61b062c982838111ae2144033816c9f6706647d94d918d761b0c6c8530583164c1294dcb5b047e2d7263ccf4f18f244227d9c0a51ec146a61f987d2a05b40b442b4f719ee222848834d27a216349c7f25305a14e4c126c8c26d05be0c62982d3050aca4452806c2bb238d4c169828232a4df0b8c75b5267995a06d2949cff925260eca982d3050702499c420926f205e40346c8835702da0ebc033827b10a246fc8d44d919b220e048df8fb3108a4c14933884124de40bc42784552536173480690510c1e4c3404981ff24ea4ad470992769f670e04937902f201a499c42093051f660d5c0b683af00ce09ec42891bf23513ece937838125364c149338841205e213c22a85cd237e3ecc73c816c9f67438c7da8edb012607ec42390e320a23ecc2a6907d1b524bec7b787c510213cce8f08174a4df4c14806911520620e04937500d87024c14806902f0d7e213a8e3c2df21b940be1aa8f4984e60eba806c2bb260a3b2481886bb0d7e0b8c16f884f10a209cc8508777075e0c6c7f8834d0846215c8e1900d1e922112806c8570f6240343fd87da9e93438c7a487c3102136461c08e7902d9424677d83b2a61b4c140498381237e499c4208453108a4c3440392fb212249da986c453108e21149868d911b2a1f7c408854d0f6e1fac2d4902f097d42861d988a7076d49be8df80931e15493642b8d2f24994c16853930524de0dec85091c706ae1dfc8788850a38f428488a8567214249bc8e3930501260dec403877f10a23ccc985884f0eb21f4a850d0a724de0dec982816d00a601646ff817524ce210485088510466471c049921725120efc7798357109e06fc1d7861b1132078413d91331b5a08cc65890512622211c427837b1006201c3bb913d1f5a47848d187df1b464472900cdcd1df54c467958e7b20de033401782e32622216290bc23306f605d4658816d00a60164850885120a2024c40188070eee1db490b8847240221149848fe3227a082c71a919123c14c2687a856f03794806423823302ea32c40b6805920a2024c90091911b7a478489e819b0aee06f2900c23304063cac73d80d324020b8c988c26b20cd49be982926f0ee61e0c3bf885126220d5c13883aea623024c982926f0ee61dfc428930b0f063ccc42791c726221fec3ac87d2a6173cac73d82df04e2419a988cf05102147163ed88d50fb149be11993050126429c78288110702400c937816d1962211c02c80530fca215c1058e35238a0d5c1d783b7197a216401780d718e2053271ac0931e5603347f3802f109e216417e826b25e547161198093260a3c14408838124de211c3f28857041605b473c90031962438c82891c723894a462ad8067252245128e3c5cf22293ece84a81b29d2f066c2c781b8a60b3ce49828e97212339e47964e97a60a477c8288389222a173c0498e971db607fc42390910eb23ecc839884f08320e4c1c5920d04de21443b68759109e3fc44228ea31d3237342bf8dbb22760f2405c80a70822471c16a8db6a123024c88a85cf260a0e24933884123be3a5c0ff8edb108a477c828880725f63a8c848854d1d4e4a2c71a80cca123424428a8ef324b636f274bd1df20a20e2404988571d2e1d647d99073109e32e465e920d04ea328c90088450f624ad47518e99227e44e4059857f10b2211c029815b02e14806057885900a605c463f92ff020d3a5e8ef90510712499c42080931d2e480295acda91b564032900c857108a1ec440392010fb63a8c95a8ef29d2f024c74b52f7a1ce4bf274bd1df03f6414440392fb20fa3a5c79587d3256a3bca74bc0d3019a07047538e970a994bee4018daf0eda451442882eb25f53a5e84881bca60b44542b2823320a2366c04993051d2e4bda828cf9b20a14c166cd9267108208cc88a85cf01264c1476d820904164c44985928b261a39e40b6530d908a211c98687fb1c2643d489e930925b94c3642288111b563a8c93b87c9261a3a6293bcea30fbe15343da9276a617173c9858d8f9b1e4772985c8470b9e024c78291c5908a366c049881123221f4c6d58dbd0eb23ecc8398ea30afe213c1cd82752276483405991c502d94c46422884701263cac0668ea726224c2c98388110f9636ac7518f4b227243d40de53119b3639e40b65307908a211c9858811260e36ac3e38e99261f3a8c986c57f22714c2e42288470ff6384c3e190f5227a44e4984cdaf1d454c1e40887db1b561ed48405305908e215c3f28f0510214c0e22b90faa60308e442752ff85aa0ba487352fda41a034c35e8f26a5f7019c94852f98382034a7cbc2eb1f2d4bde0de81e102e94bd60cb81b6a5e73cac35b831aa54b0d4c95252f19a623a42928c3b107660d0c92852ef9c1206ca976c36d1b754bae0aa8176a5d3)))) (q (q (ReplayFast.packedGroup 6 0x4b0c31786a7109e186c893911d1a3e113c8cd54119e56034a7b8c0671e99345601f80d09a1b21446868d151ee137ce2108ca71c6608746f9821ea81f062c7a6540b9bfe502aa06c5e91089502e37c80fb221d3a2637c8e8905c6443a8a7d00919da453aa04cb8125962dfa7a3cf471ada3edaa01d403108d501e42180930566479aa02cca10c1241448895065908e1fac83254038fca17b477c540185e20bb442c53ff9f8215ac88a4fd7807e3f5c4275283a27615347538cd92506035a9fec857108a46cc3d88eb11d954fee7e09216a7eb4fd442253f7a7ee027404690e71dce033a8bbc3f9080245da9fccd01195636ea9fbc0cd01ae02947734fd79d4e00d47eb8fe4a7eb12d480e53f39b623b2a9f8cdb721ce02e48d950a3806a3f5c85153ef8f8214fc89c53ed870e21429f5c0a7236539364218f4f1ed639341749388a7d3210c37c9318a5db3bec1d890a1068a4bb26fecdfd14d14cae6fe8a669bdf37bc9954ca18246210c27c812b109149863529260a0671a9c8194eeb81463baa9bac45326e9494699e9250a3cb17c48f24c9d993a32826bdcd7b10854f5e01a93d6a78b4f1442153c1a782210a9a8c5c726a13a5e3d28e96a3db116c8f6524f8126493a945c4532515475e35791d6a4271184909511b8a3e446a9d1c09d274539763d28e5ca7cf0f646db53e590721f4a9f1c66d109e0d5468b4e038252380a9f0cf7710294f7e3b8880aa08f2e0c5c2904717014f762b58848a7b717b49d653d98ad621229ebcea7007e3cdc42753d59d861f7a9e9cd690fb54f4687e8d6721f53a967528844a79f210425093cd88ae3cda9e5d125113a44829e4c3e722414f1e2b58848a2371ddc30c911a9cd72dcc5b78b8717062e7c73553c589424f0e231910ea04b4b248128850a78313cc24b910e9b27415c8e791110dbe3bda6cacd951b263f929dfce090126410a90dd33524354ef615b884f05723f043d2883905764ecc76c53bb8f4a101c7bb8812a7733fc41f79258a4370ebc3d2840b06fa486c40553b7909213f49dac8490bd2451a9d9c7590b9e1f4a9d7ce8f275d4ec67bb8810a75f3ddc40e93ad90ae3e6c73853ab909216ec9d4c5f1228d4e9e55e90f5157d4e9642b8efb1f820eda66cc0cd19b2035a9d1c2b30786441275ad3851d6a44ea96ac2bb05721f4a734c27b0e260c62823cb7f2596411a735cb9b1cd639a496a53a184d621629cfc2fd10b139ce9ad8fed06320c741778e72a73b004c77e539b873a21629ccd12711a643fa9cbc34f1df94b5678792d5178642e282ec6dd101d3496692905ca72b39ac85c8bc31cd3391c73492af172d4e4e1ea83f4a72309cc18d4f598dba3d629c7c2fb271d46ce8d98844a71f0bcc8c38dcb1b6d4e3642387e5227948ee66e923aa7170df47494d9790a2186c6cb4df98f4a37e29c4cc951b6d4e1e13982b70631367e6cf8da31fbd4e1689c8d752275346687d8d192239410e42184f720853ba68738ee9019d4e0e13d8318a7033a9c06753179086047c98b537f8dda210a821c6ed221d3e264e489c7257a3e24423532d9332029c4cd4e5b9cb64cb26e1ca710aa229ba85ccbc52172370c8215371a6e22daa9bec4991b714dee0cf81bca6f3108c18d5377a6da4dac7739358a6eb3a9c22b884f056e4dce96880cca6e318cc5b4536f8d4a1abc6dc536d859e0bbc18e536b9b6e3b9c16b8318a6d3065c71352c3908648f496151f7823e4a42964d2c923ee2102821cc0120854d9e3da87de9c9706447254f9f8a5e14c47cf8ea29e1f30ac787903aa2371d4c3d5911aa6cb21142b7913aa6c7470c7db536183f608ca9afc77f10a1463e02f88410a3a463a9aecea322753e9e70484971d8e47347d38f6aa6b70a8c9acc2f706354d5e7d7831aa6ab06647d78d0ea6a73a8c2a653518f464d1a9a7c2df1e9d3e9e16d8fa6a69b1e941df880aa6970ddc42853499c1216440d953478eb21afc3e953458e2a0c629a1d32306314d062f485ed108a0f5442b533f9de606cc3d286f510154cf61b9834b075d4cee704859103794ce624a8842a66f21140cb81bca66b366c1d753339d9e4442688cca91a213c7e78f8843247a4874373910ea6630f2c783532f86ee43c272ecff107e21f4a7bcc0371ef1371e7cd8205228d390e42b87af0e02457e3f28ecaa65305dc994816ca56b0bbc18f4d619ac24ad48af52a9945e4aa47215045945e4aa48224e559caa371a76ece551db937c69548df09c934aa47244deda55237b272bca2f1cad37be6f78e5ca0974aa482550b9a56a42e278dca2f1e35410e6b090429b874ad46e14f19a55228bc78c532d945e28da995ca2f147137f66fe8a52a0d30b7c8349322a65334346568dbaa64f1adc793507da0a23a8c83e8844a64b14740d9532385ce0b8c40552e5a5ca0eba990c5d121ea06547d888450f623f3480e531f9c1212840d94e6f8b9221143d88e6ea63b0b646db5303909e186c981531b82da05d463d8cb110b14c66421905722814c5e0499108a62b19bc33883aea62706447a5c2711c954c1e3d19272a3bb3a3c3d88e76a5bb328c8ff4e3590ae1ec48a14eb39a0a34041dd4d119a223aca7f1c51902d93eb6250851d0b2d4c463be911aa25f36d48974dada14240f477d52179bfe119c0b6530b847e1874427517b82a645ea97dcb950c962e4a93bc849023e) (q (ReplayFast.packedGroup 6 0x3b0c3d690571dee15e489585971a7a3eee2f6851f1b7a3ffc7dd87ef0bcd50fea1e8845080e17140d783cb03620f241e6943f1f3238ac0e790051eb63cac8738c971e2e498635b9261109e15e487588410a3a124c2cb4c978b8a3284177812927b6451a7adc1cf200a171435f86ab0d6a213c6488ca11f823d6c09291551cee34447ff4f5b9086125c9f491cf23a221446ff921306ee3d6a802d0091ebe34449c4843099231afc42786bb04e61ad415d86ab24de3adc7e78ebf24da13cc24b8c9526323d7a715c8450b8a3d84a108dc7282312f4a084f99a87e0efc2e283c9079a3a3c8e2884f1f823ffc6889440a87f50f44228407077e17140d783cb03620f241e6943f109e3e6444e8f6d07b63bd47f88e2b1e56439c6488f1721d64984420851d0926165c80285791cfe211a648c845113a3bd405480af0b8a3db47e094411f823fc41ce8efb07363ffc0ab885919220de41d74f9b84e60b441914e2b85761aec1398fc11e920ec42048e2a9f3321142e28e271e823f04a108dc704323ffca208efb0736055c7cc82bb09fa13cc7e74f999e564b72a1fc8450b8a471415d86b71d1e389c7a094211e2e439aa1ec407077e17140d783cb03620f34a1e943f109e471474787b11f323e6c9d986bf0576034a7ccc3bf079a50fc4278f9905764eca7ccc3bf079a1714a1f884f238a4d1c3d88e8f036250f40698407035e0f2c7cc8c9719be39c264bc1b10796101ca1e856b01a603347cc8847192e1ec442b8e8f18d217140d78fc1194607fc10a90f326ca4e242119123229a0c64647815b273d4536204830907654d9642b83c922420c7c1c984090aca3a0264bc7b110ae3a3c634884305c6442463c8f4f193e4e246469029224208541cd88589f330efc3d888570f6e3a3c0d8943d01a60334634943f109e101c2e281af07960f241e6856f1f3239c48ee902d271232941778faf05fa0e748738c97014e4d9429a914d1f2e210c17191089f2f17149d98fad0d62210482b803310b205a40b391489f3315bc1df87b110ae1edc3da81b1287a034c0668c69287e213c2e283cb079a3f0465181d51f321d643e986b10d6e3c5c7e790df09ea13bc82b88511f2e21047438033202e45247ff91e10aae154428f919d2506366c7f98dc92635405e0f38ffe9f2f12847cb92130b2e148c80b83791df2179c44a8174a02f36ac6da8fef202e49b47344f99836250f41df85c5287e213c1e583cd228e4ecc3d8885703fe15bc3db87b501a61ac435b8fcf21be415c42891491ffe446c8f04f978942424c2cb4f9b90ae17a47cd93ad19bf4e247af4fcf90860b8c8ddd10927120c7aa1fcfff287e50f42e283c9079a46ec42184f309ee09cc15b83190ad643ac20488411f5a15bc4238fc11ff239fa8ddd43f0c0a0f341df85c524b650f4a1f91bb0ad63f3a8ddc4f72889496e3a5925a9f9f50fca1e83cd077e06c41e58fff1f9e511427884ff241a17141e491bb0d7a1a943578e7b0e2e1c3c87580cd1082147466f8f9710a23e649d287510c4e4c4466c53a5a88a1af48758841274a1f1c29f94469f33374c66382d5213636e47cc85732291511e873913f21de494a9d2c85106f2147475387db0a9a1ec47e08ea30b3a3e7c42b8fbd1b56428489e83931cfd336642883790a3a3a9c3a886270fb615343d88fc10b3a215c0b685971bfe124c85091331b723bec6c181552279337e2e2837902be211c8f087510fb61ec47e08cdf10ad46eea1f943d079a0efc0d883cb1ffe3f3c20385c507921f4c72e87d9286646ec66c884706f205549d24cd99d1e48342e2856f23c2336416a90e7288e079c0aa902ca88f15bc89e91491b0e381c29f936499b3215c747920d221231e40f78c9f2712452481491211f3232c41cd91ff19b13f3e2e284fd04e60b8c93791091f9e33547cc91912376211c2b791e122913ffe7e085651ffd4216421827305c60c949c49108a88b09cc15b82e3063150fea1f94450aca4002a22d43f287a0efc2e281b1079a51146598fc10aca3cb41bc91df1bfe31ec8429447239a51249378eb724da4f02a24c7d30fb2151c2a084bf0b3e165aa23c2b725b9421665e839b20e64212a22cfc10ad65102a21d26d05c64f02a20c379214150fe20385c5035e0f248a393b51f82211ca18943ea87b50f44278407035e0f242e28ca128423f04094943ea71333ac66e9388a87f4f1c8a393b50be2211c8048e7f285a0de468190a0a87b0efca108ca10b8a0f241e6875902521f6c9da8e8f0f6250b2a1dccb310b1337e2b58565214205d40ac8efaa8431714a0e942119bd50e62bc8596a86f106442b5435a28e3f0411953f19dce4fac069542f8fb23a3ca1753eba1ce4fac9f852dda41a4b7406654338f6220dc3ec543184263e6c42285fb10ad50be42290e71ec150b6423885707f650ae8fe902ca85349b416f82e31da22142a13c3cd077e1f6aa12cff11d3248041dc54239f824c6aa10c2271942171441b9155283a211c2fd82131089507e2508035108150766508227228d506e6ff806700c6210c90f9042a67337fc0339339221d4a3e2de87b70fa935ce05b8d73251e2112a0cc83f0dd2203a9ccd399109d43861ea819521c1505e24f90e4a7270ae49c9541587364e6aa09cfaf063d4d660908d1f1fda0a949ac519b855e441268fc31d06320abc7d75127909e) (ReplayFast.packedGroup 6 0x2b1a8ced02516c137f66fe8a809bdf37bc52750179bfa2a0a7cbd3a7159145369d38acaa6cb40945b14cdfa04a2d92723cdef14993e665b5863716d13ee65c38b6f173e3ee28dcc9c923723e626b0c3bd06a208f41c18efca1730c043914c7da68239fc4235079811a41e29fec8450b7a4ff2927d24f16f22dd45c68b9d18fa31d485c8d61178650247234fdb86ae06441db541199425042995c195012606f272ac6b727653d4635b8f50a5932dbc7dccb83272b493c9ca534584f649b49a2539597364e527e8cfd11fda3ee27e8c2f71fa137a66f488449dbb37f476e92c9108e39546e18a86a59337f48fa8edc9bfb37bc6fe8a4d2592211499591c914ad4b266f78dfd1fea2932812d025109e4b247ed88509dbb2a0476e4c97908211547adc6211fc93e167c288489bdf37bc94dca0b194228227edcfdb25362102715cdd120ad32467f8875725b5503e031940ea7cb1adc9f251bd85c6041a787cf0f207d491637a924525714d2e3f4880e9f9f018c7a653cf908214749e75071908e15bc82b8ef89f3313444234d999b3215329a9d0e926a54b2e5bc8b8b171a2dfc9658b729f1f3e3c7cc8db89d1b0f4c73852158fd61f8c90a4d139a2605ca9d0c61b1ab5345e0ca81baa49f2f0413d8bbea49320dc42b51138aca4452836d06d0b7e444c916818b025208cc828827b2492493c38c871f0e2a3c147858ff11a2e4cd440552599cba4cd2836c12920da21141028fc10465444e924871f0e32493c3ab91131e0a4962889c8450ad641b410281292225427e0df8e2303794926924856b03163b62924d249057241b4927871f0e2a04a413d909f031608cc9d08e8d075e0ecc0ba834b20e23bea746c27b1d1a3f3a84fc1291f82159488a4fcf9f9e0ec29d0c7a5077e202aa0dcfaf22493f3e1d2841f07e94926836924f0252366c92487991f9e213c3368851283604a494e541b84f6503c908818b283605d47848cad03793f3e3cc8d9b031640ba672d255220d49266cd8fc124922144339866d205e213a924cfc10252493c6cd92110366506c2b2816ca0db3f04836515f833a06f2836c71520da04a48af871f0e1a492488a885719ca211c7e79143274244ac927909e9d1b0d541be8e8ca13f08cc0fd909f10894e866cd879304f64cd41d98ff90696470c3bc92e19cfe05d27e7c857025208cc672884703f61ec442253e39ee22142836cce5108e04a438f870d046641b43ff81290e3e49241198ce5108e07ec422911510ae1c643d885bd1a2e1f7a672c8570fca457c38a871f0e1a4924094911519ca0efc15c88571d963edc74783f50f6221142b2879527c609ec1bc834b10a20ecc7a68e0d28364682672c8570fca20443e28ecaa49304a48288fc10465457e8af8fc11db1457e8af9249108a215c927871f0e2a04a467288470bda1f944078811260a3a5c3d08fcf10853396094818b26c1457e924915f025221147e09360a2bf211c8af8fc11db1457e8af924f0e321c7c2e78f050fa5457e42b915f0bda173c68bcff10e3e1c840949435044a1e749978d1710a1457e7e08ed8a493215c3d8924f0e1a1c6438f81292492427c42385f522bd427e42b909f19ca4b8284fc8570f6241b484f8eca99cb414484fc5f12225493e0498843012e210470487210e2a493c8878dff08c6503c42853ed88c64fb28f5d1eb1a5e36e2762c8431c123b12a19c5bd286550f6421910f287a3d127cdc80b1b562042a1cc51d092650e284dc81111ae204a91ac12124694a9695283bd1df93eee04b81b29a7b116c87d4e4796de391c5c48b98a57f4afc424512b907e202a649c0cd1926033aa1fcd83226549864249075222e21140ff926110ad388e711943f2109388ea1f812910913f3e9158ef8a4c320d485550859092062c88a4db190721aec3e94db39b6636c489e4f999d9e4392a21c21510b13b264228ef5113a3d02a10c2bb02420c7a64acc951ebd47ee8e793e923f533d642b8cf507ee40b2a1fc83b287d3cae15b90eaa87b1bc482b543f877e50fc1e685c50fa63f041bc91bea87f15aca1f943d077e17140d781b1079a3cac7b08e8f0fb63f041bc91be9e573cac7e0942101a6036435f86bb109e00dca228ec91082210c9099442a87f50fc42b943d108a101c1df85c5035e0f2c0d883cd1f323f04a1081cf03a6479484290e724c2439c1688dd328423cac06680b7015e029465185c51d7e3f3c87c8c8f04d6213c18f91c50d621a9c76193890f5a3bdc711857920ae44ac2cb8d3d1f75388e4239123041e056c42c52619e56211493088471c4643cc84d5085879606c435f82bb0d76213c8428ec921be1024a219155a42e21427ccd43f10ae50f420383bf0b8a06bc1e581b1079a3e6474791c5109e211487391550d76030c87c5155908a45548738f2b0b8a43e49308f9aa1f30b449c35155908a439c79585c5194245547cdcdd3108e3d7c9c480ef01ce3e6c42186a521f13e660d7943d1c4e31c4a1f8857108a101c1df83cb03620f241e68f99108e40247af8d11195e4e2463f8c9f1e56439c84f8dd301de339442193a1063e1a9487ccef721f14e864218f2b19423f049d086b70d4a213c77b90a11e8a4d2a9d0c323024e4e827ccc8451f3246f46484f998b8a3e646509155825245527ccd0e71ba602dc0528f2b0b8a49847e78ebf04e6213c8e286b10d4e))) (q (q (ReplayFast.packedGroup 6 0x52d4793941d06aa4bf470994669dbf211442380931dbd52ee0498565108a469473384fd119a3f0435d94bb25362104a5c92a526ca2142952c5ed0fca3e9c95287c51df638347ef54b9a34a399ca5c8f7110a152ee4228edf108d52de049884502424a34a5b914d0fca3c1440854a3a41e21641cb94a2a29b15948a68fc110ae52ec0d952fd90ae3bec97e81c1039652d481686b71eee506442754bba34a4a343d28e551016213c6cd920d21423c2405480af07360e7413a885900a605b28a6d14d036552e642b8dc7296952de422932b108d52d642b8efb1e4e4a948508f7706da39dc1ed8dbaa54b3c9ca0cd4191f2f366c850514d8d7623347e087a51cba395490d8273109d4d96033837d02d9337e1a283b09e2739fc7e54e67878206ca80bd0171ccd37f66fe8f12a33b405c7894def9bde299272bcdef14c5391e7238a629c9f393c72b50d3a1a646726f1cde319bd37866f093649ccf399c8a64f139e264532732ce651f2d41268248f96a3cf479c4215489a912211aa41c8d92905518e0559462a8bf00fca2f4cf199e24a926f9ccdb1be5501e1549406a7df15149f74eeb98d23baaa4ed49d109151c6a3888489fe71dc47f954178d66505a762c4911d8952ce2b28848a59f20c496754b19b361e12a47d48f1091527e24e949ea8db51b442254af86ea40f2880d10110854f2e9e58856a83b3e74a0e53b98f4a4ee28ebc4a923ad52b6a358856a9573b9c93f53df8dea4f7a7dcc857108a17c47dc54a994e2059453750158d5e40527dcc7b10b9e50cc3ed8e9d0a7e34ba94fc84f17024a7c7dc51e79fda479aa53c7e11eb9436656b8a5f21b152863f194a0a0a7145421b9052a94b2fd49c78bf6a9470e3c6dd54a18dba2052a4fc6b51d99527627991469b63174c6d8528397164b2c5c04e639cc64a0aa4dc8470fd2460a9f9c8570f624fcc71a5499a1ea3ec48d94d3f83d634faa4bd38f063d525637a8f4ea0bb1f8c82e5485813e521274dc85709563f347578e9aa0d71eb48354e5f9cbe337a9cacb83272937966f28840a55f4d3c85b4c75833a06f2730c6ad1cc139167228c75255e2e72a49c3a310b13dfe6ff8f7ea4f749ec6dc8999096a266a8e5d36f0fb13c6e6528858a1b329e4a254dab9b5236ac7ae4e618dca495a86dd0f5236540964238b0b259241348125295a4da4a5294dcfc100be52047a68d9b036621443d2912aa5bf1e7c96f4e539bfa3c4c8a68adf1dba42f48628e0b1c8e412c729929b1492299453e90491f2e2b6c85d90b521b64d945bc90bf14be29e4730928315ae435c82690d9233a2dd49278b8d1bbe3774859904f216e3c6c7278df11332266c25884b3239537266f88dc8a9231db43bb8dbca91f23348a3517f9b7a3a648bf548d8eb21adc3ef548b879206caa44ce7f291236ea96fc7510eee4b7aa44c4032011521e6918d29226d52160da805f1ed607a47e5516da2da17f2a41c6a526de3b843f58810a9033f0472d547f99c233ac8844fb39f662112a3ece53253551ee88e88c121fd51e66cd880aa54f1d3c95354778b4e451aa35c5bd28d54e3687a8fb1271951d67718f6a9a7f215c0cf81e11a7e39c2a39d12b10a151c62de93b4a8df29e4a258ad6a65b26644cd80b926594b361ff92cca2cf328408f91469c6f17f471b91670bfd450e42b8eaf228551b6794889b1e8151ae3d891c4a287215c7db91430fc61eec6dc53a190a2124c9d054699fda3d3aa33ceb9076e21446cd912aa02b3b84a2c8db8a65b26644cd927b265a40526e4ce4f1b9133d66778cf4a8bf152c01a945e9d93066476454659076212295ac2d32569518e09082ff01423fb418f4dc99bba3c6c6e490b2a8c34af46f8545fa60621029a7ce4f1e35517665084fd22294aa624d88412552214403084971c125174092934ea8bb214442080611f823d34a2dc56510913a3642b83fb1d1951663f18810a8af29c40ac8a6ea8ab21441c282431efd409685b90d9209e46748598b751bba4092763d0d9233a2dd46ef545180be5142812cb8d1bbd511609094449c7f21047208e3f001a003c42c4ddf9bbe2e248129395973e4e528d7c845235e36e29cacc7527294aa695482e302423b1aa29cdd51b7551460c4816c9e1f3c3c808544f86fa43c2a26d0db26c94e2e138938aa59329c48f08a6ea047213c5bf90232591411e35c866d0e454b265c392c8a73f0bfc9cf512b8dd244aa99ec2712679512e7309282a74b436c86c9365274941066d190fc9f4f20cc3f2909aa5533f049548125222a1e8c954812509362104465849f091a3e9c42b90411db62114a258847208e17a42b78db91f9a1edc80e544b90ae4aa409281ff04653e9e9548125093e1234419909b0fca1f8c4238db91ba23e9a954cfc10f46212441d849b10824aa499181211d8d327606f8c9ca89340b41e88dbaa39b43648ce5447913e4482880d1011ed5336673f8fcaa203223488053119cfe36ec1b68170a74b467492751b9a372271a734d04d21a22c2c85991f51b9342dc8274ff383164cd275acea31d6941060c592a99b361dfc72dc05f02d9411e3f586dd101936c63ab8db0a04b4094823529ba536396a9d3d3a725364aa2822d29b2089393e94d8e4e9bb740946ed4ddfa04a377a78cd29b1e31382e8128e0aa09f4e9c8274edd9dba4e9c8204e51a74e3b747285283a74e) (ReplayFast.packedGroup 6 0x3b8a85cc8491f8215947b84d098b9e3f0493b4d0b9a16342473b4ec9908a029476454b78b764ed2771cee3296e15ac85c54b79092047ca5b4f0f9e1e215aa5bcfc122293b8e77191e90ad652da686c8511a1a0dc40b84ee39dc63f0463a856b0b7217a42b2934d1b36396c42093b7012647dc8b3929b251a4ed427b8f71037a06cc984816d02ea21443d28fb51cf207b4a4d8cad25ca3e9c3f58ea304f6215c9749467038a3fc41aa83ef2276213c98180d3095e3d5a974d0f50fca3ddc42b902d25d23bec74783b7224a40741f5947f1c0e034a9dbcee3276e047c948534d98ea3b8c2f485b90126459c946934d036531d67e08849023e445274dc37d046a4c161a68efc9dc73b8c7e0856b1092047c88a4fd5823e08ca771c093108e3b8c7ea88449dc7211c77193051f823a6c63a91e928ba3f748568f05288e0aec73d86b7022a047442783591a2a00fc75e814d1f7231c481b8375075e0edc65e939aa06f40dc1349006a88f06f478281b30b7a31d472e94330fb23a3ca238375075e400c0f081eb062239c2a23c8571d7a40dc1889446a8bb15948f44e9b8b821aec74d945d0db21ba437288511ee2498442b945b03fe047c1195261a8664c84709545d8b82517463a92611ee206cc0de88511e0a42ac7d288572546213c8238301288e0dd41e78d3f2005511e42b8efb288e343a930c5c10aca3a6e4249075222e3a6c93053059dc6211c98281211d163f0463a8357259e49b437686e918f23d3ca03910910a2016c06980cd01ba3ae463494a29d170f0474552cfa5124b3c7e0884918ea0d5c76981b328ea519c42b85f1291d51d694d8c7506ae3af46dd884f1ee2214433684f728ea42a46cd83b71a0a1adca2f814c9da73f0474587a5269a3b4c6cd8f4b10a14c5e01780cca59f4b3c0c8811f046607f463a835724da1bb43748c791e9e501c98b885100b6416c0f18eb9005e06e41e094a2a59f47dc9a68e8aa60b3b8c982884909fa062442392cf2756215a967cc7506ae06cca33c7a507823beca3353059dc64c14374885103223dc408f9112a60b047c982934d03653b8e77191e8a1b70d344274e9b83fe50c442b88450f621e847098e9b21b53b8e85c8ee301261adc42794b70b72211c3e587d10f9e0d548af929b259e17c47e0914d22ce1adc42792db10a217c435d86bd0b7203348758ea710824b7c74f83b723c649ac0de4e9f9b360db474f8dbb0fc2375c840514da29a3aaa967c8570d6e213c049914d1f823aaa771d4b71dc642e42dc80930f624b3c78287dea59f211c049929b22be17c4967927923c649ac0de4ee3a172211c42b80931f8215947b8885122be3b8c95194b51b364cfa771c5651f82457c9518f271082017c7719100a02b211c94d81bd03d60784a15514da2be4a6c77d5279a4f2225c8a6529b878206caa5dc1ff046542e685c80931e09499e1d78175069a499c94950b9a96e42e42b285b91caa213ca5d8ca101264a34405871d1b363f043e9827320e552ee9da811f261a024c946880aa17342e4a5b85b929761814049929b202a1c743d28e1b27de43d40da529ba17213dc65085651f82211c94d87a5290a210481a884f1ee21adc9325035908e159494d87a5012640d442b8fc125c20db41ba827319bd4a6e42b90b91942024c94685651caa202c4278d9b25c142e6a5d94b7108e16e485c87b10be240543d2879f2536493474e8d2f1d461c2c9f9524d8f421ec470d853f249a34bc3fe8eaf291e41b4391529b8be215947e085b925361adc4278093206a4bf41b6837504e6337a97ec5651f82520485088411dbe0d347b8816d036a3bf41d788511bfe37d4314876d1cb14a6e70d80930eb240d4951884ea02b17c43d885b928661f6c352853f1a5e405285cd0b901263c1285cd0b90d6e213c94d86ed10ae15947e088471016366c8508edf069a3d2285cd29b0dda215c2b28fc1108e52dc2dc80931cce1e9481a92a3109e1d643ea8e8f296a366c1be8375101e214477d8f770cda42e489054b58aca3f04a4088411e4e3dc44284e6790161f4c6cd91bea53752dc94d87a5108e159442b8fc11cce1adc427809325c240d41b6837504e6337a733c7a510ae15947e085b9012640d4951884f0eb21f547338efb06ea3dc4a4088511e4e2102733ce8f1f82159442b87a5012640d4951884f1cce366c1be88510dd219b439190a9060244048a581e30369399e2b28fc1290221047938f7110a14a8e951836d06ea09cc66f52a3a1423b7c1a68273075d3b7e1c98e80a537159442394b72536024c72a884f0b72496c42b8fc10e2204849708d9b06da0df41ba881510a23b7c951884104e64b7c66f8dcd1b7a36d438c8fbca5c33f0442390a107263d241a692e0a53752dc2dc8fc10fa6324442886e9237e366c40552a380be4a8c7e5514d9fe21d648a683b8a7c318a472c4edfa4b63b7c9f093e29dbf213c42b8efb1dbe4284453836d19bd4f866e691fd29224f8276fc84f10ae3bec13983b0a4f33fc43ac83b1229b09cc4274cdf9df6337c6dd54bba97652dc2f485b90126459c946914d0fca3c144084f6b9ed649e47a74c918eb2324442754bba656211aa5bcfc10aca2334a5b94bb01263b7c94d8e671ee22142733c8410126399c7d387a50365399e4228093234a399c42b8efb296a1adc3e7884f06aa519aa5ac8571df6)) (q (ReplayFast.packedGroup 6 0x3c3e7878e6ca02340447364e399c7239b2768c3b11da20eba890c36d1d01334e669949f84e2214264dc7e50bda3b2a990cd9b29224cd40ba8dcd069a4a4a768c3751df54d2e3b6934aa853214437a8d96a67f3694a4850b9a172024c0d94f59855e4e3a7c6c83b242142e685c8fc11f1942e609090b910763d641f983c30f4a34248e38851267e1dfc79294291da20c7c3778093221206f441d93211936380299fcd091eb20fcc8e38851217220ec1f883c107d21e9499f8e09011e027c0d58841293e114c96f91211d0a211c66983191ce649b407c8fed10ae20547898dd129421f846eb8db920a636f2669c27b04e647bc98186bf109d448668491c710a2027c42092df011e20ec6cd877122420c6418d8cd31ce60ee407c8fed10ae470c7e582fb1a223d042f88e34a67f34247ac83f310761e9499f92b5063249b440552b5837a4cfc6848f5907e6471c42890b910760f0c1e083e90f4a09ec13991ef109e1afc22d91b121f6210430b805f26423f2c42b92b5195a3bea99fcd091eb20fcc8e3885121720fc43b891211f824cd26facfb11be944866cd827b04e647bc42786bf2606520442052b5837a4ad48908c9b267e4422841cfaf210542e641d8f5907e60f0c3d28d0901260484069927510a242e4684877f1e4a4c8c8dd50b99a123d641f981210126034c1e192c51d7e47bc13c826b04f606f485c884f24ea21442e780cd18d23a9c41d83f107820fa43d28deb1d0a211c0ca90ad108a3f547ec83a7256a3ec43d894a11d424f527ecc093037a211c0ca884f1a12048493a88510b9e396c0b68175108237fc7ec90150c364c0c8768d79293243f43588d729fab34240908ebf04f209ac41d81850756216495a80ad293137ae87a8d09024249d442885cf1b361dc43b687771f8252040b68175076e21040298cad1df632cc981901f10ae1f2c7d88de8a56b342442b9121256a37aa742c3c30f4a34249918e85063e1f947004f599eb23f047c64f5981263d62995ce8f103a40b27accf59024a4cac2e8883b1faa33f46cd87a5037a4d1c427827306da225c1be885128661ad49908857296e211c8af856b19bd52de41d85d1268e213c65094b728e23dd442291a519bd50ce41d85d1268e213c3e987d90eae3a3ca5b884722be065466f88452866215a900c83b1f4e47c442b92011d313d667ea932b0ba220ec6cd87a51a124d1c4279323270d4cae41d8fd51b361e94049812126564c8c405816b06fa3bc47a7532b9faa33f4049836d0b9e1e9441d837d10a234240908d9b037a43d499588452172213c8e293b328d60aec42b80d3019a4b1495a935928c631a4647932304d60e9c9dd91dd1f3a3d6442390ad28853d66422883b101647c47ac86f51c0e3f1c89d884125be3a8a85ccd090242024c9068273270e0adc64c90b8a657024c0de8d0902421e948d2932b033236ec4238fa72776215c9ac8efb07b64f2c73b830d25f140c66938d5aa24349b418488151eee44827eac7a51f823e3441d8fd520624d1c2b591bf0aca213c3e987db04e63d247478ff919f24d940b688511ff6049407b8fd1296f32847d3909b283a52dc7bb933720593fee1398f4919f24d944288ff90d561ad47c6883b0f4a3fec7e8ce81108d3fee6848fa72136215c3f58ffb1fa152b66da8fd89fab34247e08f8d10761e9404981210ad646fc2e785651faa1f4c3ed94ad1cb6214415d884125be034c0668ea718d231d4423915f20b6213c1398f49214200f418d8ff919f2329498880532945416e7e08f8d10821e947ea88510c3621043d287d305763e347ea88510242024c84d905b108a496c840876d1f3636d494a9345223d416e995884698eb3f046848f8d0aca396c42092df0576048441d8fa723e2426c42b87eb18ea213c13992c51fa131d668482bb02424ad404980cd1d4e3f047c685651cb621042e791bf1d86186c6e5935904f609cc87e8da31b7a420428a88451a4e52ac6ff93fb05b63d3aa29d45323c152b66848121012648d48018189109e05b49d9805300b20aec06980cd18d2052c1d783b704d632cc80f8859108a518ca564fd59a12048416f900d270e49de9d9884ea1730b6c75f53219f4e52849908846a48729246f74d8b908a362c9214d0990723422771c36f07fe10427c2c849119a3e129f3c19927cd342604981b31a12174c35d8ee3213a3f041bc91be9a1334247e08ee306f246fa987c845261e36f297fc09325fe4832684c1211a12024c77190b91f823ce493b8fd50c0e15ac1bc8c7505761adc82d80d320de213c018803d28823c9c42b93eb18fe499c0ba81bd258a38b29f5c09305aa0ba497f88450f624fac87a942703713c9e1bc839b263531d677180931a12426285ccd0901263b8c42490b910a23f042b2856b06f2396c4208c751e4e0aec35b884f288231fc93388451a5e211ca53841107f63a7442b54a786f21e941df83c90fb63b7c8414d2f9dc6024c42485651e4e0aec35b884f0ad63f04a208c7518fe499c422871d28e1499e8d280cd1c1e522c906803d0152528a63fc053020e31fc7df4f27909215947718fc106f2396c420856b217221446848093213a3c9c13992669d3b21142f887b125be3a74697852b1d463cfca5353b7909213dc8a3534d8576211492d88170fd21fac6de908126de15fc7538dcb2276494c06a4c7585c6) (ReplayFast.packedGroup 6 0x4a3480682bb1f82396c84a9365108221443bb8d41082233b47a888451f72496c1fd88471e6645c27a8d387019a3d4497b933504a24412676d17719da43cc8844d4190a2366c8509387107617143d188111a8221147dc925b29224c840b68dcd0ae209ec4538dff1df6165c77e8ec51c1d35063b682bb270e366c41d85c50f4635047108e9920e63d446e9936f1d8a3c6a806cd9b2172171470e8fc1237d3d4606692f7049e4412770c83b28d215ac85c85c50f463b8415d8f51201a09cc16d82d310a249fc422925b1f824c827a8cee1057620eca34856b1ea2366c85c85c5277a1e8c7e090a126ca21443bb876d20424bfc174880305aa21147dc925b073a0e6c6de816d264237340298059114e478c77e824f01aa3bac42c80a1015636da810d3bd28d215ac41d8ee11f824d94428876d0eee366c72d88412172425485086a5057649b42e287a3102240847108ff11d323cec6e6920d108a3ee475185711df644dc2cb816d1dfa348c6ff8e0f8c5250fc9b7520da0e609d41348ff1019a4834707824f015220ec85c926d0f4620447bb816d1dae06fc77e931b01f64c1c0e5902ca04320ec85c926d0f464ef4a3492350ad63b847e0936510a21db43bb8d9b1cb6210484a90a10d5e0aec2e287c71a8221147dc925b1d460e746de908102da05d42b88ea700a601642cb80d5204210ec89688469a831f1c15d85c50f460334753854d1a82165c24994831dae211a770cd9b2172171470e8fc1237d3c6e2be8596a46b48d4a344f51907642e43d193b305763d428e5d28d1d0551a685c87a31076213ca3491cb05764eca8e5c83b21724ef43d18e552766471c353932310a24e0c9d08f719e9e1bd4741c80b102e0de474184109ecb3d948015469a1721e8c41d884f1ea20aec9d94f519076366c85c87a30b8a47147a88e550eb2471c42887770eda3f0472d909510824f3c30d84570a9a36947519491108a350c88580d31bfe029405a94689ea33d446cd90030312034c066816d18d200ec0298f711eca472c18f831904d63c6a8e5c83b21721e8c72a4f65831232cc1db8347069e45ea7b8cd9b03123dc442880d3277a06fc64c80cd007631a485c87a3107617148e28f6505b60b8c1698fed24fe3afc84d8cdd015621141358f77263640a27b2c7a3107639527a8d0b90f4620ec2e28f511eca1dc442882df04e20c626d8cdb10eae0c6415d87d2a52b15cc94a91caa60f211c2f693070fca49b4770901b221132be936840d10154e8602f901927414a563db85731b714e8685c8dff00be463c9d08840a4b3017c4208dff251a48da820c74920814cfe2a68d419a824cfa9ded3bd24b24a54657884f056e3aa2657d1e921721e8c7c68caf05764eca94ad259277a4a5442782b704e60c6294ad0b910923e343d18caf05764eca657cfc12172171492c8f8d277a388c3d1831904f6471c428909b195e35a440592950dea3f1c7a794ad1e6935a685c87a31b361db472d816d1bfe3cd2657d0b91c461e8c7c693bd238e214484d8f7724b20c6413c827b063e32ec2e291c5035e034c82c8ca518d23a9c6578d9b10164a5437a8fc71e9e21049d9918f1ad24e82657ce8f02ea05b498d805310b232bc65991dd1c4d496685c8f8d0f4649649489322a4b30b7c428926d277a42e43d188490b8a20ec83493231b363f04a40884124b2518c427827322fa3b049908ff1212a4dd43ed8da50a99518e85c88490b8a20ec3d19069264649b47118f9b1f8249646cd816d1bfe520416f88511e6a518a92cc2bb0626496279ac84121724aa435f8f352322424aa31d0b90f46212441d85c5238a3a3c9918d9b277a49b471188111f8205b402c8f7720d20b7c42882db05a6034c82c927f18d2211479c87b510ae5244a318dcd1e120c24135931b1ce145f60c4917ca77b42e471187a310724a349de880b1b364c3442485c5214e3f04a40816d02ea3dc4420805300b221448eb8e55109e3d247c186bb1cb9528e6b88db89f0742e4711928d0f4620e44058d9b214248346599021108e055482c8f830062327c42c94a3197a5282853cfc1214d3e0e6598839251a42e471187a310223ddc0d7920d2042211c7c1815525ba32f490794a199f2486a810c8390f46204498387eb2872215c9b78db907361f643db90209a131e947bb909b27762144890c2712669369e8858da71a8652428dbc36d2331356e42788510c36115c98193d11ab54d4e3b6877726a54b2e42792cb1c8a2dfc5ba924f170e46dc5cf902299e733cc89050b9a1723424a50942111aa51144275421a842024c0d94e2f909e210422b88510c36033493f910501a638bc0579163008e0112a10d0b9080e508485c82e31d0a0de420854219f823b62742c1211d0a215c41b90b9077e0f2c3d294a11a120b8ca1082bb06324034937827b04e6214442780930d4e51ac42280cd24fe3a9c6e9947f19d646f46ff85cf0fb61eb402f86f51082365c91e91b529213a1609094a11a1242e4171942107963ebc15d926f25893ce641b946aa943528442481251e723a12a50c5651d093e3e6dc84991f1d3f167e288469d0b3a14424812524213a1674281211076342485c82e306320adc2e790b9109e1d6484e8093036539ce20881eb02e9527e13991ef04f64c0ca4f4e8584e2214413d90b904e647bc981884106f25202736c61d2335))))) (q (q (q (ReplayFast.packedGroup 6 0x525435d92daa04f423c7cd9026a5b7525427e90b9255220fc96d835506860d2c2b2884f08b6463c25f8fc11e1a3ab48b3948f239650d49b28851282e446c8238eb119b2211c80788451db64a5c87188571f7e46047574eada172525496d8355109e116c7e08f0d09fa4aa425f8565231e3e747568597255e16644238f6710893c3685c87ab292a13f495492db06aa213c22d84bf0aca0d5c7f8883f1e1a459ca4a84fd217220fca4787ab2552213c22d918f286a32ac2a6907d250e472c9b288510eda3cb44074cab8b2642e2786d0b906aa213c8c7834b06ae3fc47ce8ead0a9a168c42280b724c63c3477a8195108d3ab67ce834b06863ab442385e90bda4d044228d13016e3c346558f60a5b73f042b281210ad64b6c1bc83af1cb6527c42052dba5b648d4427949521724aa422d918f107e472c4058d9b02d93d9e05b8f66a5b71e8c85c5235a92a15ac91a835525b621448958d9b205d52567e0949505c6334c0909235238e21443bf90b90f46024ca22884f10764ecc15d86a727064e847118f70a38f048485c85c50ad6525499791c71fe24162669c83b2172170c7e08565292a0efca4a837919a6048417182b9063209ec93a8851063e51144279465217210447e68ff106ae3eac4208ffd1c9a4f3c22b861b1c123d3c2a690fd1bfe369a7e6d4950ad60de417184111eee3f34669812105720c641358279063e519485c83b7082e215c762945110824d441fa84a1092612a47048e8f18f2461c88493171f863274a494ec5a92a15ac1bc82e30822048415c831f076e105c42b8f7719a60c6413d927510a2511442794652172446c7268e091d8a1d6470c8841279e186ca4f84a908ae3d3c9e887cb230e15346ff93a11f86442c3b6907a9c33017c0b64e4da172396c04991ed01a64f3c8c78cdd1c993f363d190b89ffb21444278ff11f56210430d930308ae4f449d0816c99a71594a4a812105c60ae418c83791cb6334c4205465a92a423e1bc90b91f824252a4ac565292a048491a5495a172170ca4a8ff106aa0d5c1a1834b0242416493a908f255e3f04a328ffd1f9a21127fed0b910a2213c73f8ffd279e024c09080d31c32029466c91e71fda016466183c31c5d423e41d8847024252541aa884f2172170c7f89059211e024c93a885122360d2c1a183571e26426c7d391f11eee1fac70a88451d4615347e08fe29c2b215c0908355109e42e42e18ff120b2423c049927510a2446c1a5834306ae3f047f1854d1d463854764935904f60eb41d48e5b279621047d7861b2872373c9e88db89fc7423c85c8591231e3f8c9948d9b075a06fc65783189e271e8c85c54658c2251927e6c34306963ab485c8355109e048493a885122360d5c7f88fcd1082115c30d854d1d461db478984931f9637fc6ad9345225e203a7e5ce7f1f953f361a5834300be3362789c343069642e41aa884f231e3362756d0b90a3a3ab478952af86aa213c85c845b2552463c1a583431e25344e1a59199205a0db468950d5a1ae4354574904f1fea4aba807d00f1f9952562b29494a0b30aec15c8e1ca92b20ec090923524ea214485c87a3213652547e08121246a0ae482c8ea7012615ac93a885121721e8c9a18ee104f609e413591ef109e32949918d9b1cb64254420861b26064f44358922f1a4d329685c8121246a49d4428884f22360ae482c809301a631a4753831f194a3b049c48dcf07864e8c87083f50c3a3a3c9e890fb1d4a211c653885902a23ff442093cf0a3a3d3c6ff8d2790a2349c8188db911ae50fa752c8450bd21fa47524ec19d8242e2870c3c307ea43840df54958ad63f0485c87a301265252760c1072212017c9e75495a1724aa4090923524ea214415c8ee1109e116c8c7816d1b36202c9919494a6874cd49a1518b86e6462a813d0b90a2614748134ee182423b8476050278a3e42544208dbd06ea017c6eb8cd89ecf4d047b34e6189523982741c16d06ea3c4a8e5c093251936c67bb900aa2df3a9c9fb4ca780a603940834cbb863e0c6465d8ca710b1358e8868d6322dd4d4685c8597012645f687a81bea01f1fac8074c9b90ae0c7c1798c9a9ad313dc391547ba8f6213aa0bc6ef282d404e8098846a46b024c9ded3bd1f8244529ded3bd21721e8c2e2883b246a35a48be9351109e36c475b8e1d1fe242e441d87a323963a0c81382730632364444b837906ea0df41d888510dea4804a3f8fc49b233f047a44db1907609cc6d8517d9ad242e491a85c51b363f0475b91bf1c3935a641d90b90f464c8c91a883b217235a49a8884f0f46366c95485c522fa36444288fc1290242548df88410b2e1f6c229933ea2fb42e42e28e1d1f8246fa6b4cd9b1ad2213c8be883b21721e8c8344d69a172171441d81891ad24f8a91ad23528d220ec85c85c5277a1e8c80682bb1fce3f04770880b102e3a0c175840f25fe0ba4a2282d510a2396c84a88450d5e210496f856b269a1f1c79d8fbd1b6a360c751936f252a521c2cb534d90763a0c405840f2142214496f88450fb61ec442b839302da05d46ff934d108e3a040aa834d1dfa4f84768534d908a20ec40b85e90fd23a8c9a6500da46a51a441d90b90b8a4ef43d18e1d1fe23f043ab8ee110163a0c2078273075d3b86936928d270d4c361088856a46b51a491a856b1b3620ec85c85c5277a1e8c9868ee1270e) (q (ReplayFast.packedGroup 6 0x492c423502b825208ca91dcf9d1f5e215c2f88fb10bda48ec8158f5ea8770efc91188432876215c65e948f0be23e747d883e91c4e17b442383c10f4a3acc42886f5254e426c4058f771b36402473f8d111a023f041db4eb3a876215c65e948f1f623e742f883e91c4e3d841e183c104e23acc42b948f0be2211405a914e9d670fa465e943b10ae523c2f88f9d1f65453e42b948f0bda211c7ce8db7229e39fc7e08eb2a9130654a44543b997a50ec7e083c30782523c2b2856b1f3a17c42f4884727763e8c1e8942aa7770efc1e093bb1a12366c1a18e80a8770f041e183bf197a21141ea943b2446210c3d2948f1f0a3e747d8882123ca3d847da909b200a0ae493686ed10a2106c9ad543b997a50ec7ce948ea2433f0484d881310a21e6c890543b908a0f541df922310861e94a1d8e711eee3ed484d82b924da1bb4428935b84e20c8aa1dc3c1078621141ea93551ec20bbc8735355832e4d5265ec60b0c0a3f042b283bf2446210c27b8cbd10ae13cc15c8ca107860f043d291cb10163ed47cd8d9b0f363ddc817941b109e50ec42893fb0eee4d6c13d827928e64f241ce8efb1dbe3734423816d21d252443f5927d1b82382404b91351082130c7619302a4fb3a3c1ea8de9108a176c93e9308a7934f241db547390ae506c15c8ca107860bbc7d782ff05ee41e4a398eaf076e0f9c98d8e769d5f0e7442c816d18f605d29adcd9b28360ae418c935b06364dcc0ba933502da0ecc6708faf05fe3abc6598c8d20f251cc42c543ba8360ae496382711e9a0234a39831b02ea0ecc02a805d05fe50ea65ecca1253a32f4893884707823f042b58f4d289e21cc1a18e80997b0efc65e87e110a2488c42187a51e4a1bd44059127108e3f041df922310861e9495387771b3613cc15c8ca1078240bc7408175242e213c6eb8ff902a2056c8f6949104d609e46fa86051cde382404b91b49cdf034c0de901f1cdd3ace1be8eb2a5a32104421923d1b724bc489a51cba446210c37a91cb10a13fa67f4803f25a132f61df87a51f6a426c8e58850a24f0efc3d292291f4e21448e5c27123954756421846323a94d9e35886a72585370642788570b9e37047388faf1b963ecc76193669b83173c2b18dff109e210c7ce941d291e033406984ef18d2328c42c8dc100a2210498186b1224d3a4e1ab8e92a10f1bcc84351cba446210c65082b9257151ee4278f9128f551ce05180d2a5b7506c42c827926f20eca953d223108620f49ef541b84d60e6c1d9528396f24a0a7d1c84710ae39fc8fe8fa31df6506a99cc063108213cc99c52c785723ebc9639376995f1e9465753f9a7f23d826c7c7a71b1e4a9a8b3c26b203d49de15d82b9056e49daa4acea709760332851cec3214545f62b790278f46165a63ec3d718f9488e85c85c324454ef685c85c324471594911809302424ef2911cfc10aca488c813917d292a20fc8b3809325b615aca39805300b2472c1d783b7197a0ae406680d318d2323c42c8cb302e9323e85c8c8f2446409c8be856b292a51cc029805923960edc1d78cbd0126019c41f916725b64a3484a805f108209ec15c80d32516396473c8dc5015a15a480c884f25123f242b8852b22753f267e48f9f1b3244fa80cd0b92032463c2c6935c9cb3407c65981749cf321446ff8e790c4e39627e4c06710a252446de8fc91b6a205a7cfc06710a214cc7cf94911f9145f62b29495244651cc0b64c8f9f8215946478845292a20fc81391672446024c96d856b28e6014c02c91cb075e0edc65e917d203e32cc0ba517d8572034a647cfc10aca5254911947302d93abe0b081572331409e09085651f8215aca4a90272396017c4208eaf0bd2211c85c922328e617c442b8093076e323c7d68edf078245f2647c56b292a409c8e5922301263abc15c94730be2215c96d80cd191e034a8e5d0b900be210428e806723962142647c09318d2014c6478c9f015602847f69108a04f15948134c8f875e0edc6479414a04f3f04a4a922328e605b2757c5651f823abaa39cd9b06fa0de4a394eaf8242488c0499495107e3abc423928d204e486c7f8835506ae213c9758067246e39e492c52eb86960d0c9759310a43715aca4a92231d5e024c946884525b60ae406980af0152486c0298e61196e213a7b5c8410926165c69a910ca4373abc42388450572158c90d83d71d05486ea4a92230126211c946884525b6034c05a80cd1d4e20fc2b583f524363daca468273109d523613d8f9d0d6e1d64129948d1ad243fc69c88231ada368c8b64eafa1720ae4a4a856b1d5e017c033884110a214749ed91cb9fe20d541ab884f223648da9edd341107e0fd49ed921a9d5f17b49a0922301264b6c42282b9019a3a9c7ce9495107e15ac7578ff106ae0d2c8e5908f0a9a344c7728f7d205a33d49d84d13908a389c0cb8d12a11f423ca3c81731a2632b46548e269d5f4d0441f83f524364f6e41f831127b6101c6844cb7907e09cc1d7933506f2202a730d0b900be210402c8067108e3e740499495107e15ac80c92591cc2124c6cd9335076e32f442c8151073a32dc1d188571f623abc804905f1c4d488e3d190b8a2173ddc831880e9d6b1fa43f58eb4a46f213c6ff806700be214442086e90cda115c30d92370a9a442c87e876d1a86488a8c7c06710a21db492c5019a172017c80c918ea5b7) (ReplayFast.packedGroup 6 0x468c8cf91529b4b4aa470487a5036e43d43cf8847092a210424c848926fa39646fd8e1702e636bc8f085551cea40f442791a30faa369422d919f0a9a462c428502b9f8240aa8d4c7a52351404e2bd9012a47739549d982bb21bd4ef69de884325763aec6c5923a9b3341e47795263a4c63bd27cfce0901a644eea1d908aa1074dec9459083108946a615d91a899e30fcc73e5223a446212408f8fc1222949f65ba927c99cb33944284d09813a34226c7c5251b1d45f62e2917ca93b527442451b99aa246e26c5cf77102143de91188430dda43da6cbc857108a211c2fa821c9c63214442086291c6139a6a308e689d5f0e6c75750a3a146214275aceb510894a76049929c99cb0b3c6724d0989ee342272cc05f1cb13ae675c8d96a84b1d5ca124d939b26210aa24d44910ad3c562e28f14a7534ea4424530586ea4c12920c2b9248137de6fb8856a93b1744a4e50598b8a4162820d041109d36266c48d8a99df33bc6784fc98aca2122a4acca12929462e1a7918a9c3b171470e53b985764ee2821d223208546e66aa91b8a5133fd492150978252425aa29c16528a540662b591e89b8b04a413682b7257139e685c88431f7606cc4208e0927da443a81cd039108d375601880af019d33de65082bb097a0332811d277019946e68dc92031085435682881ff20c94aa624b92a91085436672790d921a95156a2a8850a1630f047d051c3a38642c2a54c56b109137764248205222d377e585904d239a2dd493e8b9f1c8a211c42b8f1120223c3c81f8ddf1bba42cc82790b714e229bca5494570aa6155c811827319be3b4467b8dd4a1cb09cc138884f21ca21429c8c2b52721514e0ac94529cb337fc031933310a14a2e0ca920a992b326464a5095896a44da7bfcf7b1e8a3dfa946cfaf277539be0628e6ea5e31b7c4208ecf247a4bc29d4c5bd2751494e64c9252991f46cc42b518d8d7e46329afc27b04e24d7ca145033909e40cc9684e6f813a02340649356a24f1ebc35387d4a6e33f846de4d819b02361c765525fa4be27226cbc3b1076e09ec6cd8d969bab2c2c82691cd16ea377c6ee90b3209e42dc5378e45075e4a4c6ea834d26e132ce7aa85d9228d338e6748ce3063d4c2635286af25854fb69f68dc09d2f382474b4dc19bfe11840b652039392480c4e3537b811a4dea9d2c7a10de6204292bc6b124ad51ee761947a99cb0bb467382f119c9448e4238195224551be37a8777101551663709458a6e34dc4812545580c65152a30ce4928fa292452f8a791e4247d49a79461108d430e85a90c31616435c8fa946ea72b2ddc5b78b8b272939a67238e4928fa292452f8a7f202e2b7c85e8e6515b642ec8608e5f28962b5c86b90c31cd24e9293ecb89170e50245b74f7399423dcaa52cf11294a215a71bc7f11df134de69b8d870bb238da925cf9d013a41e48bb924aa53b210c704809725394dfe911937ea1d300d40a650a3807e213c01a88410c363f8489991a31b0a428a8efc2050252477a9e4c357272551ce16c82d1295537de1778df6a6b743d40dd5371909e2dfc9b88e6aa00b3eec42051e584e60adc7f453cd9c12025c9e688409a133284046941e9f473614899507da0fa210a8d6d20b108144764238d571a4a50f268cc84f1086214435886f10c2e44448998d19223a130426391aca7770c8c443831c9f1f354c6a89338a6770df41379143875e0d341a28e809ed3357c7b453398eb24e12694cd291a6644d29c2cec3234d3b1e0288840a6ef09c49bb50d19bba4344763541f9dce4d5a98acf49266a0de4405507da0fa210c98a943c9923018c7a6549d8bda52729bec48926f9399e3e98e6719223bc283ec49928794c562449333a666210a6e4c7d320e747bc83952cda59a211a7c4d0f50ade06da94fce4928fa395c53e904915b642ec85a944d1492297c53c944b15ae435c82691cd16ea37f456f90bd2196397c76e90cd1c162de485f92831c8a4a7c6ef8f891b914cce82b9332a95f52bc1ba8efd109e4c5430e86bf21f5497e92f89c69d1b0b6416888571f5e3a346db4cf3869633cc8cc50099b360de48054c7d98fa211288ccca10252523a734d04d1cd22c34a30934ea60339fc7fb53c390861bd49e1510390a20c846739107220637fc7c093012231392e64c81b6a7170d5c9c552f1a5e23deaa1dc83b2875491e6ff88432816443c9238322a627214437a910ea53b2104909910e997b35c49cc5355908a215c9aa8f609f6b210c3798499221d3c7642186e11e3950eea1d812905721e941df9223108615ac759880b1b363e6c7da8cbd28760f0494e93131c963f6c0c38357205e214413582790466213c79287771f3a402490a900320fa211468885b9242e053488792e7283e38249c281bc9d6749b437686f51d654a763d283bf2446210ca1d856b1f8208cc804929d0c0e233465e880b1f6a366c90a902f109e47b499c88510eee4fec83e910f25ce38248a1826b04f24e1499d91bf0a994e1611988430f4a43d49c292d31f1e2104837914f819a00b498d51439b364cd47f8854d02ea4cec92accad25c94ce63d283bf2446210c4058d9b287615ac1199009108a32f41388f4d25c60ecc6ff907f2672210465c92e71c12128c83780cd01a631a492a839b197e0e848a1831aa013438c90c909b24da1bb4759d0dd10a132f6307943aa497))) (q (ReplayFast.packedGroup 6 0xde40b64e899cc2447495484f31eb23a240948eb6a23b17447e083790f46372272cce61244649b4a05910f0abe05b28aad2231cc249b416e91552269397690b8e609f2300ec13c93729977328c98d8cbb04d6477e16c8ebea12f398415c9096a1ab20ec3e9507d8c1a3f0483e8ff106f21594307861121aa477c7c88e5d25013e46730860d101236d43e951df9cc2477c6da922306f2181c8ef88051f22211c72c82bb0c22183c2b2907d1fe218347e093d3223a214497188411dc6510478f4ee38252437a88ece6124463b3c9fd911c9f2341f486a86110c1a3f0472c91df24da3e44a1d90ff1dc646628efd0d50c1e15941bc8fc12502477c4238e590c2241f43068fc128763e428efd2231cc23964308860f0aca0de483e8ff10c1a3f048ef943b27a605b46ff910f2222357c82b51dfa1aa183c2b283791f824a0691192809cb3488c86a860f0aca0de47e087a510124a060d9816d1c124a0286ac7a324461844307856506f241f47f8860d1f8243541a5834d02da1f4c9e9884f1bfe45ac35888471cb2474286acfff2446435442b86110c1e1594303837920fa3fc43068fc123be503c3e993d30fb61eb47c88847227a514c1a2884f02521ac491d91cf10a13e467f8916aa27b211c3f29223227a35eca20cdff02d9503e9118e610c1e15941bc8fc102da37fc6da910ea3bf435442b856b0c22183c2b2860706f241f43068fc123be0d0c73f8e591db63984423907d06aa213c250884121aa18442b485630c1e159430383791fe23f040b6940f1bfe2144a208f91057204a48fe9157273235948718f14a883488c8a2880522213b6e0b281592331396673088470942210425384911cb205b28efce6109422104253849125523fc49e98ef723be39fc76d51df9cc23fc43ed87b1108a1f4c15d93d31ff204a48b591df1ec6211c658827904d6415c3f8901f02c6451276dce61108e4f4c3ed8db920ae1eb43f89453228943569118e610ad6183c2b2837920fa3f0486a82bb1db6213c4539441069a0d140b68dff26f24dfc35286af25b2443c90f8850a5b3488c6c992d8a6f304a49bc8d1a9db7488c730860721aa0aec3078fc102521adc35386b11a363b6c7a190df108a211c4289071239e485477b50d59cc2488c83e8ff106f2183c3088e1d0c1a3f0409482b91a363b6c7a187a31d66211442387df0ade1edc86a8ef70b2e45cc887521f80c6487a8bcd17922ee418c42290e727f23ca28cbd1a1232e50328fec1291a3550368d0940d23f944ee04b8ef2a0fb488c730860f1f8241f489d856b265e0de442893fb0dea443a83ed223107641f48d8884120de18347e080970ad63cc49978379231a21443e99099101234ea8d8d06f0ad63cc48c691b0a0fb3984911907d107641bca1b860f1f8204a468d91130ad63cc4712932f06f209ec13c826b109e214467791ed27f6453c420861b25e244cc7aa8d8525a5453e7b180971946453a83ed2231cc220ec83794370c1e18347e08845025248dc65c8edb108e215c2b585630ad23cc4712932f06f209ec4278851224e4fec83e943d1a3238246c9933301a6123c0e091aca3bf04a468d4cef8d4e4a3aa1bd43719de21148ef924899df15ac6774cb98252346a677cf31057209ec1bc82bb0c1a3f046e491ef04e209cc42893031082025c78254378c2215ac15d8fc11e620de41db831706260ae43068fc11b9247bc68d87a50faa10443d89436a0df1d5c8f78f309c57488c7308e0920f238ac89a4cd799c60b441bc8410a61715bc0dc4c9b9e2e0b4464d513b8ad6398415c913b02523e7c985902b03a638240668c6919ae3f048378cef1e6209e465c841f1a0609ac719885922ca08846cb815b0aca4002985c2b9291933be1bc83b69ac3398491184a11082018c6ff84911ac233bc98593d11dee3b3c7d191109adb50ec0df4d39a4da366c207880aa1ff50ec82a516b8fb604a48b588450f623d0c42b4d699cc2410c0c493eca91b50ec1fa4cb7a4462782730d223108534066808d0507694c462b28848a64f4c9c4275259a0263d0291bc1fb1a3533c615d8cf0a5d7382495480d2a437382406954159482051451f5109a2c23e646dc4fed8aca212264fd29d036536d6094918ea6bb21142df8d88a31f0ae47594da59d1e0f543ea4f598aca2122833d0671eb24eea85cc7a321723eea9bed37d1b493eee3d28fbb1bf24f0c420518ba0ae213c30d947b08a24f428a9d0491cca2a1c6e18a78a8f7130c264947b20ad467e421923d0dea495c81e516b83f6346a81ec8430dea118c9614e7581a2221c06b51afa87606ca7dacdd320f14e9e7d081bb21ea44e2868ca611fea4d3aa20c18b288137f66fe904b28fa37c47278def14fa4124570904514c229e4a258add218e432c72f8e51219a382c85b904f15b2432485a944d16f242fc94190d921a2411485b904f21664e9c7fa8ae899973314665808d24fd4756105811b1a3546ae79491ab1ec1486640890b91086484468d84f320a2486490a91d510824fec90592e71f6a43d48d74d3b90863b649fd93c09a3b3fc41aa87d29a373f0411953d3a7a61f4a70bd02f109e43c422b8ff10a993c766cd837d1de2202a9bed2a91c1206dc87a884710861254420849909124df472c86e10fd637ec78e8e1702e6346c68e8d3b1b5e39d48f08527207a14a4427916b08b6) (q (ReplayFast.packedGroup 6 0x9ac18d8cbf076146360178c71019d3f6e0c38ca1222a0ae41ab948c9a0b398465081871bce445427991e5109e184c1ab8d051fb63ae478e91f910813d66730922325721bd40c3910f1cba366c09491151eb220ec4054f59a4461e8c7dd52b9a0fa061c76c50e58dda3982716d223221d370e1ab8f2ea61743d49854e63a896398c5438dc3216d50d63d287a3244652ec2de8565025250d40fe81fb03fe3f049bd81b3037638b470480971fee21049e18850a97704a47e085e90be2211ca5d88569b1317a42e78d891f121e94a1d925aa8f709cc427827110a209ec704947b0d621e84872547b9cc2488c4278e09012e2104231947b22693bc6730879f28dd4d5e66593569d6f39843d187a509ee32849b693771a1206640db51b39cc246cc75b85d11f823bc495c8f590ad6463427991471f3a447484593b5293a211442b8175237e3c247b68ca8a1173adc77886bf109e4ae42b5918d1eb23f048a18846a23b3adc7e08ef125723d642b586bf109e463488e9143108d4476730922325723d6488e85d11f823bc42b586bf109e422c75b918d0d6a1aac27993b5293a415c8e791d127d2211442b8f7f10a237fc68691a1046a337a8d9d2231cc21e947e08ef10d7e213c35a86ab09e6422c8d9884723f647449098840a3674ae47ac8fc11de215ac35f884f1d6e46348a14eb79cc244747e084f31e3a0df43d288510dea327a78ece6106f23c7295cce6120fa3bc415d918d02524ae475b91b3195e33443d28d9b1cc2488c4088ef10d761afc42786b50d56447415d85d11f8213cc25c84b72432450498c88511b0e211c6dc93612976372c69993bd191d46ce73092231de2463435a86ab057617447e084f32572346c7ce908b22824c6442393612976211425b88570f6246cc6c090769de3398488e85d109e63bc48a38f9d1cce50ec87f8847276a52744228db11cc2399c27985d11de252a487f8847293a215c9da8845228e4d0488e943b1f3a3f048cb83b3075e0e2c1a59199235602fc97a51979cc2399c27985d11de243fc423949d10ae4ed44229147268250ec7ce827110a24e4c8f791971f6638247364ca9908a32a49b45197a446398473384f30ba23bc4a5490ff108e451c8cb8fc10dea3d1488785d91022402c3e686510caa40bc69e884ea1ff398473384f30ba23bc47ac91471f82447487f8e612876422c2e884f32502421c7d08844a10f398493686f5210e476c25f50ff9cc2447487f943b1f3a366c1be836d06ea06ec7d088511f62211437a910b2891465e730911d1cce50ec27985d11de2451c7ac8fc106f2465c4229063082249b494051979cc2399c27985d11de24474a1d91471f3a465ca068847216206540dc92cd019646646dd83d729195036730911d1cce50ec77885d109e6451c7ce9197293a4d0442b8cf523324e4a6d8ce612446215c1be836d06ea214480485d91e8a382497a8dbb07b636c2733ce61223a13cc7788e67281a215ca4e93ab108e3e84422540d9cc2399c88e85d109e63bc48a38f9d281a33ec9d58fb11ec202fc0dc540d9cc2399c88e84f30ba23bc4a5491471f3a3f0474787d51fe247bc1d88ed10826503267dce611cce447427985d11de2451c7ce8fc119f617a4423908b20aa36c46e4907323f21f5442085a5278133ee7308e67223a13cc2e88ef12952451c7ce8fc1108a33ec7f891ef20e60ec4768836d06ea4bd405f91aa99f7488c73084f31f8233ec70480c70196025c92288412426443a67dce61108a399c88e84f30ba23bc4a5491471f3a3f0497a8db119f63b441db82711df621447a4949f109e210422d94ae99f7398477885d109e6451c7ce88451cce447497a8db11f6639b467d4db19cc2366c1be837506f221446d8902c9cdb09ec45383a904e2213c8e9885108b60c247d78e6d21f533ee73092230ba21f4c3cf87a10faa399c88e84f31de252a47ac8fc107663bec7d093c719f60d34423884f08b64df425f8d7527d2415c7bf537d9cc21f543e9849510824df46e88d71273221449389454a6fb3984911937c9ccf39843d285d11f8237242058e669de3398488e8fc109e604a47788e61193e06cc06592449de31e94a1d8e6120fa17447e08e66a783114c25f53c78f4a0de44049280a23b1e8c9118e61223a3f0478e93c72782202c6ff855f02d94f1e2b28e61223a1bd4428856b04e23c749e38f9d1de217447e092a909e60ebc7f88d1d1c3e213c22d84bf110a421c730884504e20ebc1ab834b25523f3c7a688411bfe14747d68c971c2e404c93153c79cc244747e087a30ad63c749e3885104e23a241d753c7a446398488e87a31e3a1bd49fd93c09d133984911911d09e617442b287a31e3a451c7788fc11fe2387c6da93c11bfe05b2778c7a32446398495484f3223a3bc49e188510ba23f042b28f1d0d6a1aac7d6908902d93bc673084f325524474420856526263f043d18f1d02d94c4e9118e611bfe018c98951fba44647ea88ec5651cc213cc1bc8fc12552447428e884122e7488c730917302da443c0318ef09d67488c7308c9122e6214437a910ea23b488c730911d06f23f0475993c11bfe4fec7a688509d67398495485d11012165c15c90131d66031c6b6511d9cc2488c1bc8fc1255213cc88e86b50d7e1aac8c6884f1d1241f49e383af1ff20d347718dff23a2211c73f81749dc7) (ReplayFast.packedGroup 6 0x16246348013193232b478393f11976342c8cc4d99908e21049e7852126b636648c18dd10ffe1fac8cf51e58a7241f42e7856b1076451c65082b91d9a437c4288fc106f240bc427943b1d1e47949e78ef326b606ec9d3809d2272211c64d93e6a3cb3a3c29c907d0b9e20ec8a38ca123660ae404b913b1ec635b42c481cb2271392e0468e4b01a54e2e9c588511a0a20ec8f2917d2032173c73c8c931942451c7308d4b1b36202c3d192229a973ec442b85cf1a9650747e08ca1236643d415c943b2502485c0ba87a3035a443c88892e7195a4a9c84d946f1b163e6c0688f4725ca361c69b8ea31b724f2418790292129324ea1d883b23664e2c4288d0523ca45f487a82b90b9e3a1c06780cd1082382404e92b906ae3c8c89a83f526e63a3c0e58c931ba60624422827b029a47bc1398535109e4c0c89b8d2b1d8539e6a1d883b2366479415c83791cf23a1c06688411c1202741ab8d6907ea324c67182d1082139e61bc938b10a23414a1d883b22fa40642e78ca11f82451c7308e79242e3ec40ba816d221e215c656856b25ca370c8df827b0a9235829c5d01929524e2a8f2d43b006a210498f91e510a24ae42a18fd6a3cb40649ee938aa803500483c82f505f221628bed17d10a235b4704809710824ae4791943b037620ec9e18ca123ca4f3c4274d319a62428a8f2d1b323c94b1e6508ecd258d45f62b5938aa1bb173ca1d81b31ada43d481353f59f8220ec15c943b0aca4e4442793f521ba2144a46827106fa32447fb834b0686210473f856b25264c7c4238cad22fa06ea9c8cecd194250ec1aa827327224e1c7dd8cdb24da33842b59079262a1e8c0d950dd9d9a328441d91b305724fd4428827121ba3aec1678cdb20f24dac0698c991ad94fd665091b30572173ca1d8f2f019a034c0d98d6d18d21e8c87a8f1d204e4c7c2b5884100661594302817502da31ec65692e5002609ac9fa8857236e0d2c77e53f5839a43d43d8949927ea02b477b885902a238da797ce09012e210422b8f36a36f3bec8db827904d632848d982b90b9e50ec0d98d6d0f4643d478e9027279e3cbc7ac8565229e0fb48cc8cf32806342a7ddc355057a52329c9d43b05724e4c1a58efb1f7649140948fc11a0a52a46904fbba8764e4c2b2834b1df60d0c1ea8fbb29123f042b1856b23320db47f8943b076615a4a3d81751ada3b5c6858edb27193eeea1d91b3272646642e782b906aa213c7dd856506da0d2c77d82051f8250749ec92510766506c4288279229e4f3a7ddd43b27260d2c77d8fc11f7615ac690d25110a13eeea1d939306963bec1a18ff10ad646dc6828fbb1a425226a4488469a4334142b18569287651ec0d94fbba3660ae4a1d8fbb06963bec2e78ff1040a3f04108941d1b8e4f648db88471a42158ca3d80d3038206e27ddd43b272546de1d991b70761494613892509c6f211c8d78e369cc3159442451e1a3c2211a6dacdff1b6a443a922d2451cc136d66da8e60a31f463c7304f9f9f3e3982911d2231f7532de65b8dfca317462c73050d1996e434281ed2232079467e911919ea1b332dc86c53eda7da39826e0cdc11cc137166e28e60a4bf497c7305033a44640ca9b3d22326cd4c2691193089967488c65952d1a4464b42694d2231a5151bea378e60a79b4f3473053c3a4464f0a923d223248d4e969d28e60a01340247305333a4464cca734ce61196e39a2925d24b1cc151867308cb728c14a7e7308cb7253d480e9018e609a1334247304f739ee63982a2cd4591cc150a6a148e60a76f4edc73053dfa7be39829a7ccb7269d393e65b8e4ea8fb32dca3e4e53996e394a6fdcdfb1cc13c967928e60a79f4f3c730540ba81639829f4d22327d1364e9118d92a78b488c9e253fba7f63982832d0651cc14b0e91192c29e3f488c78f5217a42e398298fd31f1cc14c6691193189f5b3eb473052bda57a3982973d22325cd4aee95d8e60a43b488c90e522ba45639828e8d22323a146d68da8e60a427484c730523da47a3982913d2271cc1411665b90449e3332dc78c4d7ba44635ea805d00b1cc1415e82b8e60a0ff41fc7305089a11239827aad2231ea93d169118f449e7b3cf47304f23a4463c8a79bcf371cc13bbe7778e609def3bdc7304ecf9d9e398289ad22322694d7e2338e609d271bcc730518d8dc23982682c6f51cc132d63768e60a573118c7304f47894e3982766c4f71cc13ae626e8e60a7af136c73050e989ea398288ec4ef1cc13f6e2798e60a30b23247305405894239828a8d22322a1379e26b8e609eb3134c73051af8992398284bc4c31cc13dee9118f7aa223488c888510fa446443a80cd019030e3b6280cd0191c12425c8d75019a0320d5c0c38f59289e21427acce6124461bd41ab81871eb232846f39405222a4614306861309e647944278fdb1d1e4474874814d10824f3c02093d708c6186c75c85150a4214ec89a8e91083e50ec6c08d3110ae4e9c0dd8ec31d9a4b4479f926b1e8e211a88ece61030e0d5c7ac8ca11bce445415c911d25721bd47ed84f323ca213c7c8938b0c264614a028cb51a0a07448c68e9304f64d7c76391d503fa328c42b8847019e3d8c7d388410f9a1f3c9194ec79cc232d442c931b1b360dd4a148ec71ea54d7e7308f2526be50ec3d190049d270d5c18d83191d264cd48e08df31e3a32bc3d19054a23b)))) (q (q (ReplayFast.packedGroup 6 0x500c84b8ec32765363e8f291890e9e1e7c6488841263e3d346ff883b0b8a363c7ad85252006416489386b1292a42242cb518986fa05d48f2883b231217143d191c50f5a400c0df8ed723c1400e8f2883b0b8a1e8c8e28e8f1e723d346ff8c9110824c7c82181ad240e4ecc93b851d08ae437c7b594591d85481ea0e9206a31347941be883b26b606ec7d0938d1f62211c71b9403212e3b0c2e79188a71b05d40dd8fa123c347849c64ce986fa3b34138883b19420b7486f938727763b9c4278ce90eb210442e791a89d2b479441d8e95109e0de40b68dff20060aec8d482a521aa1e8c6fc8809213206ec89a90791e060b4442b8e730f42449c82b8846a0070de4801816d18f6479441d8fdb19423a544278e8721be3e44420885122a201b48b19167213a43543d19099037602746568e31272e4a4c13d9302a2cf328486f885122ce150c9e651679fb64b143538ca119ee00bc8b387a50f4606ca962c2bb1942023496294111c4632640df5167a00605b463d8f6505763a1c42090df10a2186c9f68f9123ca1ac48b388451e72215ca0d8f17273e216418f831b24da0b6413d91331b6e02ac06993811c124b446c29154a2cf0aec7c8916725e60c64a009472a2cf3e448b38ea71d0e210486f88510c364fb413d826b203e034c7049401236a3a4418f926d1a6245528b3c0cf22ce4dca9e3d1e520fa3b349f28e610f464f1a678cecd1942479430587a519e240bc8d99387109e211c9e990570fb61ec4422943b10a239f43028f1d079634149fd8847269244d46e98ec30fca3492817c8470f4a182c8f287db0f622114a1d885119e232848d98f1d24da0b4416c9349a4fe4fec715543b8f4a3284766860b19e2437a8c7d18d231d3d6e42085251eb5418e8a385d51ef5463e3f58810a3cb47948c78ca10b9e04a4a549063057220ec8d9941d1f8239848a3856328761e8c9a48f1d1d4e14f481780d1109e115c4208c9102ea35b40b68851195a4b9487a8fb11bfe4c4c682909b061e215c6c58f9b22224ebc9c98d371b0e44dc25a8ef6a877418ca1d81b2a69350ec831918f1942173c09494a910763f047309349228e1e8c78e902f109e1e8c83191e50b9e35b487a8fb124aa3eb442b885110824e2c6828f9aa6934c949a481b310821e8c78e9172a31f20ec8f2918f20c650ec86e81b30f4649cc2b58dd6a1bb437442091b31e56213c83182b9019a3a9c8c788570ad6375c83191e5287606cc6b687a31e3a3e6c9c59285272636244225393832e4e4a9c5c5cf27161d64a1d9063036615946b6854d1f8232440ba8851195a446c9c992989baf437442091b31e56213c3ac90630572033475391e5231e4e2c2e7943b108e06cc76b8d6d0f461594422819d1e3a202c7cd8dd70a9a4cf4295935310a1375e9428dd71f823a0c7408cf327394cf61be82711f82159499e8ff91d014cae7ce85e90bae4cac4228fad25e94376831943b21ba50140d950dda0c650ec99290dca0c7025c420809d011a38248f285cf28763f042b2856b1076484c83188511e9a4cf41be82711fee49547fc8e7f0376211c3d18fad23963dec6da85d5228d472e8e592c72452215a831c83b1f82418c04b88411c124f0c7979391109d49561be827124aa3fda831c0971082146c41d9063287614749ad85210a2a173c7e0856b0a8214e4a3d902b228e472c9d38dbd26ba4e9c6de883b287606ec8f28fa12342211c9c98857271a1f9470892291b3e366c3e2912902ea3cfc76d83b6a74f20eca1d935b23ca173c7cd87c522724e9c8d088471b664e4c7b7547b812e210428d851d0a2a1484831883b0ad614e42a085630ad23f04a1d81bb26b6479415c85cf283a463ca3d8dbd1bb23e6c3e291392342070c8cc948ca8f7375ca3d836d06ea3c746dd87c5032e44e2a3dc175195a0784972947b108d418ea1d80971082147489dc09d1c0a025c4208e091f8218149e18c9f10a249b465a82712775479615c943b23ca44ec7e085650c0a0de4831929d269205b4759809d196a210428e8e05248d418e8f28f9d0572418c4228e8d108e17b49a0948d19ea46640cb8d6c9d1b06546b65063a3ca3e74a1d85e90be2418c4238d6d06f23a3289dd1e5227621042b58f9f1f8215941bc902f109e115c7ac93c310a243c47a6933d1bfe21047ce943b1c5a3f94936862308224e8c831917918fa05d27acd43b263d3e7e30291e4a277025c8f28f9d287635b47d8885710760de47ff8cad272621142f49063108e3a36208819f1d19479615c85cf1f8215ac83e8379107640bc8a3884f19423b3486f885123ca44ec4018f9f012e43746b68f59244a4fd44224f9f99420ae48f6943b279e3cdc7048f59037248949fa8844a27747942b5837920fa173c41d914719420ae476690df10a24fec7e0902f109e47b4a1d913b10824f3c79b861b1c124f5c7cf90ed037209ec9c18c9923bd44ee8f285650ad60de483e85cf1076451c65082b91d9a437c42893fb1f8240bc42791b32876025c89d8f6302ea43740b68d6d0f463d649eb8f470b1a015c64c8cad25ca09ec13590ed229e186475a8e73102e49ac7464eb5908e3be47bb8eb528e610428f2c56520fa173c2b5883b228e328415c8ecd21be21447e08379205e213c8d9943b1ffe05b463d91e5291a0d0c1a58cd71d0245ec6cc809722763d8c02b80cd1ada) (q (ReplayFast.packedGroup 6 0x402e3b8900a99ff32b467f4cc58b8a1e8c3e94f8d9d9a3f6c6508f8d198a0b64157809d26620f2ca4a80cd264a0054674938710a2213c98f8f369f1b15ac7c65311a26636148194f8d8c0a47947c68ecd06f24fa42e7907d19424c447e08e951e06437c42890e910ae3c5c96f8d0523da201c7f4827b04e650a44274fe99d9a3f6c65093731fd20c6a8f6c8512572173c7668fdb19421f4c9e987db23fe213c8f6861b1cb209ec8208f1f1fc2439c8408844a1d33c0c8f28f8d27d2173c7ed8ca121d243bc0468ccb29322114709908ca1d33b346508f0321be214468292b90b9e47947c6856327d23f6c874911d1fde1f4c9e987db1d1e1ec43d6884521f2213c8f6861b0d6251cc13d9429279a43f4899949124fe353428a90a51ba648f422454739d9a3f6c650831926e61034a398ca310ce211c9e78fa0a1f32114781907d26223b347e083791fb6328413990f921423d241a68dd51dd20c6c6db8cbf007a0be47ff4fef9d9a328478190df10a24b7c7c68fc106f23f6c3d287ff100e47e43d08cd71b6e37447f7884f04e642847a492bb069a3fac9b14fef90a2341495c91ed0c3650a47f792d104f6361475f921b22693c0e8f293e90b9e3e347e082b7109e115c93b924123521e8c4048f030f62449c4228fa91dce33a46e9885123f21e8495c861b25a13c0e15282bb06f2215c7818ee720f2527c71d948b21213e366508f8c9fff3f041bc8fff263632a467f53e99fe21d5c3ac884f06f23f047a44eff85ae3bfc9f44f45a5723d1479e866b23153d167a29135194249b468f4f219e42398a7cdd2b910814dc66f8934ea36b52ac660936aa63b20ec4054ce385ae52aa651d26d05a238aca39525b8b7e496a9cfd1e5236649dc42791ed0b9e471472a939f063e49b478f901f108a496c9e680cd18d2216405080ab194640a46c58ce326394f364288e09012e4f348da88410a42186c9b84f1f90a2213c8f680d31ec638249e68841236a148430d8fe1208236f29cfc2ef05ee4e7c83c80cd18d2034a72cc3b302ea4bcc9b9839d1cde39628ffd41b1e5609cc850884102ea0e748a1921302da211c63d91ff1d9a3c7a8ffc31b26e60bfc8ff5229a3ca20ec40885cf0fb620749148ca10252451a914cc4923ca30fc41d88110b9e1f6c40f8e39207e48a442387b1108a06548d992b710362fdc40c8c2715d21eb43e993d3161a202c6cd8f9b1b16516493b89b11d8621046ca923d08ae22fc8b793812086443c89a884f19863bbc0578bff0c1e09cc59d93dd262230ac7e085490a7a2a1c8fa8f5f207634e452b8a41253e448c6588321159e35246724ec38b9e20ec8d98f2b109e3b0c6949285251536563e993d31082365491e91349a9352447d68d291a913656420923d1b2a45fc28a8fe5221a35749184d39a3ca20ec2e79311275e43a488e8ca1167646cc93b926d101634e48df93d328de33841848c8d26e64cd47fc884f006e3fa41a68e8127ad51be2e791e5237e1f6c74793d31b922a1c61591b324ee2ffc6c5881117ea0c6c75d827b04e609ac13c8851174a213c8f686b128de39c48a793fb1082186ca1f92d0a8df3e6ca3792a123ca213c3589203209651f4921919d1ca229245bf8563102231242e791b3136230fc91494590f5a1ec440c881f108e2c34761884515d2309c71c91f5256e456481f8a7d27f637c4705903b209234a49a78ae114c242f453c90cb2896397c56e915d217642d4a2692cb239a413486b8ad7159e4a169428ef70b2d32368f293b3194246cc93b85cf238a49b47cd880b19c20c249b983b3266a3fe465f8fe9245251643d687b1108e3b0c4228e83032a37fc6468d29194205d4740815102b633e480f81bb25d64a148134fe9876632848d988571a120bfc069816d18d2323475753afa3ca20ec8d9927724da362c4088d390b9e3f048a394a91f923e749d78fe9109e4714747881d10ae39c417b82ef06124dcc1d9907902ea0e7472cc0d302da31a463d8c8d273d4ebe69c830b237e4ebc3ed4fe990763f04936880b1a7246cc7f48f2b1f62210472c929d280a06f268ec2731a3a0eba7f4c83b056e09cc18c926d1f36362c4088d3904e647948d982b710ae3fa42e793731cde034c753831b06323cac4208f9d26ae21142f4925b192a4ddc7d7885119a2333ca379305284a42029abcf9d04e647948d988570b9e0c64795884126ae33446679305284a1f6c7b6932b28554f5e42387e50bda173c42091e5107646cca2c92291f4e49b49eb8de71d723a4c40991451df236bc6dc8d351a8a16048bf88451b2a1484881916ea5771e7c3d187a5107646cc13982b725764dcc18d8e6f084a06e40698c991f6249ac2b58fd31f2e203a80ec84506fa20ec8d985bd0be2328415b87b1203a37a487787e126ee3f0442285bd1fbe478c3cb91d91b7637646f454358b7a50d48a35189a3ca20ec138837d231221142de85f10f623ce43d18f050f4247e49ad8e09011a210480e8dc1277e15947a69139253a3dec8a3940b0ffa3ac40948d1f1d9544e68f288451e723c141be91f9108237049df85bd0be21ec480e9139011a38246508ce926ee34b429c8f809a5b3ce43cf87a10f6217c42de883b1a5a350c6d593f29a87350c8d1907b1afe4e129f9c7e127e6203c6b78d76a31315948f2883b23121e7c6c7935b03763e847d888471c6e) (ReplayFast.packedGroup 6 0x32849118129228d504e8f288572602332466085bd1a3a213c3ac87d50d6e504a911d1f910821e944278ca11f82488c428837d2976398487292809cab215c8f28d1d109e16f43d191c5260202c46648cc127660aec7d78f0118da1e8c9d982bb1caa3c748d98565019e03446508fc11c12491c0b64cef87524eea980d1e5260131a66508ecd26ed4c062de8d1d109e4c046348c6d18d600b45b48a3f108233bc06280c920f2374c81988511f1f02347c78ecd26ee215c79c8fc10f4a46227c7cfc1248a4a72677cd1d109e1d6467785bd1f1e46cc90e8f051e16471415d941101a64a24094947715cd487671185bd108e3f047828f0b2426463ca08921ca60316f468e884f260231c467b87591e1531c68d98d1d109e39d40578c7118e62b9c51f875916d24a24423947102523c148115289a36626c47148e4928fa4a242b28a87233a292468e884f19de388c2de8f8f240637c48688a7f20922b8472890bd218a3f046248c3f0ad62dfc6458c87190632248fa8a791e0a512c9f28f39238a45ac56e8bff10ae404459d9147276a42ec788903f1c16166c58690c1216a456c72f944d2506391473591cd209a435c56b8ad9159e413c7d68e3f1e314c0683c856b1a3a213c9808fc11c12025c42093c310a20df413883af013a023485793b921ca4a72857d3c310a20b3c1388fc1236642bc09493a910ae484c8218f8aa60341e46e980970b7a3474427930110ae3ce47e087a52066462442853019d9a328483c8dd3012e02342de8d1d26ee2144819c84f1082186c95c8d050eb23e3c22b90329a3b0adc68e883b2365347668e85c5260221448f28e230f4620eca478dd521d62114420925b1f5a15c43d18d0529224c728cacf11232a215a714c9990166266aa47cca1025200c49808851291e38a468e87a31e49347641d91b300624c044288d1d1c5232847668273056e4dca714c83b236634149e1910f108237fc04b8e2918de39d268ec5cf107646cc0188e091a3a4a9c70191469a3b328415b80cca54f382479287a503653c9670485cf107646cc018930110a2388c6828f25254e4c746cd8fc11a3a0aec06880af108a17a442382732285482e87a920aa60320ec1be93012366183c7e080310aca37140b6907f1c12380a980ce23056e0df47e091b3260249b416b82cf2562328418a8fc9275e1e943d19280a5af018c74152b180624ac496b80cea6034c04139883b23660adc0188ed52562033483c90af819a38241be90af26e649146738ecd20fe4f0c883530186fa09cc2e78ca110763f04a0e81291cc215ac7fc90a11e920d3498088571dbe05d477d8847195a3444a388ef5015e2112980c83b1cc23e149808846a4d7215c93587af1aca1f52899d1e5107647e442087a10f4a173c13d827323de09c4427885108ae341495c861b206644cc6c2931f226939be2e791e510760624737827b04e647bc138827904d6213c4288d051cba1e848fc8df91082484c22b861b262244d272ece2310a234140c48ca110763c747928e5d02ea05b47b2922918f64e7c42b4e6f83123b34650883b236639bc78e927726e6052c1d74e6f8312173c8f2883b0f4a1e848fc8f05108202349098e6f056e4904773884f0f82374c22b94b310a2341430d9032a96706247668ca123124ddc42b4e6f831220ec8d991f91082484c7828df90f3e1e843d28ecd0c1e328492293731cde52cc9fece2323ca215c0dd8fb124d64d6c2e7883b226a203c9fe8d9b1f424e348328d251aca41aa711c83b1c4641f4a478f9d1f8247942e78cd707960f243d28d0706f246fc3ed8e8f285a37dca38884521ce4d52683d07d275217b46834e238b9e335c1e58e230f4a47946508ecd1fb63e349f48841012e3cac427883b213246a43ed92c5282233dc3588e8f1f82159499882d11e2e3dcc42b908319e1341e4228847032a341a872d26d263e43949e1885104e2462470093ba99af335c9f6883b20fa523c89d81b2a7db479441d907d0ad6173c7e08fc9291e0de43d193ed1082025c6488175295605b484f8851195a3a046ff8fb11c5a372442b8f471b5a213c8e286a71d1e3c2482b884703d639cc18493aca7db1e8c2e791e510763f0483e948f280a3eb487a93ed037e3dec831924b1a0e37442cd8d7b0fb152ae6488d0510a1335e2e7883b236647946508ecd1f1a210404b8f2b0366213c3d193b3238a49dc962941119ee3a3c66b85651f824cc60198c69012e427c1bc816d00264cc4a5592531d7e36dca4c826b19ba02ac42b914f1d5e452a740d1111bfe0de40b64d07a3ca427c704809710823e349f68f7b013a211c83e88450b9e523c7e48f9d2496374466380b51a0e0de474083c91f421e8c7d68d7b285d3e269d2918f1b71349642390571b72349489a51a7908e47948d385e91f124192784d1b31e120b4416c8f2306160c1c17b8faf20f2034c64c909e9e4715ac791837923ca3c24168926d0b9e3f042b293fb237e0ecc1d7817519fe3284684831b0576331484c4cffa0fa47948a38e2d253a3e7484f8fb119fe522c3d18f470fb64f4c7478d9320c239c2791c37920fa173c7914f09a0fa173c2b58f0906f24eec791cfc11cc24fec8df83b3075e05d47918e09213e4f1c86d8cfe9e130de478483cb0822105c7e083b29e130de417782f720f236dc7e083b3082e104484f81a31e11))) (q (q (ReplayFast.packedGroup 6 0x2de49279395221240927d8d3df05720aec70e8848a7bf1d6415b884ea2bb47a48ae91e51091432685d90c915ce2b5c95b9461289545768f488490b9e457442893df1a0a3ec467992d524ee211c64291e9109238a478e8d8b1f3a3f048a393fb1d9a48a442b8215042e506c96d8c812635362e8ae885127be34146c58cf30fb63a3c9e987d325aa32148f488491c523c747e093fb25ce48a442b8e7105fe0bbc73b8fe904f23aba8aed1e9109215ac7e082711f6233cc9e987d322ba4b5464291e910923c74a2c885723fe213c9f28e58a8b333cc3ed87b1108a51646429277108e3ec49e9915d25aa47a44248f1d213620748a38c911a0a4fec9144c919d9a32444208e291b8248a49368e93063e4aac6dc509ba2ba33cc3ed87b1108a47a46429277108e4f4ca2c8f1d1f624b544248e29213620449d2926d196a36e418f92ab832a324442092ab04e205d46e0940102a21474672916f1ed53ec667993d30fa632148f488491c523c746508fc1024e04649738851192221047d88f6904e2507442b4fb1a3d215ac4244f6984e23abc1d952e79e3a341484d93fb22224b9c7b4910ea83b32148f488491f8249dc4238cf30fb632848a3941d1d1e4f4c78e94590f623ec440e923d1c4e481c9d28d011d0642247d681bc99e73c747f8875723de3f041d751e9a3d238a493b88470252321468d81fd1e3a33cc1358279284533ce93b88471f8232142b58f1d075e3fc4306817502aa33cc8b5515d9f8246cc76c50bfa17e4574a048b76a31f081465c52779f8249dc8c78ca1190a3c7476c8e2902524464093811928e23e14a54884510ae3abc8df83b31eda0c3c8e952778b9e47a28c7ced923ca3c748c793d31fe21d5c8f783aea31f321478e918f1db249dc71491b323ca332c4288d0527be3e9c6c5885723fe506c8df8dc9109e1f6c35b919f1d1e39644208279229e39c473b82ff1d5d332e6428ed924ee3c748c78c911082332c4228f892426354a7c4cc851db247942b591b324ee463c7c493390fca213c8ff88569aa7354c92292c29997463c6428c91108248f41388ed9236638a493b8f1d1996495c6a99097287243dc9098f4d26ee44d48e8805510ae49b49eb831f032a500292bcc851db246cc93b918f1922210491e8f1d1b723e2474992570fca213c42b93ff23fd50067fb8f4d037a054402e94009f2721240948f92990b15948f4527ba4f64adc4225243907646ca9afd35f2665505640688db101d39568c691af226939260c5816c9c5320ec8d989b11c523924a3e8e55108a50549218a49190a32246418c8b203e2ba42b58d1d16fe213c9568acf23ca388c76e8c3f1892173c3ac8e75005e31b46338c6b005a295c5b48e3d28c2297c6f68a7f269e405c7328adf15b642f485d90c52182376c8ad91c5032a43d44238b0b1e4242d456b8de321ae41346f08b73170e31dc42b8dc717fe3c446df4dc7908a3b3435b8dc71b4a3ca263bc847224e500c3f293a520ad36fe42b8f0f272a473459d8205197147162e791e51e823a3c8e287a5037539d68d98e55108a32146448c831916407c73a92ad1a3a213c5bf856b190a32246418c8b23663954422901f23ca388c6248dbf18ee2da456789b11c523924a3e9415248629246438f8714ae297c53f901715be3b7457490bd218a51847328adb217643046ed915b28da3d840ca819921ea2c2c85a8de3108e4af46f8934f1e422b5c86b904d1bc22dcc5c38ccd1f82025c04e81ab1082439494e4ccd908e1d642e78c3f23663284766860f019e035c5ff8b3b199a49dc91c91cd0f424e54787912720ae500a7b0d1b30eb2173c7b0941d019e46a40dd546d8b9e479474781c9238a1e940dd4dbf9a3a213c95687590b9e46cc8f28c851912320c6458e55108a407c6df946d1d1e47143ea87a50f420aec3538fa1019e03444238ca11f82382404b91d124262102a36c84f0eb2173c8d991e5108a51b47948f41108e3f04a0e819921ea033c06b85650ac615a415d91a91c12025c9d9884124261e843cf9043293e49ac9fe93771e8a21429fec85727fa379ca01526b9f3a173c8f28dc724d64742956cd1d109e4ab46428c891906322c72a8845203e15aca27802d10824f3c4288fc10b8a1e8c71092591f59513e2e291b30f46513ca0e80cf057647949d9544f8b8a3ca474791e523894ab672a8845190a32246418c8b203e34744278c8718d63e1c0a285c50eb24ab442091b3012e39d2710ce8f0eb238841f6944ea55b115c95652b3908e3c849598dde9cab347442791e51caa3ce43d191b323ca39549808d1d109e02c41528cc72752034c8198f8f10a136063f0880ea753328409493a8a06734148f28e550f6217c48d99301016216f468e8f6301a6210470492b92066360489a4cc7a60247942de8e550f6234744278f391992331c6608e6124d244cca0f4e55a3ca46cc98080b1199233042de8d1d109e215c72a82a51f5e504c9369029019e3d8c0698c6d1082382478087590faa1adc9798ebb04f6214495c861b20663e8c89a50299f5e388c2de8ca1283a39840949029228e488c6c55413a602330442b8cc91a3a479472a8faf23660a9471180b10b7a213ca098e8f1dda3dcc63680cf0eb250740948e712296451c7bb922322424f9467754139caa47949808cc91982347473082a52825398642785bd238a) (ReplayFast.packedGroup 6 0x45743d087a522524bb442786a7207a4b0442052ed869a4bb293dd1150faa21447118ef11a0a211c9a592a1257a46cc4d8915d0f4249ec6f8934f0ad630fc6248f0f10ae2c2c92790b914ae3b64543904b28fa395c8658edd1c8e467456f90cd1bb6292452f8a7f22a62b6c86490b51bc642fc5d28dcd28ae49f46de90d9216e2104826904f25724c2496193671bc22ffc6b58f9917023c445b98d67170e36846df913ea25344542b58e2310a23414423934b10ae3a643ea8ef125424af48d989b122ba1e849fd87eb24f637c49a78c3f18923c3c7e08b0b249e42e452b8ed9150e412ca3e8e5721963b74723919d15be43346ed8a4914be29fc8a98adb219242d46f190bf174a0ec4768839f1b9a515c86c90b7209a413c6f0927d10824ae49b38b811acd49f64288e411c463bc48ae87a5012e482c97a8de89acf36f495c930925862ffc6ab8d671e2249f489490d31d462ba48594e999f823fc474c91ef1b9a3b429fdcfc110a24024839856b10a2402488a8fc1108e3b648ae8e411c461e846828ef10f4a1f5496093fb108241949b3884f1e920d340ba935b230541964238dd3231a4194715930b108939063d1915c9a8f32dc6a38e40a17321442b5915d21721e8c7374ff7837607b47fb525da27e497405c8fb4a4bb4974422515d9c46457272bce57233a2b7c85e90c715d22b6c7fa90491492387288ad1e5109204a48f2884903164452996d2b7265a211276ccfc10aca3b6277fc2cf1dfd46368c6907d1c4621226a8cd511aaa03440678e0919424c6283ed18d20fa04a4842518da31a35647d888489ab31e8c41d915ca31b46346508d5910a247cc4248ecd1ba639247d48ee71d763e840d9935b013a3814832518da31a39249778fa1108d47ce8f98fc11bba346a977cd511aaa4bbc98c4d1b825246346a88d551a3648dc828884720ca3a5c98c4ddd9942183c88a51f3a3e645747118849031647cc8ae8e231bba3b3c42b51f3907621244188857040a47ca724c7a51c92215c8c788491076388c8ae4e498f4a3b3e7678e2324593b3e418915c9ab335546ac8ecf1c9221248fc883b22ba1e948f488412572490c80587eb1b0e211ca0291351c1206540dc5243a3f2490c7248849189220ec8ae87a525161e8c8dc91af1f42211a8dcc83b22ba1e8c6aa8d591d9e46e48ba8ef8a5173c3c8f28c3ea3d33924424924323f2312441d915d0f4a47a494591e5012e211c0db8c3f235e1fac87a900b28063c3a8f4d1f91c92212441d87a322b947e67248e2310913926724818b23f247a47c99038a3d347a483a8846a487392492192bf1bf61964904915d2862211c72a933320a247e4832858b23d14cce6a886591aaa35649998e55230a366aa18cdfb241245743fd87a5257e196432792431aaa3564767821103f6226ca188857109246cc9ca85cf0372451c9df9130a72b1e8c8ae5209a4864824423821103f6215c4198848a413490c6fd9209257e195c32986591aaa35646e98d51266639549ca8ca1255221046cd82711fe63fc49ef8f94a41320ec42491e9241137ee9218d551ab23b3c6fd884921c650526fdc83b1bf641749868846a4874afc6aa8d591d9e490c8c38cb91092366c7aa87a326393d5695f9243230e32e46cd88491aaa3564767883b22ba203c3d28f549b3721247e08d551ab23b3c6e98d9b0efe1dc4327865904e23fe441d915d0f4a1fec7d48ee7221e3b348988fe8a21f35546ac8ecf1aa24ccc88788471c1248127fcc7711b3609c47fc86590efe35546ac8ecf1aa241646509333278a211c96b8840a0b31dc46cd8271075e3fc432b86530efe35546ac8ecf1ba641647ca8841278a3b3418c825902d93e567ca8f631ef23a9c43380a5016a439c87d91b524e2090438d919b0f4a45728c3ccb91c462122898cca10f4a3ea489891af1f42211a898cdd31dce35446ac9131226a461c7048ce3063d3d564248d870fc63d5442b8ca11d9a3ea49bb5243a4863f0488b53959aaa356476791af280b4ae4a029134a57f4afc724ce231092062c76c4dff9bfe392295fd2bf23f24e548f48847031641d28f4c18b23d2377442b51e99aaa35647678d51106247a43d2935f26323284908535f9c1206ca9cad2bf23f240e47c9c83110ae062c7c950398f4647a28fcd1f910761e8c8f451f99aa235546ac883b23d2183c8fc87a510824ae49e193331c1240e295fcd551ab23b3c42492bf272a20ec8ae935f237306549458e131082382495c9134a6bf212495f93951eaa3b345ff8b3b159e4d7c8dc904b28fa490c4d892b71be2393c6f7919d15be3b748e48a7f20922b6c86390c51c1620ec7788ba522c235546ac8ecf1aa246544238b0b0fd64d2c865900b2542397c85f8ef90bd22ba47348e6f14ad3be642387eb107645746aa8d591d9e374c6a892251df2384c9058f9b1c553d56424883b22ba35546ac8ecf1eaa47e442053958f464e52805c83d20154e56424883b22b94afe8d788471092065441d915d0f4a1e8c0dd50d994ae43628e4ca5f14c2295c8e4934ea6bf2a1c2b28a8726be211c4248129257d4d7e6aa8d591aa24d7c6509084a49f1e8c5674fb18f463ec48f4883b03163b6270eca5f14fd3ec67118fc11db14f7e15d82b927be3ec470e8129242149f693e924f272a458497d8b6b16d236e431b8dbca39b2c2c82691cd24fa)) (q (ReplayFast.packedGroup 6 0x3b3465a8c9ea5c74b8c42b915d0f4a1e8c650884720aa39047e0879f1b023e849ad9189108a213ca1a8e9b20394b8e65088471c8245743d18d8125c644649bd9376a5c73f048ae87a30f4a3b3465a8c9e99433f048ae87a30f4a32849718cb5193d4b8e72092e31b02457488c827126da4ddc7828cc920f14b8e8ae87a30f4a06cc42b87e51b020df47208fc10aca3284971884122ba1e84704808d2786451c91590f6a28f215c8a3856b1b020df4714911904e23bfc8338cd507664eec9b58fb707463392650ce410aca3f048ae879f0f421e8c6c087a519423b343078b3b1b96215c3f292711c12023404e80971ba2210482b8ff5231a40f49278ff72805493e8ae924f23ca159454392bd209651f48d989b1265a37c47278def233a2b7c76e91c914fe454c56d90c7218a382c8c68db91bca411482b8ecd294a30fc7118c491c7240fc42b911d194215ac61585810b0e2ba48c990bb2076430472f90bf244a430c3d68d9d2482525a861d15d249e159454390c3289a2de48c68ecd17fe3f043d18e231b021e949648dbd14f2512c56b90d71b5e384475c8d6314ae3fdc8124d638a92150c6b14daf8f4a36bc68b9144a44b457492791e50aca2a1c95e904b28fa46cc4d8932d1be2393c6f7919d15be472453f915315b6431c8c68db90b022ba485d90c11cbe430ca268b791dba431470590bf0ad630ac61f8e23189238e481f88570b0e464c81d9057244a52946c0827117fe3f041be926d059e384491f90e727ee3b2c74787ad1e824b240a48d0121b2295c74190249d97215c7658fdf271e353c6d48703296245a43824ff5a2ba493c8f28565150e4af4825947d236626c404e932d1be2393c6f7919d15be52947048c3f1c46312471c903f10ae15ac6c0827117fe3f041be8c2b1dba21145738ff521a23d743d890bd219e29fc8a992411d96382c56d938f21760c7c860926d1cbe384489a90bf1b5619646f48ea3261e2e9c2bf91eb24ba36348c98d7d1aa20ed481d8b950296295c7345271a2ba1e8c3d281b29ba3374493888570f5e390c920831e9b9736047668271194215947e0915d0f460df43d291b326ee372c0468ff71c963adc8df82bb234e2112720cd811c82023404e8d050bda215c7e0928d18d252ea946d26d196a09c494654bba2ba1e8c3d28c9e9a0b211c682915d108e21143d187a51f413416720808d1b0217c442b8c690ad617c442b8fc11c820274046915d0f46360468293772976488c7f6933a9a0b3f048ae87a30f4a32d464f4e41a2ba1e8c3d281b29b0336047208e2310a2341488a934b1de2215c8ae87a52582210495c87a10ad638249df808d013a38b472a8faf194244cc81e831b26ea3a6415d82b7197a490288ac56b1c82388c77888571f82445461f8c491e1e21448d9915d0f4a4fec9608841257241548fa87a11a0a42e452b924f13622c342b28a871b0238249df808d013a38b45ff932d294a497c7d78ca10c1e44cc18d937516763b4468482bb056e490465b8ff11ba64e646f294a29b0339048ae87a503653bc64288e4122ba1e949fd8e231de236046fa81ba9b0334143b68d80a7f7457471187a110a23414778884726964fec76c87af0f5a1f942f6905724413b6688a915d27f61f0c3e088471c821e844288d050f4a215c76c860f25824bbc42092b925864a3c8c788449db315ac71188571f82445461f8c491e1e4fec585915d249e42e452b88471db22a1c95e904b28fa395c86591b310a23bc4682934b254226c47238a4914be29fc8a98adb219242d46f18ba5167615a42b18f1128c22ffca38911d2506211457387b52592394a941c8571e222c2c8ae924f108e3b6454392bd209651f472b90cb23664a844d88e471492297c53f915315b6432485a8de3289a4a0c5bc8f0f1dba467456f90cd1bb642fc3d0918d256e37c49a792b315d21ed43db85a70b424b246de9057207a351c8a45471a8c22ffc2b58b0b22ba493c85c8a57222a211c76c8a87257a412ca3e8e57219646cc4288e231de234149a592a11362391c5248a5f14fe454c56d90c9216a378c59d944d25062de42b48fc11dba467456f90cd1bb642fc6248c3f228e51c42f5884515d24acc95b9370a8c3215c2b58e411f8245749fd87c3108e214468287a51d9a51c4422946110824ae4a4f8cb3264e4efc8048f4925ea4bb2a30d15d0f4a4b029fdcb0b22ba493c85c8a57222a211c76c8a870ad64af4825947d1cae432c76e88511c82388c7788d0526964a84723919d15be43346ed91b31362292452f8a7f22a62b6c86490b51bc642fc6248c3f174a4fec2f485ed108a2ba442b8f0f1d321f5458591b31c463bc4682884726964a848ae924f1db22a1c4d88e47257a412ca3e8a4914be29fc8a98adb219242d495b946128962b5c86b904d1bc237c49a7918d0f421e94960884125724b0c9b393091aae2e045ff9195239a463c59d53fb9f82211c42893fb0fca4024839856b10a23904711884727f61f948048fc1222a45743d08d051de21f5415d93b72142213c8938c7721ea482c70988411c124ae472a92c2a76f3b644288d051d9a4edc9138dff22214286850911904e63d2418d834d23854fee8ae93fb0ff649eca148273109d50a613d8e4122ba1e94a1492c1108149ee7208e23108e4fec3f5856b222a2144682934b10ae3a6493d87d51f82) (ReplayFast.packedGroup 0 0x48b441d85cf22ba1e943d18fc125c6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x2200000000000000100202000000000100020002000000001120201002000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2200000000000000100202000000000100020002000000001120201002000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1.H3 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x2200000000000000100202000000000100020002000000001120201002000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [25, 36, 45, 53, 56, 60, 97, 113, 128, 169, 177, 188, 249, 253] 0x2200000000000000100202000000000100020002000000001120201002000000 hsat ?_ (by rfl)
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
  · change Q7.OrbitH7.ext p d 18 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 17) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 17 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have heq : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using heq⟩
    exact (j13.mp hpred)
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
  · change Q7.OrbitH7.ext p d 84 ≠ false
    have hv : Q7.OrbitH7.ext p d 84 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 19) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 88 ≠ false
    have hv : Q7.OrbitH7.ext p d 88 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 23) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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

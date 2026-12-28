import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H4_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x2023e4748d9)) (.fork (leaf 0x13e2444788b) (leaf 0x1478de))) (.fork (.fork (leaf 0xd216424809) (leaf 0xeadce252)) (leaf 0x1ca324628c3))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x11a804)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0x1d21c434867) (leaf 0x1388c0)) (leaf 0x1ba36c6a8cd)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x105e04406)) (leaf 0x1a233c668c9))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x123816)) (leaf 0x1622b448831)) (.fork (.fork (leaf 0x1e61ec39853) (leaf 0x139e6c280)) (leaf 0x1d239c72869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x2402803004003004)) (.fork (leaf 0x1ae27c4c897) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x12e8ac)) (leaf 0x19e334658c3))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0xc4581300)) (leaf 0x1da2b45288d)) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x12ce52278)) (leaf 0x1e639c718a3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1ea3545a895)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x2bb))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x110e1a432)) (leaf 0x3d86f0d81ae34863056))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0xdfdb836e)) (leaf 0x17a2ec5983b)) (.fork (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x145683504)) (leaf 0x1f63dc798b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 16 6 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(prev h 24 4 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨⟨(up h 57 [61, 41, 121] (by decide)),(inc h 39 3 (by decide))⟩,(up h 116 [115, 114, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(prev h 5 6 (by decide))⟩,(up h 86 [82, 70, 118] (by decide))⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(inc h 35 5 (by decide))⟩,(up h 113 [115, 121, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(prev h 27 5 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(prev h 13 5 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩,⟨⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 42 5 (by decide))⟩,(up h 121 [123, 125, 89] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x5)) (.fork (leaf 0x1a224446889) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xf25dd256)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0xbcd722e2)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0xda1ac3182b) (leaf 0x125643274)) (leaf 0x1be36c6789f)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0xde1ac2784b)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1558fa))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x1338b6)) (leaf 0x1b235462855))) (.fork (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x12589a)) (leaf 0x17a2e45a8b3)) (.fork (.fork (leaf 0xee1cc33837) (leaf 0x142854)) (leaf 0x1e23b4728ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1722644a889) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xffdf83ee)) (leaf 0x1ba3346284d))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0xcbd9031e)) (leaf 0x1de2fc5782f)) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0x13466127c)) (leaf 0x1de3a473867)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1da394668c5)) (leaf 0x1c22844f821)) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0x13683c)) (leaf 0x1be3746d8cb))) (.fork (.fork (.fork (leaf 0xaa13422843) (leaf 0x128820)) (leaf 0x17e2ec5783f)) (.fork (.fork (leaf 0x15623445883) (leaf 0x14585a)) (leaf 0x1fa3d4728b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 18 7 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(prev h 3 5 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(up h 53 [54, 49, 21] (by decide)),(inc h 33 4 (by decide))⟩,(up h 111 [109, 103, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 106 [108, 98, 42] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 61] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 90 [89, 92, 94] (by decide))⟩,⟨⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 118 [120, 114, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(prev h 22 6 (by decide))⟩,(up h 102 [98, 110, 38] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(prev h 7 7 (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(inc h 37 6 (by decide))⟩,(up h 115 [116, 119, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 80 [79, 112, 16] (by decide))⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 109 [110, 111, 101] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 42] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩,⟨⟨(up h 69 [70, 65, 85] (by decide)),(pinD h 44 0 (by decide))⟩,(up h 122 [126, 114, 90] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x10ea1b)) (.fork (leaf 0x19e2bc4788b) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xee5d53a8)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0xb7d68236)) (leaf 0x1ce2bc538a3)) (.fork (.fork (leaf 0xf21a432829) (leaf 0x12163b272)) (leaf 0x1ba3544e85d)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1722dc1c837)) (.fork (leaf 0x1ba2744a88d) (leaf 0x1538f6))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x10960b414)) (leaf 0x1c234467851))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x124818)) (leaf 0x1e62ec5a8b3)) (.fork (.fork (leaf 0xfa1d439855) (leaf 0x13be704de)) (leaf 0x1d239c54869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x12222408809)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xfcdf23e2)) (leaf 0x1ba3346584d))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0xc7d8830e)) (leaf 0x17e2c4578a7)) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x130e5a27a)) (leaf 0x3d0760e51c431052064)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1da394568a5)) (leaf 0x14227c4e821)) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x113e2026a)) (leaf 0x1c23646b859))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xe2dbe24e)) (leaf 0x1822f45a89d)) (.fork (.fork (leaf 0x13224444809) (leaf 0x148689288)) (leaf 0x1f23d4798e5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(prev h 17 6 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(inc h 2 2 (by decide))⟩,(up h 83 [81, 87, 115] (by decide))⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(inc h 32 3 (by decide))⟩,(up h 110 [106, 78, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(prev h 25 4 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨⟨(up h 58 [57, 62, 42] (by decide)),(prev h 39 7 (by decide))⟩,(up h 116 [115, 84, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(prev h 21 7 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(prev h 6 6 (by decide))⟩,(up h 87 [88, 83, 95] (by decide))⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(inc h 36 6 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 28 4 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(inc h 14 4 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩,⟨⟨(up h 68 [72, 76, 4] (by decide)),(inc h 43 4 (by decide))⟩,(up h 122 [121, 124, 114] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x5b036)) (.fork (leaf 0x16a2744a893) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x12d82a)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0xc0d7a2f2)) (leaf 0x1762bc568ab)) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x128e4a276)) (leaf 0x1e639c728e3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x2023fc4087f)) (.fork (leaf 0x13e26c4b88f) (leaf 0x1578fe))) (.fork (.fork (leaf 0xe619431843) (leaf 0x10e615266)) (leaf 0x3706c0d51a43104a054))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0xdd5b324a)) (leaf 0x1722dc5a839)) (.fork (.fork (leaf 0xfa1ec3583b) (leaf 0x14267d4f8)) (leaf 0x1de39c678af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1b627c4e89b) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x102dfe3fa)) (leaf 0x1de37c6784f))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x122814)) (leaf 0x1822c4578ad)) (.fork (.fork (leaf 0x1021c437831) (leaf 0x13766727e)) (leaf 0x3b8740e71c431853066)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1d239c728e3)) (leaf 0x1c22844e821)) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x13783e)) (leaf 0x3e86f0dc1b63284d05a))) (.fork (.fork (.fork (leaf 0x18a19426845) (leaf 0xe75c738c)) (leaf 0x2023045e8a1)) (.fork (.fork (leaf 0x15a2744688b) (leaf 0x14d693524)) (leaf 0x1ee3cc738b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(prev h 4 6 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 34 4 (by decide))⟩,(up h 113 [114, 115, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 26 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(inc h 12 7 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨⟨(up h 61 [62, 53, 29] (by decide)),(prev h 41 6 (by decide))⟩,(up h 119 [115, 103, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 23 5 (by decide))⟩,(up h 103 [111, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨⟨(up h 56 [55, 64, 24] (by decide)),(inc h 38 5 (by decide))⟩,(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 80 [78, 112, 16] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(pinD h 30 0 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 50, 98] (by decide)),(prev h 15 6 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩,⟨⟨(up h 70 [69, 78, 86] (by decide)),(prev h 44 7 (by decide))⟩,(up h 123 [121, 115, 91] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1fe3ec798db)) (.fork (leaf 0x19e27c4888f) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xd613425843) (leaf 0xecdd2254)) (leaf 0x1ca31461845))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0xb5d64234)) (leaf 0x16e2bc548a7)) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x11f637270)) (leaf 0x1fa3746d8cd)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1622b41882d)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x1528f4))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x132834)) (leaf 0x1c2344678c9))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0xd55a3246)) (leaf 0x1e62dc5a8b3)) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0x13ae6e4da)) (leaf 0x1f23a4738c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e03c04007806) (leaf 0x11620c05803)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xfbdf025c)) (leaf 0x1b63346588b))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0xc658523e)) (leaf 0x3b0580ad1542904602c)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x13d8ca)) (leaf 0x1da3a472865)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x14227c4e89b)) (leaf 0x14227c4e899)) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0x111e1c436)) (leaf 0x1f23646b8d5))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xe0dba372)) (leaf 0x17a2ec5a8ad)) (.fork (.fork (leaf 0x14622c41803) (leaf 0x146685508)) (leaf 0x1f63cc71873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 17 3 (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(inc h 1 5 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(inc h 31 6 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(inc h 10 5 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 39 5 (by decide))⟩,(up h 116 [115, 124, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 3, 15, 23, 39, 71] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 21 5 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(inc h 6 3 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 114 [116, 118, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(prev h 27 7 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(prev h 13 7 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨⟨(up h 65 [69, 81, 1] (by decide)),(prev h 42 7 (by decide))⟩,(up h 121 [125, 113, 57] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x4e01c)) (.fork (leaf 0x340580a012223846010) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x19e14427847) (leaf 0xf45e1258)) (leaf 0x1ae33c63847))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x11d88a)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0xf61ac3184b) (leaf 0x126e46274)) (leaf 0x116a2b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0xde1ac33863)) (.fork (leaf 0x1be2844f89b) (leaf 0x1568fc))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x10d613266)) (leaf 0x1ba3544a855))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xdc5b124a)) (leaf 0x16e29c4b837)) (.fork (.fork (leaf 0x1021e43b869) (leaf 0x14167b4f4)) (leaf 0x1fa3b4668ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1b22e44c889) (leaf 0x14f86e))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x101dfc260)) (leaf 0x1ba3344684d))) (.fork (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0xcdd94242)) (leaf 0x3b8580af1542984702e)) (.fork (.fork (leaf 0x10416f) (leaf 0x13f84e)) (leaf 0x1d239c53867)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1ee39c6b8c7)) (leaf 0x1822844e891)) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x11762744c)) (leaf 0x1f637c6d8cb))) (.fork (.fork (.fork (leaf 0xca13424845) (leaf 0xe65c5388)) (leaf 0x1fe2fc5789f)) (.fork (.fork (leaf 0x15626c45883) (leaf 0x14c691520)) (leaf 0x1f23dc798d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(filled h 13 (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(inc h 19 4 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(up h 53 [49, 61, 37] (by decide)),(inc h 33 7 (by decide))⟩,(conC h 10 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 79 [80, 77, 111] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 26 5 (by decide))⟩,(up h 106 [110, 74, 42] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 12 5 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩,⟨⟨(up h 60 [59, 64, 52] (by decide)),(prev h 41 4 (by decide))⟩,(up h 118 [126, 102, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(inc h 23 3 (by decide))⟩,(up h 102 [110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(inc h 8 4 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨⟨(bitC h 54 0 1 (by decide)),(pinD h 38 0 (by decide))⟩,(up h 115 [116, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 80 [78, 72, 96] (by decide))⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 29 4 (by decide))⟩,(up h 109 [111, 101, 125] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 50] (by decide)),(prev h 15 4 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩,⟨⟨(up h 69 [65, 77, 85] (by decide)),(prev h 44 5 (by decide))⟩,(up h 123 [124, 121, 107] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x14224447889) (leaf 0x1498e2))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xf05d9256)) (leaf 0x1ce324638c3))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0xb9d6c236)) (leaf 0x1ce2bc53827)) (.fork (.fork (leaf 0x2d03a03c0700d219824028) (leaf 0x12363f272)) (leaf 0x1fe37c6d8d7)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0xea1942a845)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x1548f8))) (.fork (.fork (leaf 0x10aa13) (leaf 0x10a60d418)) (leaf 0x3a03c0700d119832048050))) (.fork (.fork (.fork (leaf 0xf60f41d833) (leaf 0xd8daa248)) (leaf 0x1e62ec5b8b3)) (.fork (.fork (leaf 0x1ea1d432855) (leaf 0x13de744e6)) (leaf 0x1f23a4728a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1422644b889) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xe615429843) (leaf 0xfedf63ea)) (leaf 0x1a23346284d))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0xc9d8c240)) (leaf 0x17e2bc558a7)) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0x13365f27c)) (leaf 0x3d0760e81ca38862064)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1ea3cc5a8b3)) (leaf 0x1822844f891)) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x114e2226a)) (leaf 0x1f23646b859))) (.fork (.fork (.fork (leaf 0xa611c21803) (leaf 0xe3dc024e)) (leaf 0x17a2d44e83d)) (.fork (.fork (leaf 0x19226444809) (leaf 0x14968b288)) (leaf 0x1ea3cc728b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 18 3 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(inc h 2 6 (by decide))⟩,(up h 83 [87, 115, 19] (by decide))⟩,⟨⟨(low h 52 [51, 56, 60, 36, 20, 116] (by decide)),(inc h 32 7 (by decide))⟩,(up h 111 [109, 107, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(prev h 25 6 (by decide))⟩,(low h 104 [102, 100, 112, 120, 72, 40] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 61] (by decide)),(inc h 11 5 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨⟨(up h 58 [50, 42, 122] (by decide)),(prev h 40 4 (by decide))⟩,(up h 116 [114, 124, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 22 4 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(inc h 7 3 (by decide))⟩,(up h 87 [85, 83, 95] (by decide))⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(inc h 37 4 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 80 [79, 72, 96] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 28 6 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩,⟨⟨⟨(up h 33 [35, 41, 1] (by decide)),(inc h 14 6 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩,⟨⟨(up h 68 [76, 100, 4] (by decide)),(inc h 43 6 (by decide))⟩,(up h 122 [121, 114, 90] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182301601c02003405004) (leaf 0x73066)) (.fork (leaf 0x1aa2d44c895) (leaf 0x160eba296))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0xf85e925a)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0xc2d7e23c)) (leaf 0x1762bc5582b)) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x13c848)) (leaf 0x1e6394718c3)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1be33c4f88f)) (.fork (leaf 0x17e27c4b81f) (leaf 0x2b3))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x10fe18268)) (leaf 0x3d86f0d81ae3184b056))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xdedb624c)) (leaf 0x1722d454839)) (.fork (.fork (leaf 0x104a07) (leaf 0x144681286)) (leaf 0x2023c4778d1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x14227c1081f)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x103e003fe)) (leaf 0x3b8680cf1943184704e))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0xd1d9c244)) (leaf 0x1622bc54831)) (.fork (.fork (leaf 0x1e61dc3a873) (leaf 0x13866927e)) (leaf 0x1e23a4738e5)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0xb1d5c2b6)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0xd219c32829) (leaf 0x11b62f26e)) (leaf 0x3e86f0dc1b63486509a))) (.fork (.fork (.fork (leaf 0xd212423809) (leaf 0x1298a2)) (leaf 0x19631c61883)) (.fork (.fork (leaf 0x19a2744888d) (leaf 0x14fe9828c)) (leaf 0x1ee39c6b8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 22, 70] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(inc h 20 5 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(inc h 5 3 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 27 3 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(inc h 13 3 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨⟨(conC h 1 (by decide)),(inc h 42 3 (by decide))⟩,(up h 120 [119, 128, 104] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(prev h 23 7 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(inc h 9 5 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨⟨(up h 57 [58, 59, 121] (by decide)),(inc h 38 7 (by decide))⟩,(up h 116 [115, 114, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(prev h 0 4 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(inc h 30 5 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 52, 4] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩,⟨⟨(up h 70 [72, 78, 102] (by decide)),(inc h 45 5 (by decide))⟩,(up h 123 [115, 107, 91] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x19e2444788b) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x12a824)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0xb4d62234)) (leaf 0x16a2b452825)) (.fork (.fork (leaf 0xf21a433829) (leaf 0x11e635270)) (leaf 0x1ba36c6a89d)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0xde1ac1782b)) (.fork (leaf 0x1b627c4d81b) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x106e06262)) (leaf 0x1a233c66891))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0xd45a1246)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0x1e61cc31833) (leaf 0x13a66d4d8)) (leaf 0x1e23a4738a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x16e27c4b893) (leaf 0x14c868))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xfb5ef25c)) (leaf 0x19e3346588b))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x11f80e)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0x1da1b435865) (leaf 0x12de54278)) (leaf 0x1ea3b4748e5)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1be35c4f897)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x2bf))) (.fork (.fork (leaf 0x1c61cc35863) (leaf 0x11161b434)) (leaf 0x1c23646b8d5))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xe05b9370)) (leaf 0x1762cc4d83b)) (.fork (.fork (leaf 0x2022043f871) (leaf 0x145e84506)) (leaf 0x1ee3cc59873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(inc h 1 3 (by decide))⟩,(up h 82 [86, 90, 18] (by decide))⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(inc h 31 4 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 24 6 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(inc h 10 3 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(up h 57 [49, 25, 121] (by decide)),(prev h 39 4 (by decide))⟩,(up h 116 [115, 120, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 21 4 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(pinD h 6 0 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 54 [53, 50, 118] (by decide)),(inc h 35 7 (by decide))⟩,(up h 114 [116, 118, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 113] (by decide)),(prev h 27 6 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(prev h 13 6 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩,⟨⟨(up h 64 [63, 56, 128] (by decide)),(prev h 42 6 (by decide))⟩,(up h 121 [123, 89, 57] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x7)) (.fork (leaf 0x1a228448889) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x12c8a8)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0xbdd742e6)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0xde1ac3182b) (leaf 0x125e44274)) (leaf 0x1be35c6789f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x20238440861)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xce19431843) (leaf 0x10ce12266)) (leaf 0x1ba35462855))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xdbdb024a)) (leaf 0x3d05e0b816a2904a034)) (.fork (.fork (leaf 0x1ee1dc33837) (leaf 0x140e7a284)) (leaf 0x1da394668ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0xba1540e815)) (.fork (leaf 0x1722844c889) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x130830)) (leaf 0x19a3144684d))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x121892)) (leaf 0x3b85f0b015e2984702e)) (.fork (.fork (leaf 0x1de1bc3584f) (leaf 0x134e6227c)) (leaf 0x1d239c638a7)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1be35c678c7)) (leaf 0x1c22844e899)) (.fork (.fork (leaf 0x1ce1bc33827) (leaf 0x116e2626c)) (leaf 0x1f63746d8cb))) (.fork (.fork (.fork (leaf 0xca15422843) (leaf 0xe5dc4250)) (leaf 0x1fe2fc5b8af)) (.fork (.fork (leaf 0x13623c45883) (leaf 0x14be9051e)) (leaf 0x1ea3946a8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(prev h 3 7 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(up h 53 [55, 49, 21] (by decide)),(inc h 33 5 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 26 4 (by decide))⟩,(up h 106 [110, 98, 42] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(inc h 12 4 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 59 [51, 27, 123] (by decide)),(inc h 41 3 (by decide))⟩,(up h 118 [114, 102, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(pinD h 8 1 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 55 [53, 39, 119] (by decide)),(inc h 37 7 (by decide))⟩,(up h 115 [116, 99, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩,⟨⟨(up h 51 [55, 19, 115] (by decide)),(inc h 29 3 (by decide))⟩,(up h 109 [110, 101, 125] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 15 3 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩,⟨⟨(up h 69 [71, 65, 77] (by decide)),(prev h 44 4 (by decide))⟩,(up h 122 [114, 106, 90] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x2023f46e8bd)) (.fork (leaf 0x19e2bc4780f) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xa21342580d) (leaf 0x12b826)) (leaf 0x19e324638c3))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0xb8d6a236)) (leaf 0x1ce2dc578a7)) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x12263d272)) (leaf 0x1c237c6d8cf)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0xba15426845)) (.fork (leaf 0x1ba2744a81d) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x2bc3783005f0b41582701e) (leaf 0x109e0c416)) (leaf 0x1e234467851))) (.fork (.fork (.fork (leaf 0x7e0f41d82b) (leaf 0xd7da8248)) (leaf 0x1e62d4598a3)) (.fork (.fork (leaf 0xf21d432855) (leaf 0x13d673282)) (leaf 0x1e23a472869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x15222414809)) (.fork (leaf 0x115197) (leaf 0x14d8ea))) (.fork (.fork (leaf 0x2a0340380600a213824010) (leaf 0xfe5f525e)) (leaf 0x19a32c4684d))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x120810)) (leaf 0x1de2fc588af)) (.fork (.fork (leaf 0xe21bc35867) (leaf 0x13e8cc)) (leaf 0x3b0740e51c431052064)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1622bc568ab)) (leaf 0x1c22844f899)) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x11462126a)) (leaf 0x1b235c64859))) (.fork (.fork (.fork (leaf 0xa611421803) (leaf 0xe35bf24e)) (leaf 0x1fa2f45a8ad)) (.fork (.fork (leaf 0x19224444809) (leaf 0x148e8a288)) (leaf 0x1fa3d4798b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 6] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(inc h 2 4 (by decide))⟩,(up h 83 [87, 91, 115] (by decide))⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(inc h 32 5 (by decide))⟩,(up h 111 [112, 109, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(low h 47 [48, 45, 43, 39, 15, 111] (by decide)),(prev h 25 5 (by decide))⟩,(up h 104 [103, 120, 40] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 21] (by decide)),(inc h 11 3 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨⟨(up h 58 [60, 50, 42] (by decide)),(inc h 40 3 (by decide))⟩,(up h 116 [114, 120, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(bitC h 10 1 4 (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(low h 40 [39, 36, 48, 56, 8, 104] (by decide)),(inc h 22 3 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩,⟨⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 37 1 (by decide))⟩,(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 80 [79, 76, 112] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 28 5 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 41, 1] (by decide)),(inc h 14 5 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩,⟨⟨(up h 68 [72, 100, 4] (by decide)),(inc h 43 5 (by decide))⟩,(up h 122 [121, 126, 90] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x6a054)) (.fork (leaf 0x16a2744c895) (leaf 0x14b866))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xf75e725a)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x11e80c)) (leaf 0x15e2b45582b)) (.fork (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x129e4c276)) (leaf 0x1ce394718a3)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1da3345688d)) (.fork (leaf 0x13e26c4b81f) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x134838)) (leaf 0x3d06e0d81aa34862094))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x12681c)) (leaf 0x1822e45a839)) (.fork (.fork (leaf 0xf61cc3583b) (leaf 0x142e7e4fa)) (leaf 0x1fe3bc678af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1b62744d893) (leaf 0x1508f0))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1035ff3fc)) (leaf 0x3b86f0d019e3184704e))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0xd0d9a244)) (leaf 0x1e22c4578ad)) (.fork (.fork (leaf 0x1021c434851) (leaf 0x137e6827e)) (leaf 0x3d8770e81ce38863066)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0xb0d5a2b2)) (leaf 0x16629c51883)) (.fork (.fork (leaf 0xf21a433865) (leaf 0x11a62d26e)) (leaf 0x3786e0db1a43284d05a))) (.fork (.fork (.fork (leaf 0xce13c23843) (leaf 0xe7dc838e)) (leaf 0x18e31461883)) (.fork (.fork (leaf 0x19a2b44688b) (leaf 0x1468dc)) (leaf 0x1ee3cc6b877))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(inc h 20 3 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 85 [86, 87, 21] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 34 6 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 27 0 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩,⟨⟨(up h 61 [57, 53, 29] (by decide)),(prev h 41 7 (by decide))⟩,(up h 119 [127, 103, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(prev h 23 6 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(inc h 9 3 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨⟨(up h 56 [52, 64, 40] (by decide)),(inc h 38 6 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(prev h 0 2 (by decide))⟩,(up h 81 [83, 89, 65] (by decide))⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(inc h 30 3 (by decide))⟩,(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 51] (by decide)),(prev h 15 7 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩,⟨⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 123 [121, 107, 59] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1f63cc6d87b)) (.fork (leaf 0x15e27c4788b) (leaf 0x1488e0))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0xeddd4254)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0xb6d66234)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x139842)) (leaf 0x1fa3746d89d)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x7e0ec1b833)) (.fork (leaf 0x13a26c4681d) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x108e0a264)) (leaf 0x1a233c64851))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0xd5da4346)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0xf21d439855) (leaf 0x13b66f4dc)) (leaf 0x1f23a473869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x14620c11803)) (.fork (leaf 0x1ae27c4b817) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xfc5f13e0)) (leaf 0x1b633c6588b))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0xc758723e)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0x12fe5827a)) (leaf 0x1da39462865)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1be36c4f89b)) (leaf 0x1822844f89d)) (.fork (.fork (leaf 0x1ca19422825) (leaf 0x1358ba)) (leaf 0x1b235c6a859))) (.fork (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x12789e)) (leaf 0x17a2ec5689d)) (.fork (.fork (leaf 0x18624c41803) (leaf 0x1448d8)) (leaf 0x1e638c59873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 125 [121, 109, 61] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(inc h 17 5 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(inc h 1 7 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 25 3 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(prev h 10 6 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 58 [57, 60, 42] (by decide)),(prev h 39 6 (by decide))⟩,(up h 116 [115, 124, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(prev h 21 6 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(inc h 6 5 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(inc h 36 4 (by decide))⟩,(up h 114 [118, 98, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 15] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 121 [113, 89, 57] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x5602c)) (.fork (leaf 0x13625c49883) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0xf55e3258)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0xbfd782ee)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x13b8c6)) (leaf 0x2023846e8a1)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x2023e440879)) (.fork (leaf 0x17e2844f897) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xd619431823) (leaf 0x10de14266)) (leaf 0x3d06c0d51a43104a054))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xdcdb224a)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0x1021e434839) (leaf 0x141e7c4f6)) (leaf 0x10e1ed))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x4207c0e81b)) (.fork (leaf 0x13e2744d88b) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1025fd3f8)) (leaf 0x1de344678c7))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0xced96242)) (leaf 0x2f8580af1542984702e)) (.fork (.fork (leaf 0x1021c437869) (leaf 0x136e6627e)) (leaf 0x3d8770e81ce31853066)))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1ba36c668cb)) (leaf 0x14227448821)) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x11862926c)) (leaf 0x3e86f0db1a43284d05a))) (.fork (.fork (.fork (leaf 0xca15426845) (leaf 0xe6dc638a)) (leaf 0x37c3f8600bf1742d84f03e)) (.fork (.fork (leaf 0x3285509a11c2304580a) (leaf 0x14ce92522)) (leaf 0x1fe3dc798d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(inc h 19 6 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(prev h 4 4 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 112 [110, 128, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 26 6 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(inc h 12 6 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 60 [64, 52, 28] (by decide)),(prev h 41 5 (by decide))⟩,(bitC h 53 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 23 4 (by decide))⟩,(up h 103 [104, 99, 119] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(inc h 8 6 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨⟨(up h 56 [55, 52, 64] (by decide)),(inc h 38 4 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 29 6 (by decide))⟩,(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 50] (by decide)),(prev h 15 5 (by decide))⟩,(low h 95 [96, 93, 91, 79, 127, 31] (by decide))⟩,⟨⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 44 6 (by decide))⟩,(up h 123 [121, 127, 107] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x2023e460881)) (.fork (leaf 0x14224446889) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xf15db256)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0xbbd702de)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0xde1b43582b) (leaf 0x13a8c4)) (leaf 0x1be36c6b85f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0xa213c2684b)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x10218428821) (leaf 0x10ae0e41a)) (leaf 0x1ba3646a8c5))) (.fork (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0xd9dac248)) (leaf 0x1e62ec598a3)) (.fork (.fork (leaf 0xf21dc33837) (leaf 0x13ee76282)) (leaf 0x1d239464869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x13a2340e80d)) (.fork (leaf 0x1b22644b889) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xff5f73ec)) (leaf 0x1ba3446684d))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0xcad8e240)) (leaf 0x1de2fc578a7)) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x133e6027c)) (leaf 0x1ee3bc748e7)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1f63cc5d8b3)) (leaf 0x14227c48821)) (.fork (.fork (leaf 0xd219c31827) (leaf 0x11562326a)) (leaf 0x1b235464859))) (.fork (.fork (.fork (leaf 0xc614c21803) (leaf 0xe45c124e)) (leaf 0x1822fc5789f)) (.fork (.fork (leaf 0x11e23445883) (leaf 0x149e8c288)) (leaf 0x1ea3cc6a875))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 18 5 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(prev h 3 3 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(up h 53 [54, 55, 21] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 111 [109, 107, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(prev h 25 7 (by decide))⟩,(up h 106 [108, 110, 98] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 61] (by decide)),(inc h 11 7 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨⟨(up h 59 [60, 51, 27] (by decide)),(inc h 40 6 (by decide))⟩,(up h 116 [114, 100, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(prev h 22 5 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(inc h 7 5 (by decide))⟩,(up h 87 [83, 95, 119] (by decide))⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(inc h 37 5 (by decide))⟩,(up h 115 [116, 119, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 80 [79, 72, 16] (by decide))⟩,⟨⟨(up h 51 [52, 49, 19] (by decide)),(inc h 28 7 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩,⟨⟨⟨(up h 33 [41, 49, 1] (by decide)),(inc h 14 7 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩,⟨⟨(up h 69 [70, 71, 65] (by decide)),(inc h 43 7 (by decide))⟩,(up h 122 [121, 106, 58] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x2102202402803004)) (.fork (leaf 0x16a2744a815) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0xf95eb25a)) (leaf 0x1d236464889))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0xc357f2fc)) (leaf 0x1622b45288d)) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x12be50278)) (leaf 0x1e639471863)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x17a2d44e895)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x2b7))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x110619430)) (leaf 0x3d86f0d81ae3484b056))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xdf5b736c)) (leaf 0x1722d44c839)) (.fork (.fork (leaf 0x1021fc3785f) (leaf 0x144e82502)) (leaf 0x2023c4688b1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x15a29416825)) (.fork (leaf 0x1b627c4d893) (leaf 0x151872))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x105603262)) (leaf 0x3b86f0d019e3286304e))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xd259d338)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0x1e61dc39863) (leaf 0x140850)) (leaf 0x1d239c728c9)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0xb2d5e2ba)) (leaf 0x16a2b4548a5)) (.fork (.fork (leaf 0xe21a433849) (leaf 0x11c63126e)) (leaf 0x1c23746d8cd))) (.fork (.fork (.fork (leaf 0xb214424809) (leaf 0xe9dcc252)) (leaf 0x19a324628c3)) (.fork (.fork (leaf 0x19a2b44e88d) (leaf 0x150e9a28c)) (leaf 0x1ee35c5b877))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(inc h 20 7 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(prev h 5 4 (by decide))⟩,(up h 86 [88, 82, 70] (by decide))⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(inc h 35 3 (by decide))⟩,(up h 113 [114, 121, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(prev h 27 4 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(prev h 13 4 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨⟨(up h 63 [64, 55, 47] (by decide)),(prev h 42 4 (by decide))⟩,(up h 120 [128, 104, 88] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 24 3 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(prev h 9 6 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(up h 57 [59, 49, 121] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 116 [115, 114, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(prev h 0 6 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(inc h 30 7 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩,⟨⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 16 4 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩,⟨⟨(up h 70 [78, 86, 102] (by decide)),(inc h 45 7 (by decide))⟩,(up h 123 [107, 91, 59] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x2023e46c8b9)) (.fork (leaf 0x15e2444788b) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xeb5cf252)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0x2482901a02c05009411004) (leaf 0xb4561234)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0xf21a433849) (leaf 0x11de34270)) (leaf 0x1fa3746d8d5)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0xda1ac1682b)) (.fork (leaf 0x17627c4d81b) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x106605262)) (leaf 0x1e2344678cd))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x123896)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0x1e61cc31853) (leaf 0x13a66d280)) (leaf 0x1e23a4738c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x640a813024043084)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xfadee25c)) (leaf 0x1b633c668cb))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0xc4d82302)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x12d653278)) (leaf 0x1da39471865)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x17e2dc4f897)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x2bd))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x11161b268)) (leaf 0x3d86f0d81ae34863096))) (.fork (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xe05b924c)) (leaf 0x1762cc5583b)) (.fork (.fork (leaf 0x2022043f879) (leaf 0x145e84286)) (leaf 0x1f63dc79873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 16 7 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 26, 2, 82] (by decide)),(inc h 1 2 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(inc h 31 3 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(inc h 24 5 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 57 [49, 41, 121] (by decide)),(inc h 39 4 (by decide))⟩,(up h 116 [115, 120, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 21 3 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(prev h 5 7 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(inc h 35 6 (by decide))⟩,(up h 114 [113, 118, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 27 6 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 15] (by decide)),(inc h 13 6 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩,⟨⟨(up h 64 [63, 60, 128] (by decide)),(inc h 42 6 (by decide))⟩,(up h 121 [123, 125, 57] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x85)) (.fork (leaf 0x16228448889) (leaf 0x14a864))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x12c828)) (leaf 0x1ce33c638c3))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0xbd5732e4)) (leaf 0x1622a452889)) (.fork (.fork (leaf 0xde1ac3184b) (leaf 0x125643484)) (leaf 0x1fe37c6d89f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1a233c2884f)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x10c611266)) (leaf 0x1b23544a855))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xdb5af24a)) (leaf 0x1722d4598a5)) (.fork (.fork (leaf 0xfe1dc33837) (leaf 0x1428d4)) (leaf 0x1fa3b4728ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x420740c815)) (.fork (leaf 0x1b22644a889) (leaf 0x16bed029c))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x1005f93f0)) (leaf 0x1da3346284d))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x121812)) (leaf 0x3b85f0af1542984702e)) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x1346614c0)) (leaf 0x1ee3a473867)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1ea3946a8c5)) (leaf 0x1822844e899)) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0x1368bc)) (leaf 0x1f637c6e8db))) (.fork (.fork (.fork (leaf 0xca13422843) (leaf 0x1288a0)) (leaf 0x17e2dc5789f)) (.fork (.fork (leaf 0x19623445883) (leaf 0x14be9028a)) (leaf 0x1fa3d46a8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(prev h 3 6 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩,⟨⟨(up h 53 [55, 49, 37] (by decide)),(prev h 33 4 (by decide))⟩,(up h 111 [109, 127, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 26 3 (by decide))⟩,(up h 106 [108, 74, 42] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(inc h 12 3 (by decide))⟩,(up h 90 [89, 92, 82] (by decide))⟩,⟨⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 118 [114, 126, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(prev h 22 7 (by decide))⟩,(up h 102 [98, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(pinD h 8 0 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(prev h 37 6 (by decide))⟩,(up h 115 [116, 123, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 109 [110, 111, 125] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 50] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩,⟨⟨(up h 69 [70, 65, 101] (by decide)),(inc h 44 4 (by decide))⟩,(up h 122 [126, 106, 90] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x2023f4768dd)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xa213425845) (leaf 0xeedd63aa)) (leaf 0x1ca35462845))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0xb8569236)) (leaf 0x1ce2dc538a3)) (.fork (.fork (leaf 0x1d21e434865) (leaf 0x121e3c272)) (leaf 0x1c237c6d8d7)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x20230440841)) (.fork (leaf 0x13a2544681d) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x109e0c264)) (leaf 0x1e234467891))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0x124898)) (leaf 0x1762d459833)) (.fork (.fork (leaf 0xea1cc32855) (leaf 0x1418d2)) (leaf 0x1e23a4728a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1322240c809)) (.fork (leaf 0x10d197) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x12f82e)) (leaf 0x1da3346584d))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0xc8589310)) (leaf 0x1622bc5388f)) (.fork (.fork (leaf 0x1da1b42682d) (leaf 0x13165b27a)) (leaf 0x3d0740e51c431052064)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1de39c578a7)) (leaf 0x1822844f899)) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x113e2043e)) (leaf 0x1f23646b8c9))) (.fork (.fork (.fork (leaf 0x10210418821) (leaf 0xe2dbe37a)) (leaf 0x17a2d45689d)) (.fork (.fork (leaf 0x15224444809) (leaf 0x148689510)) (leaf 0x1f23d4798b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(prev h 17 7 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(inc h 2 3 (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(inc h 32 4 (by decide))⟩,(up h 111 [112, 109, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 25 5 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 40 1 (by decide))⟩,(up h 116 [114, 120, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 102 [101, 118, 38] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(prev h 6 7 (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩,⟨⟨(up h 54 [38, 22, 118] (by decide)),(inc h 36 7 (by decide))⟩,(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 80 [79, 76, 96] (by decide))⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 28 4 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩⟩,⟨⟨⟨(up h 32 [24, 16, 64] (by decide)),(prev h 14 4 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨⟨(up h 68 [72, 84, 4] (by decide)),(prev h 43 4 (by decide))⟩,(up h 122 [121, 124, 90] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x5d03a)) (.fork (leaf 0x1aa2d44a893) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x12d8aa)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0xc157b2f4)) (leaf 0x15e2b45588b)) (.fork (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x12964b276)) (leaf 0x1ce394718c3)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x17a2b44e88d)) (.fork (leaf 0x17e27c4d897) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0xe619431823) (leaf 0x10e615428)) (leaf 0x3d06e0d81aa34862054))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0xdd5b3364)) (leaf 0x1822e45a899)) (.fork (.fork (leaf 0xfe1ec3583b) (leaf 0x142e7e284)) (leaf 0x1de39c6786f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x13e2744d81b) (leaf 0x150870))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1035ff260)) (leaf 0x3b86f0cf1943184704e))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x122894)) (leaf 0x1622bc56891)) (.fork (.fork (leaf 0x1021c436851) (leaf 0x1376674cc)) (leaf 0x3d8770e81ce38853066)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1ee3cc738e3)) (leaf 0x15629c51883)) (.fork (.fork (leaf 0xe21a433865) (leaf 0x1378be)) (leaf 0x3e86f0dc1b63484d05a))) (.fork (.fork (.fork (leaf 0xce13c24847) (leaf 0xe7dc8250)) (leaf 0x3045f0bc1702c050040)) (.fork (.fork (leaf 0x19a2744688b) (leaf 0x14685c)) (leaf 0x1ee3cc6b8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(prev h 4 7 (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 34 5 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 79 [77, 75, 95] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(prev h 26 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(prev h 12 7 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨⟨(up h 61 [63, 53, 29] (by decide)),(inc h 41 7 (by decide))⟩,(up h 119 [115, 103, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 23 6 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨⟨(up h 56 [54, 64, 40] (by decide)),(prev h 38 5 (by decide))⟩,(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 81 [83, 85, 65] (by decide))⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 30 1 (by decide))⟩,(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 15 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 123 [121, 107, 91] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x19e2bc4888f) (leaf 0x148860))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xed5d3254)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0xb6565234)) (leaf 0x1ce2bc548a7)) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x11fe38270)) (leaf 0x1ba36c6689d)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1622bc1882f)) (.fork (leaf 0x1422744d895) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x1328b4)) (leaf 0x1e2344678c9))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0xd5da4246)) (leaf 0x16e2d459833)) (.fork (.fork (leaf 0xf21d439865) (leaf 0x13b66f280)) (leaf 0x1f23a4738a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x12620c09803)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x164ec2582))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xfbdf03de)) (leaf 0x1b633c658c3))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0xc6d8623e)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0x1da1b43584d) (leaf 0x12f65727a)) (leaf 0x1d239462865)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ba36c4e89b)) (leaf 0x14227c4e891)) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0x13583a)) (leaf 0x1b235c6a899))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x12781e)) (leaf 0x17a2ec5a89d)) (.fork (.fork (leaf 0x18622c41803) (leaf 0x144858)) (leaf 0x1f63cc59873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 17 4 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(inc h 1 6 (by decide))⟩,(up h 83 [84, 87, 115] (by decide))⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(inc h 31 7 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(inc h 10 6 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨⟨(up h 58 [57, 60, 50] (by decide)),(inc h 39 6 (by decide))⟩,(up h 116 [115, 124, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 21 5 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(inc h 6 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(up h 54 [53, 38, 118] (by decide)),(inc h 36 3 (by decide))⟩,(up h 114 [116, 98, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 121 [125, 89, 57] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x4f01e)) (.fork (leaf 0x13625449883) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xf4de2258)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0xbf57723a)) (leaf 0x1d22e454889)) (.fork (.fork (leaf 0xd618c2582b) (leaf 0x13b846)) (leaf 0x2023846e8d1)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x2023c440871)) (.fork (leaf 0x14227c4d81f) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xd619431843) (leaf 0x10d613424)) (leaf 0x3d06e0d51a43104a054))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xdc5b1360)) (leaf 0x1ee2dc53837)) (.fork (.fork (leaf 0x1021e43a869) (leaf 0x141e7c284)) (leaf 0x3d83f0780ed1d43906606c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x13e25c0f817)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1025fd260)) (leaf 0x1da3344684d))) (.fork (.fork (.fork (leaf 0x106131) (leaf 0xce595242)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0x108a0f) (leaf 0x13666527e)) (leaf 0x3d8770e71c431853066)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1a233c668cb)) (leaf 0x1c22844e891)) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x117e2826c)) (leaf 0x1f637c6d89b))) (.fork (.fork (.fork (leaf 0xca15424845) (leaf 0xe6dc6250)) (leaf 0x17e2bc4f83f)) (.fork (.fork (leaf 0x1962ac45883) (leaf 0x14ce9228a)) (leaf 0x1fe3dc798e7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(inc h 19 5 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(inc h 4 3 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨⟨(up h 53 [49, 37, 21] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 112 [110, 104, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 79 [80, 77, 15] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(prev h 26 5 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(prev h 12 5 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩,⟨⟨(up h 60 [58, 64, 52] (by decide)),(inc h 41 5 (by decide))⟩,(low h 118 [117, 120, 114, 126, 102, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 23 4 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(bitC h 23 0 2 (by decide)),(inc h 8 5 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(conC h 3 (by decide)),(inc h 38 3 (by decide))⟩,(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 80 [78, 72, 112] (by decide))⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 29 5 (by decide))⟩,(up h 109 [111, 125, 77] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 15 5 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩,⟨⟨(up h 69 [65, 85, 101] (by decide)),(inc h 44 6 (by decide))⟩,(up h 123 [121, 127, 115] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x2023fc60881)) (.fork (leaf 0x1a224447889) (leaf 0x159eac292))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xf0dda256)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0xba56d236)) (leaf 0x15229c52889)) (.fork (.fork (leaf 0x105169) (leaf 0x13a844)) (leaf 0x1be36c6b89f)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0xde19c27847)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x1021842c851) (leaf 0x10ae0e264)) (leaf 0x10e1d1))) (.fork (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0xd95ab248)) (leaf 0x1e62dc59893)) (.fork (.fork (leaf 0xf21dc39837) (leaf 0x13e675282)) (leaf 0x1f23a472869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0xba1340e80d)) (.fork (leaf 0x1722644b889) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xe615429813) (leaf 0xff5f725e)) (leaf 0x1da374688cd))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0xca58d240)) (leaf 0x1de2fc578ab)) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x13365f4bc)) (leaf 0x1d239c718a7)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1ee3cc5b8b3)) (leaf 0x1c22844f891)) (.fork (.fork (leaf 0xee1a433863) (leaf 0x114e22442)) (leaf 0x1b235c4c859))) (.fork (.fork (.fork (leaf 0xa612c21803) (leaf 0xe3dc037e)) (leaf 0x1822fc5b8af)) (.fork (.fork (leaf 0x1922a444809) (leaf 0x14968b514)) (leaf 0x1ea3cc6a8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 18 4 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(inc h 2 7 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩,⟨⟨(bitC h 51 0 2 (by decide)),(pinD h 33 0 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(inc h 25 7 (by decide))⟩,(bitC h 39 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 13] (by decide)),(inc h 11 6 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨⟨(up h 59 [60, 57, 27] (by decide)),(inc h 40 5 (by decide))⟩,(up h 116 [114, 124, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 22 5 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(inc h 7 4 (by decide))⟩,(up h 87 [85, 95, 119] (by decide))⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(prev h 37 4 (by decide))⟩,(up h 115 [116, 113, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 80 [79, 72, 112] (by decide))⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(prev h 28 6 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩,⟨⟨⟨(up h 33 [37, 41, 1] (by decide)),(prev h 14 6 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩,⟨⟨(up h 68 [84, 100, 4] (by decide)),(prev h 43 6 (by decide))⟩,(up h 122 [121, 106, 90] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10910d) (leaf 0x7506a)) (.fork (leaf 0x1aa2d44e895) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0xf8dea25a)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0xc357f23c)) (leaf 0x1da2b45582d)) (.fork (.fork (leaf 0xe21b435865) (leaf 0x13c8c8)) (leaf 0x1e6394718a3)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1de33c5788f)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x2b5))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x110619268)) (leaf 0x3d86c0d71a43184b056))) (.fork (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0xdf5b724c)) (leaf 0x1f22e45a899)) (.fork (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x144e82286)) (leaf 0x2023c4748d1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0xda19416825)) (.fork (leaf 0x1762744d81b) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x131832)) (leaf 0x378680cf1943184704e))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xd1d9c336)) (leaf 0x1622bc48831)) (.fork (.fork (leaf 0x1e61d439853) (leaf 0x1386694d0)) (leaf 0x1f23a4738e5)))) (.fork (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0xb255d2b8)) (leaf 0x1ca2d4528a3)) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x11be3026e)) (leaf 0x1c23746d8d5))) (.fork (.fork (.fork (leaf 0xa212422809) (leaf 0xe95cb252)) (leaf 0x388690ca18c31061842)) (.fork (.fork (leaf 0x19a2b44888d) (leaf 0x15069928c)) (leaf 0x1ee39c6b877))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 5 0 4 (by decide)),(filled h 52 (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(inc h 20 6 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(inc h 5 4 (by decide))⟩,(up h 86 [85, 118, 22] (by decide))⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 113 [114, 121, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(inc h 27 4 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 94] (by decide)),(inc h 13 4 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 42 4 (by decide))⟩,(up h 120 [116, 128, 104] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(pinD h 24 0 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(prev h 9 5 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨⟨(up h 57 [58, 41, 121] (by decide)),(prev h 38 7 (by decide))⟩,(up h 116 [115, 114, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(prev h 0 5 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 30 6 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 16 3 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨⟨(up h 70 [72, 86, 102] (by decide)),(inc h 45 6 (by decide))⟩,(up h 123 [115, 107, 59] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1fa3ec798db)) (.fork (leaf 0x15e27c4888f) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x12a8a4)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0xb5563234)) (leaf 0x1ca2d452825)) (.fork (.fork (leaf 0x1d21e434867) (leaf 0x11ee36270)) (leaf 0x1ba36c6a85d)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1b62ec4d893) (leaf 0x152874))) (.fork (.fork (leaf 0xc21742681d) (leaf 0x107607262)) (leaf 0x1a233c66851))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0xd4da2246)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0x1e61cc29833) (leaf 0x13ae6e280)) (leaf 0x1e23a473869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1ae27c4b893) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xfb5ef3dc)) (leaf 0x1b6334658c3))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x11f88e)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x13d84a)) (leaf 0x1da3a4728c5)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1ee35c5b897)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x63e))) (.fork (.fork (leaf 0x1ca19431825) (leaf 0x111e1c268)) (leaf 0x1b235c6a8c9))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xe0dba24c)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (.fork (leaf 0x12622c41803) (leaf 0x146685286)) (leaf 0x1f63cc718b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(inc h 1 4 (by decide))⟩,(up h 82 [90, 114, 18] (by decide))⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(inc h 31 5 (by decide))⟩,(up h 110 [109, 106, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 24 7 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(inc h 10 4 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 57 [41, 25, 121] (by decide)),(inc h 39 5 (by decide))⟩,(up h 116 [115, 120, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(prev h 21 4 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(pinD h 6 1 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 114 [116, 118, 98] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(finish h)⟩⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(inc h 27 7 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(inc h 13 7 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 65 [69, 73, 1] (by decide)),(inc h 42 7 (by decide))⟩,(up h 121 [125, 113, 89] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x87)) (.fork (leaf 0x1a22c448889) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xde14427847) (leaf 0xf3de0258)) (leaf 0x1ce35c678c7))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x11d80a)) (leaf 0x1722c454889)) (.fork (.fork (leaf 0xde1ac2582b) (leaf 0x126645274)) (leaf 0x1be35c6785f)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0xda1ac32863)) (.fork (leaf 0x14227c4d897) (leaf 0x15687c))) (.fork (.fork (leaf 0xce19431823) (leaf 0x10ce12422)) (leaf 0x1ea3746a855))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xdbdb035e)) (leaf 0x17e2dc59897)) (.fork (.fork (leaf 0x106a0b) (leaf 0x14167b284)) (leaf 0x1da3945686d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x13a2540e815)) (.fork (leaf 0x1b22844c889) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x1308b0)) (leaf 0x1da3746684d))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0xcd593242)) (leaf 0x3b85f0b015e2a84702e)) (.fork (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0x134e624c2)) (leaf 0x1d239c63867)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1de39c678c7)) (leaf 0x1422744c821)) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x11762726c)) (leaf 0x1f63746d89b))) (.fork (.fork (.fork (leaf 0xaa13424845) (leaf 0xe65c5250)) (leaf 0x17e2dc4f83f)) (.fork (.fork (leaf 0x15623c45883) (leaf 0x14c69128a)) (leaf 0x1ea3945a875))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(inc h 19 3 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨⟨(up h 53 [55, 37, 21] (by decide)),(inc h 33 6 (by decide))⟩,(up h 111 [107, 103, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(prev h 26 4 (by decide))⟩,(up h 106 [110, 122, 42] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(prev h 12 4 (by decide))⟩,(up h 91 [89, 95, 75] (by decide))⟩,⟨⟨(conC h 2 (by decide)),(inc h 41 4 (by decide))⟩,(up h 118 [114, 86, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(inc h 8 3 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(prev h 37 7 (by decide))⟩,(up h 115 [116, 99, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 29 4 (by decide))⟩,(up h 109 [110, 125, 77] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 15 4 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩,⟨⟨(up h 69 [71, 65, 85] (by decide)),(inc h 44 5 (by decide))⟩,(up h 122 [114, 90, 58] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x12223c46889) (leaf 0x149862))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x12b8a6)) (leaf 0x1ae324638c3))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0xb956b236)) (leaf 0x16e2bc53827)) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x122e3e272)) (leaf 0x1be36c6b8cf)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0xda19426845)) (.fork (leaf 0x1ba2744681d) (leaf 0x154878))) (.fork (.fork (leaf 0x10815f) (leaf 0x10a60d264)) (leaf 0x1a233c48851))) (.fork (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0xd85a9248)) (leaf 0x1e62d459893)) (.fork (.fork (leaf 0xfa1d432855) (leaf 0x13de74282)) (leaf 0x1f23a4728c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x19222424809)) (.fork (leaf 0x13225c4a889) (leaf 0x1686c929a))) (.fork (.fork (leaf 0x107151) (leaf 0xfedf625e)) (leaf 0x1ba344668c5))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x120890)) (leaf 0x1de2c45782f)) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x132e5e27c)) (leaf 0x3d0760e81ca38852064)))) (.fork (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1722dc5a8b3)) (leaf 0x14227c4c821)) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x114621440)) (leaf 0x1f23646b899))) (.fork (.fork (.fork (leaf 0xc611421803) (leaf 0xe35bf37c)) (leaf 0x17a2d45683d)) (.fork (.fork (leaf 0x15226444809) (leaf 0x148e8a512)) (leaf 0x1ea3cc728d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(inc h 2 5 (by decide))⟩,(up h 83 [87, 91, 19] (by decide))⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(inc h 32 6 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(bitC h 46 0 3 (by decide)),(inc h 25 6 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 61] (by decide)),(inc h 11 4 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨⟨(up h 58 [62, 50, 42] (by decide)),(inc h 40 4 (by decide))⟩,(up h 116 [114, 124, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(bitC h 39 0 3 (by decide)),(inc h 22 4 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 87 [88, 119, 23] (by decide))⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(inc h 37 3 (by decide))⟩,(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 80 [79, 76, 16] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 28 5 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 49, 1] (by decide)),(prev h 14 5 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩,⟨⟨(up h 68 [76, 84, 4] (by decide)),(prev h 43 5 (by decide))⟩,(up h 122 [121, 114, 106] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x72064)) (.fork (leaf 0x1aa2744c895) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xde17c27847) (leaf 0xf7de825a)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x11e88c)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x12a64d276)) (leaf 0x1ce39471863)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x17e27c4d81f) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x1348b8)) (leaf 0x3d86f0d71a43184b056))) (.fork (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x12689c)) (leaf 0x1f22e45a8a9)) (.fork (.fork (leaf 0x1f61ec3583b) (leaf 0x143856)) (leaf 0x1de33c5786f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1422741081d)) (.fork (leaf 0x1b62744d88b) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x103e00260)) (leaf 0x3b86f0d019e3284704e))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0xd159b244)) (leaf 0x1622bc56831)) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x137e684ce)) (leaf 0x3d8770e81ce388630a6)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0xb155b2b4)) (leaf 0x1662ac51883)) (.fork (.fork (leaf 0xd219c32849) (leaf 0x11ae2e26e)) (leaf 0x3e86f0dc1b63486505a))) (.fork (.fork (.fork (leaf 0x18e13c23843) (leaf 0x129822)) (leaf 0x19631461883)) (.fork (.fork (leaf 0x15a2744888d) (leaf 0x14f69728c)) (leaf 0x1fe3dc738b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(inc h 20 4 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 34 7 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 27 1 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 62] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨⟨(up h 61 [53, 29, 125] (by decide)),(pinD h 42 0 (by decide))⟩,(up h 119 [103, 87, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 23 7 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(inc h 9 4 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 38 6 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(prev h 0 3 (by decide))⟩,(up h 81 [85, 89, 65] (by decide))⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 30 4 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 99] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩,⟨⟨(up h 70 [72, 78, 86] (by decide)),(inc h 45 4 (by decide))⟩,(up h 123 [127, 115, 91] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1f636c5d87b)) (.fork (leaf 0x19e27c4788b) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xee5d5254)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x11b806)) (leaf 0x16e2bc538a3)) (.fork (.fork (leaf 0xf21a432849) (leaf 0x1398c2)) (leaf 0x1ba3546689d)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0xf61cc1d833)) (.fork (leaf 0x1ba2844e81d) (leaf 0x153876))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x10960b264)) (leaf 0x1c234467891))) (.fork (.fork (.fork (leaf 0xf20e41b819) (leaf 0xd65a5348)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0xfa1d439865) (leaf 0x13be70280)) (leaf 0x1d239c64869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x18620c21803)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xfcdf225c)) (leaf 0x1b633c6584b))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0xc758730c)) (leaf 0x1622bc558a7)) (.fork (.fork (leaf 0xda1942682d) (leaf 0x13065927a)) (leaf 0x3d0760e81ca31052064)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1f636c5d89b)) (leaf 0x1c22844f89d)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x11361f26a)) (leaf 0x1c23646b899))) (.fork (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0xe25bd24e)) (leaf 0x1822f45a8ad)) (.fork (.fork (leaf 0x18628c41803) (leaf 0x147e88288)) (leaf 0x3e87b0f41e638869072))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 17 6 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 25 4 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 60] (by decide)),(prev h 10 7 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 58 [57, 62, 50] (by decide)),(inc h 39 7 (by decide))⟩,(up h 116 [115, 100, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 21 7 (by decide))⟩,(up h 101 [103, 109, 37] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(prev h 6 5 (by decide))⟩,(up h 87 [88, 85, 83] (by decide))⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(inc h 36 5 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 28 3 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 95] (by decide)),(inc h 14 3 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩,⟨⟨(up h 65 [81, 97, 1] (by decide)),(inc h 43 3 (by decide))⟩,(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x5a034)) (.fork (leaf 0x16626c49883) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xf5de4258)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0xc05792f0)) (leaf 0x15e2b4558a3)) (.fork (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x128649276)) (leaf 0x2023846c8d1)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x2023f44087d)) (.fork (leaf 0x1be2fc5089f) (leaf 0x15787e))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x10de14426)) (leaf 0x3d06e0d81aa3484a054))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xdcdb2362)) (leaf 0x1722dc5a8a9)) (.fork (.fork (leaf 0xfa1ec3983b) (leaf 0x14267d284)) (leaf 0x1e23bc678af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x17627c4e89b) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x102dfe260)) (leaf 0x1de33c6384f))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0xcf597242)) (leaf 0x1622bc568a9)) (.fork (.fork (leaf 0x1021c437851) (leaf 0x136e664ca)) (leaf 0x3d8740e71c431853066)))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1be36c678cb)) (leaf 0x1822844e821)) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x118e2a26c)) (leaf 0x3e86e0db1a43284d05a))) (.fork (.fork (.fork (leaf 0x18a15426845) (leaf 0xe75c7250)) (leaf 0x1161bf)) (.fork (.fork (leaf 0x15a2444688b) (leaf 0x14d69328a)) (leaf 0x1ee3cc738d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(inc h 19 7 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(prev h 4 5 (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩,⟨⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 34 3 (by decide))⟩,(up h 112 [108, 104, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(prev h 26 6 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(prev h 12 6 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨⟨(up h 61 [62, 57, 29] (by decide)),(inc h 41 6 (by decide))⟩,(up h 119 [120, 103, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 23 5 (by decide))⟩,(up h 103 [99, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(inc h 8 7 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨⟨(up h 56 [55, 64, 40] (by decide)),(prev h 38 4 (by decide))⟩,(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 80 [78, 96, 16] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 29 7 (by decide))⟩,(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 98] (by decide)),(inc h 15 6 (by decide))⟩,(bitC h 30 1 4 (by decide))⟩,⟨⟨(up h 70 [69, 72, 86] (by decide)),(inc h 44 7 (by decide))⟩,(up h 123 [121, 115, 107] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x2023c460881)) (.fork (leaf 0x16224446889) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xf1ddc256)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0xbc5712e0)) (leaf 0x1722a453889)) (.fork (.fork (leaf 0xf61b435863) (leaf 0x124e42274)) (leaf 0x1fe37c6d8cf)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0xda1ac2684b)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x15587a))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x133836)) (leaf 0x1ba3646a855))) (.fork (.fork (.fork (leaf 0x760cc1581b) (leaf 0x12581a)) (leaf 0x1e62ec59893)) (.fork (.fork (leaf 0xfe1dc39837) (leaf 0x13f677282)) (leaf 0x1d239454869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0xda1341680d)) (.fork (leaf 0x1422644a889) (leaf 0x14e86c))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0xffdf825e)) (leaf 0x1da3446684d))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0xcb58f240)) (leaf 0x15e29c4782f)) (.fork (.fork (leaf 0x1de1bc35867) (leaf 0x133e604be)) (leaf 0x1de3a4738c7)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1ba354668c5)) (leaf 0x1822844f821)) (.fork (.fork (leaf 0x1ce1dc33863) (leaf 0x115623444)) (leaf 0x1b23544c859))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xe45c1380)) (leaf 0x17e2ec5789f)) (.fork (.fork (leaf 0x13623445883) (leaf 0x149e8c516)) (leaf 0x1f23d46a8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 18 6 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(prev h 3 4 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩,⟨⟨(up h 53 [54, 49, 61] (by decide)),(inc h 33 3 (by decide))⟩,(up h 111 [109, 103, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 106 [108, 110, 42] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 13] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨⟨(up h 59 [57, 63, 27] (by decide)),(inc h 40 7 (by decide))⟩,(up h 116 [114, 84, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(inc h 22 6 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(inc h 7 6 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩,⟨⟨(up h 55 [53, 51, 119] (by decide)),(prev h 37 5 (by decide))⟩,(up h 115 [116, 119, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 80 [79, 96, 16] (by decide))⟩,⟨⟨(up h 51 [49, 59, 115] (by decide)),(prev h 28 7 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(prev h 14 7 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩,⟨⟨(up h 69 [70, 65, 77] (by decide)),(prev h 43 7 (by decide))⟩,(up h 122 [124, 106, 90] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x610a212422843084)) (.fork (leaf 0x1aa2d44a815) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x12e82c)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0xc3d802fe)) (leaf 0x1da2c45688d)) (.fork (.fork (leaf 0xfa1b435865) (leaf 0x12c651278)) (leaf 0x1e639c718c3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1ba3544e895)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x2b9))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x110e1a268)) (leaf 0x3786c0d71a43184b056))) (.fork (.fork (.fork (leaf 0x17a0f41681d) (leaf 0xdfdb824c)) (leaf 0x1f22e45a839)) (.fork (.fork (leaf 0x1021fc3783f) (leaf 0x145683286)) (leaf 0x1f63dc798e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0xee19c1b827)) (.fork (leaf 0x1b627c4d88b) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x105e04262)) (leaf 0x3b86f0d019e3286308e))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xd2d9e33a)) (leaf 0x1822c456831)) (.fork (.fork (leaf 0x1e61dc39853) (leaf 0x1408d0)) (leaf 0x1d239c728a9)))) (.fork (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0xb355f2bc)) (leaf 0x1ca2b4548a5)) (.fork (.fork (leaf 0xe21a433829) (leaf 0x138840)) (leaf 0x1c23746d89d))) (.fork (.fork (.fork (leaf 0xd214424809) (leaf 0xea5cd252)) (leaf 0x1aa324628c3)) (.fork (.fork (leaf 0x15a2744680d) (leaf 0x14785e)) (leaf 0x2023e47b8e9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(pinD h 21 0 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(prev h 5 5 (by decide))⟩,(up h 86 [88, 70, 118] (by decide))⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(inc h 35 4 (by decide))⟩,(up h 113 [115, 121, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 27 5 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 94] (by decide)),(inc h 13 5 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩,⟨⟨(up h 63 [64, 55, 31] (by decide)),(inc h 42 5 (by decide))⟩,(up h 121 [123, 125, 113] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 24 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(prev h 9 7 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨⟨(up h 57 [59, 41, 121] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 116 [115, 114, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(prev h 0 7 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩⟩,⟨⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 16 5 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩,⟨⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 124 [123, 128, 116] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x123e08982e688f7173c2ea884688d31a14340835088cf20cc1da8177028e068a232c4a11051118e3898719108d1176363845c88c31c0c37d884688bf1114357845d8d960d4221ec42f087a116e104832488b301b40bd4457819603341a641839062060c43f817e88a301b43f98830889304542d5806d074a05ea222c8350d560b14357443d905210bc144832503c20862217c8290512018c055442d84b60964192442b848609241a64427996e331a1e3c3c7163110961e38b1688470f1c58a4421878e2c4a20fc3c716210de61bc8a2e883b0de4516441b86f228aa20cc3791451105e1bc8a26871b0e34510440f871a287a204c38d143910161c68a1a88070e3450c439b8736280a1fcc39b14010fce1cd89fe87d70e6c4fe43e9873627ea1f3c00b13e50f961d6899a87c70eb44cc43e1875a265a1efc3ad13290f760ad8978874f0e9c4b443db874e259a1d4c3a912b50ee61d489588717252c1dc838b12790f661dc893887af209c228410190420402024c825009107c60f88613106d0f5637788ef0de50f4e102833687a31c5c37643cf8ada22ec2b543cd8ade13f42a543cb800e173c2da85f28793136426d884680ef01dc19243c7961a000458743c5940a141450343c380c6017a1dfc82d0a9a152c335821707fe00d4414402b843200ac11043af905a152c4598548875725c44b9839f887a20ba1cdc9f706ca27e21c6ca15142e045628b8831022a20e21c1ca0510fa281a1beca31146604de09b853510590de651183691449025e23d8097106502ee4f189e1136a21dc4db40b9939602e44e6400b801627744e589cd06ea002c1c783ad13ba02ec4c5899b135a002c1d6815b13ba02ec4ef89c3138a26d44db89a913320efc4c44375933e21d44d040bb939a272c4c0886b1305002e1e180bb075a26741c7898f075625fc1d3896f06fa0de41c1838d07360dd40058cc5198623fa005c00b12190dd61ba891a87370e6c492438d871a24ca1c1c38312850de61bc895286fb0e7c4b040bb875a0e3c0ad83a7075226c44d9899f1342266c4c5898d1302260c4bd896912b602ec1c5837d127624f449b892b02d224a205dc94b128a251c05d83ae87870eb41c7815b138e27244da89b7077a26b44cd898d077f25e44b8886712e50ef64db89b5133e21c44d043b98772249c1ab892887730df449543af896220aa1d6c99106ce264a1c7c15b075625f20adc3ad075e0e3c1c5837d129a253c4a3893b127a24dc495815b12510ebe1d4895c875b0e9c4b543ab87560ea41cf895e87570e9c4b643a992aa000c4ab43a792c60d844b2439f86f20e3c4a8437987060de44a04383871a0e0c498438d87360e34491439b87360e7c6618cc111f90e7e005890a87370dd448c438f86f20e2c49f437987060de44974383871a0e0c490438d871a0e3c6608cbf11f50e3e0058908871b0dd448b438b86f20df4496437987060de448f438387060e2c65f8cbd11f10e2e005890687070dd448a437d86f224741be8383197632e447a43838016240a1bec37512210de61bc837d197a32ec47b437d801624121bcc91306eb2094487400b90422402004c0091162002a1b9c009115e002a1b8c009115a002a1b7c0091156002a1b6c009114a002a003c0091126002a002c00510ae001a1b4c00510aa001a1b3c00510a6001a001c00510a2001a000c001109e000a1b2c001109a000a1b0c0011096000a1abc0011092000a1a8c8271046210a1a6c8251042210219cc823104e20fa192c821104a20f2191c00b103e002218dc81500150c66401800a862f200400543158ffe002a189c7b900150c46397800a861f1cb4005430d8e56002a172c63d000d0b8e31d800685c318e400342df8c6e001a162c635000d0abe3198006853b18c4003429b8c5a001a13ec62b000d09d62fc800284e317dc001426f8bea000a132c5f10015098e294800684bb149c003423f8a46001a11ec521000d08ee28f8006846f1474003422f8a36001a115c4f70005089e27a8002844b11a4003420f88ce001a100c465000d07fe231800683fb118400341fb88be001a0fcc45d000d07de22d800683cb116400341e388ae001a0eec42f0005076e215800283b3109c00341d7884a001a0eac421000d074e20f8006837b107400341a18836001a0cec3e9000505ae1f1800282d30f7c001415b87ba000a0acc00707b600120aac00707b200120a5c00707ae001209cc00707aa0012093c00707a60012092c00707a20012091c00307920002090c003078e000208fc3ad001104761d4800882370dcc0044119853a002208bc29b001104161008004820707fc00240f383f60012078c1f9000903be0ee800081db076c00040d983b2000206bc1d7000102fe0ea8000817b074c0044091824e0012040c125000901fe091800480fb0484002407b823e001203cc11d000901de079800080eb03c4000407381de0002038c0810009017603f800480b701ec002405980f2001202ac0750009014e02e800080a3016c000404f80b20002026c055000900ee029800480730144002402b809e0012011c04d000900860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e0028019000d005600080170005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x20e2176c2ed10710dbe1b7837682a7054c41640578006015a19ac33510750cbe197883a86670ccc41d4619866220ea0bec17d106105fe0bf8830830306044184613866e20ea2fec757106d15262a4882c8a87150c416454b8a9620b22a2c545105913163ac883689871d3c41b41a9835220ca0d5c1ab106512fe262882a897712ec41544bd898620aa1f9c4bd10550c0e25f882a85fb0bf418188448753143c418437587e60dd44f589ed13c6278405d85fd06ea27ac05d89e113c627b4268882b139a27444dd83a9133e025c4d045fd9052034c41589cb13a226ec1d483e1933e12144d043758bfa0f844e689cb06ea0f844e586190bfa184c1d489bd13460f7c2ed837d07b60ee42f983d9126a217449b461987c2272c2fe8829136e26ec30983a886eb26d44dd83750751184e4cf808b134113ce5e584f3179905460a8882c8c1b1bb447686f2894b29942bb8a668947128c41b43c18e42190c33d404d855a0c92004c00907660f02011c04d00461292061c0c31055182e2b983508be717cc4a443e187c227521ccc399191918261cc8c8a8bfb0f844eb437d86fa25d22edc5db130900c6018804d043517e65be824b16fd17de55a85b1156d17d641d834306be0a8419a45e797961b345e645e180da1c6c41545358e1614d43778649067103ce10c80f30435122e2bd816706a210fe002834c87db2bcc0e58af087cf2b0c5628ab5156e2aa44488aa087bb2df43438b7e877b1c1c380820504310d7e1af8838875b088442d821c875720c40c0817b05de015418d439b90760ae41c7c35d06590e3633d862905d90e0e3ea87d3108d0cb619a889f06590b5636486c5108d07a641b81e905ee0b520e7c43b087e20a4059885b015d072e2f088330396073c41885e710550de641981b503490bae0bc81770649056e13f86cd106902e641b82a906820b4205bc2eb107102661ab83ec80170e0c2fa8379071a0e9c509839b07ba0eac005815b071e0eb44f989e113ea267c1de80b71342267c4f189e112e225cc04c848b105102de4bc898d017226844cf89e313c226044c180b7094e20aa05cc99b131226644d789c3017227621d5c3ab13520f9c05d89be87bb0f9c05d83dd1386276c00589f48beb04ec51e438394a2293c2fa8a3f070629022fac3a7141e103c20e83f9827628ea1d3c3f90bea0f844ed83a707ba27122fac9f107c227544e589cd13de278c43c89e087c30e9c4e089bf077a0ea61c589a4874f0e2c1d589aa87170f842fa85f7074e0ea42f9838a8bef0df44bb45f58bb6261a2f9c945082a251a003caff000e2c022f8cb39000a2cea2d3cb470c9e2d2229bcc010e3a2ffa1a9c3530a6e20dc62f87a718c10d4e4168c5f06a6318229bcc5f068a31821ccc3991912169c6434399873220da1f2cca706e632a21f1ccaf001232c21eec3ab135e0f942ed838f13150eae1f183ab06fa0f721d5c5db13110df64b8882f12e60eac0338828827728c409d8a3106fa20cc29b8a32827720b4519813b107517ae5958629165905ee0bd88308bcb0ce432586ec8bb72604037898289db27844f184ed09ce0d422e8c35106ce0d322e6c3f70a99172e3478350855f20dc17182af0ea511b623683f107d916a608a806f0b5205ea180cc450602311a2e3c567046e07641a845a5906e1d544718756841f20ac0fc820f0979158e2d2882e846f158c11b85668b83094c126834c8b5f178c28785628b5b0d4c01545ab956a2adc2df882e87a720ec1ad83d28a8f151c416423f826e14dc419422f845e08fc2b245a78fce20ba265c4cb06a1166e19e834710890c6e17b82f906990c3e18782650636211a2c7c08d011e0c922c6c2c305820c922c3c8350d5e238c35841e5905612fc0f284ba8b0b20e403c809105d915fe215821a8ad71aac41a455f8ea220da256c6c1095a1ada2acc6dd0dbe0d421a2c3451075154e07e82d68aa320ec19a88a1065d064e55a8193156d153e5d0869f1745150632383388a6b191c377446f906617342374399990e32241cc87dd106914c641c835b066513ce36d86d506a111be419853108de177c279452b94d629fa294c6c1118a1aea062c0c51055149e41d82b506b6147a292c6b31069148e36088c70d7d148631086be88f31c2c23c41a5834a20ca28fc32d10751476639836f18e9144e38585128a3722340d244ad83f212b228cc6430de9031e063882a889b0d4430586b2818320ac43480c080df01bc226882a8a2f2e7c5d9451598160db4606451199261442289c4710c861bd223cc4791016190c37844f789ee3272288c4f7193514362f185df0bd6139441844c1898222dc261450b988a0bec6234399990e0e6464445018f6e0cb227dc67d117619ea27cc6d7108d13de64b8371193113c6278882a89c70edc385864309c513d62cf859d067113ce46e85c689e312ec46484bc89df11d424e44eb8c86113a274c7170d7d139641981710345138e23884db8e421bc226cc56311aa159225cc82d0a8a23542a144b18fd21fb442344af8c4219ca16bc2d511320b5a256c2e506a1062655a8189156d1296089835d02bd128e30887d70ea1069e0d3883288bf117c41a41a3834620ca227c7170ded01be037844f106106b641981cd035912860d68832893f0a841994499840e080c192406780ce10fc41a445b8416116a24ac5730a99) (ReplayFast.packedGroup 6 0x20a421d85d309391cae41d81430a3d1ca641981b3038206a238ec83508721c72348c6950d22211a349c837069220b428187a70bf907be0f881ef1069172e2e585b90b7a1a4a2e5c5b50b7a16fc2dc85cb108d1a4e349835080b7017402d80b08e470d2401982188e3f20a401680e70c3903ae1af835b0ce503a607580e91089171e29c832e8b5b180430a85fa8aeb1ebc2ba85668a7f19cc33b829b0b8d14f629e853f0abd0a9e1fa8098854b0a9c1528324886720d421987e50e3900ae01585ad0f4e20b238ec8350c22198a16fc5fd05be157a38cc6050bf503d60b680f4873f0e7c414404d85560132087c10f0c490afe15f82bd06491c4e0f6834f04310ace159871187260e22386c6610cce157a0a2c029028a0dda384c7390e760ce237cc589105d1bc639c86210bf50a2e383828b10691a6e38387010e0a20a41a480330435198e41a87010ad502ce41480b310ca187232cc341040a0cca329c065015d19166138c388837306c5fb841a8c7f2f445f1463d974e2f0231dcba7177518e65c18b968c6f001c5b6463596b22db22d3cb5916e50fb61f685a68c672aec56845f395762b5a2f8c417154917ae5478aa48bb72a3c5554403880629fa09dc13b14b917465228a5c8a6f04ec52b451d948a295a20fc41f0ca62f9220fc41f0c8a2f4a20fc41f0c7e2ef220fc41f0c7a2ea220fc3ff0c762e621ffc3db0be22e121edc0070bd62dba003c41f07b60ffc0038b22883f107c5ad43db8a3a0f6c31c8ae88a3b126431b8ad28933122c31a8abc8917105c3198aa6882f105c2f98a90882f100c2ed8a8088070f0c20b8a6c878704ec2018a5886af0d84009842d078504ee1f4813b148d0096007800d06ae010c24c802480bf0d84046806302de017a126c2530d1a1a5c12685d088ab15e40b2848a884f1ca422a436b90221eb214cc8110d35012e14c804a84af0dac12b438b8716198a1dcc38b13a20ee428e89e887d30e2c1f4842713a50e6629b839886a70d4c32c46ef8a6e1962375cc4118a51ba66218c508dcb310462846e3984230ca370cc2118611b765f784228d932f1c5ef46c597922f72361cbc717b91ae65cf8bb48d672de45c746b196f62e3a357cb7b17211ab620c8b64878f2b741e346ab95be0f1a347cab3158d1a165588ac68d032acc5644675950e2a6a005c00b14f119ae0058a768cc727441f4438b8cc60e2c4d34663934626f21f1cca107c5107664f83e2881f328465243f9993e32921bac37514c10f661ba8a5e80170dd40058a62874f0f6452443758cc60fe420e840f06ea0e9c508466387b2293232dc3d914950f8e65183e289ef325427b4399990a0e6232ccc830731182664086088caf31fc304435398ba0d4a29bcc5b06a5141e62c8506884b315c212442397fa108a210cbfb084114565fc85150a6e301228ac5151821194e5e78645977218fe5d2863d972a18ee5c085f196d617ae20f8b5688332ca420c4409964e1022202cb250809169e59083fe883f001c20f85a7163e17ac59745a78be22cf220fc5a716950f1e57783c687d72bb41f543df95d60f7a1f6cae707b5001e31c841f000e2b941f68af4800f001c5814639959e18de55c8635954618ce54685f394fa176e534841794aa100e09d8a4287d3279c1dc413b8a3a04ec20b8403141227941f4413b827628d228ec9cf084f268c4dc437d926e0df21f2c93506f90f8e21383e307ca32b21f1c3e31969109e213851d07ca32aa28ec3e319650d4e28e8c7106a6319a28ec51d18f5141e2838c6f06a63192283c51d18f110962128c6d06a6318a212c51d18ed108e21185371811108e28a8c148843108429b8c0688431454609441b883614dc601441b8a2a303a20cc419083617ac59b441b8be22d1220cc5a716a5102620484190bd62cd220cc5f1168510262d38b50880b101420485eb166510262f88b40880b169c5a743ff87fe10142f58b30880b17c459f43ff8b4e2d321e3c3c707fe0fb457e43ff800e2c2a1f5c42507d60fb457d43eb800e2c221efc42307be0fb457c43df800e2c1a1edc42107b60fb457b43db800e2c121ecc3d908360dd4506840887b304ec51c43b98772106420283eb14150ee609d8a3686fb0f7c2ed837d07b60ee41ec85f2866f141c417433187fe00d441442bb857620e209fcc6906be31aa056cbf517e602b45f9828b17e902b63838834815720a401980ad0156085c43185c080ef20ec405880d10660cc419b814900ed03d61b2813f021e03d2318c833026a0de2317c365054e03e407a45cd905a15cc2e6408586c20214036805e88db0d5c2364553906e0be42a9448f90721fcc3fa848f10610f361e6882c841b08341e845ed839617b2196c32d1075031637788cd0ded030606080c485af0b5c41b408386ce020a173c2e7107115362a6882c84db09b441a45fb800217ea1ddc753106d0dc61b8880486e70dcc1dd40af815e20a224ec49d1051126e24d882888d70d9c235462d8d6220d2315c6ad10690f5e03783d683bf00040ef46278d5e20d2214c00308510b4616888368c4b0d9407a426b84d620d214fc36d053d09ce13988348a5b0da4296462386c2017a054c0a9105102ce05988288c3f02ac414461d815a20a2058c0b110510dde1ab802485b30b6441b42cf859e20da169c2d3106d0ba6174883885e30bc441c42ef85de))) (q (ReplayFast.packedGroup 6 0x2a7c554489b905e1f6c21c8562913306ac43781a28c1b1c6c30644c1898220aa44bc09506ed22560f0822291270c942c78376911f104429983f101312216183884488db14cc2364881956a209c55b45e5905a06d40a945058bca1bb210ec21d112a086a07fc0ff0a0a20b243ec2fb10710a1e143884490f303cc018834c90ef213c616459b867a166c42a828705220a7a21bc43706a119661b1865890eb20e41ae82e690e320e41ae82ee90db0c2441c44878912121c19c44c585c213ea07dc0f901f60eea1b6c36d108d0e7e2628836818300fc060406780ce0e7a434c82d069221a2435c7dd00060d32262c3bb11a21312434c03302a1219e017857f840a15fa432c3d10e2e179632685e48c8f1ce4323486390620604434817c8e330a2439146478c8e1c6242fc829005e0a2405847bd8512217a08dc5911065045e08b811b108917fe41b83390e121ef219bc591105d042608481310c4903fe07f8337106d022e04584851055162e5b48b8717120f745aa863482e7162c0b9883080b3187c02c861c82cf17742ff416594ca299c0b281670699132e26484ca90bf07b41a0821890bb054403d815290b720ac18188c3097921660f3822090af104c1814855819e034442246dd81760fa43e989ca8d07085c44f821e88370da41a841f1906a1f6c0f843998f5e1a0c3bb413f827e0e62056c0ad0db90f961f280ad0835109609f84248a2b02b428a465b878a196a1f6c75907d9001e1e2875906fa001c5b944058eb2101224cc3c506fa126456b44098eb21022356c7590d590f661e283d8874f0f141d3413b86fa0f1409d4375878a0dd21edc3c50eb20df41ed463786fa0f143ac86368be30f141be85f089170f141be848a87ff0df41e2875907fe2e5a29bc37d078a14da429c37d078a12645684403878a0df420143c3878a0df41e143e9878a0df41f440bb878a0df405d4417878a0df420b8aaa8ceb002c33a46ef827e1bba1a9c13f06a5141e09f85068dc70f9437146e187ca1b82210c0ad0841108e0568bf1084521461f28c1c909f0f9460f484d822218920a0c47d0dd904f609e81410649212e41c8113030121261508838908708fc4168135107515ae41a83390c0615aa420c14702920c9241fc333110e184a41ec3e715122a4a410c82d0b9a0fdc2b98820904f16f42dc8350904b20b40da813502a102be0588859015d208e416854d104323442a3481f96fa09345bf47b38e0a1eca40ec249005e087a033c067105d16ee41784390b76158a40dc833025e0de240cc9e309a2278240bc0df01ba166a40ac7090cd60ce2409c833028607140d54811989e30dc61d4805905a0fc42e98544900731143ee8c46900320cc0e380890351118e6228c470f2a1e6c23147ff86fa0f141e184a50a551fee1a481350ff30cbc45486188fef0a2c37a47f5906606d409a84a0848f09141238844880310041f780988fe320ec1a4812d06651fbe2c48591106205cc3f5c1c50941162e2c5882e8fc70c2c41c466b906e1f5c303855e80170f1433587eb14a61f9c3f1800a8fd70f6400547e782c228fa1f2c83b182e0aec60c43c5940a0f945028a070fce0f1441747e781fe20b21f2c837066e281a09fc13f10750df63f3837d06620f923f3c82d07ca00dc1be47e3874e0dd23bac833011207343ba47e188fe103415347df894a290201ec35b05cd009e01e802706ed1f763cf879d06a11f5623f840d01311f4e4f180d313c11ef6302855e83b7076c0b483388f7711f423f83388f730b1413e86c085c30b8414d86c08e6f0a7439b41f1906a07c43d9c43b0ad51ec641687a50a0612e23d6c345106d1ea60fa81de89e30414142834c8937075c0ea849a89ab20ac22584f0847708ec2b244d389aa134c423476783c61d9a3c8c833036a04d40d3478f8ade14241e7478d86be19da1c4c3a1071101a6036805e80c301a4030433b867621123aac833038a1d52100c1f704020fca3c5c56f06a117fe2b88566877301bc0bd438b8fe6112c35b41fb8bfe17ea0f1c1fb03c60fca05dc38b01760ee23c4c2cb05dd1d8e0da8763105d1e1e5ae8b708afb29942be8a668f0b31143cf8c4682c329940b08a668f071d2c16c4781907202dc44d82ee8eff1b2c22086bc8efb30a461d477b94ca15ec533462795162a4a2accbcb0ab22f320fec22503fa189a0ffc52503fe15aa16ac66f0f5e0b54360477982da05bc192408380d6020a3bbc67711ca19e23bac833036a04ac0d3477397462eaa3b8ca650af2299a3b7c3a510711d2e17a874a83f31b040fc86b68edb2ad42dc8ab68ed706e40d988448ed3104c4154767841e189a3b2c56f0ada159411f85008ec7140c416476193c6278407080e706991d7e11f882c8ebb2f0c5ec41a183b206842b6406180c2188a3adcbd917d51d6658d81ef16391d5e41981cd0eab050c0d1475386b6184a3a8c61b0d820b8433e44438886117435e44e5838e13923a7c46906a2186c33e4443918e110c39a41d38a8a074c2a5415b82b60d323a5c2f310891d2630d84fa8e83071c415473f8a5e14cc19c473d95262aa2395c83b06ba1caa39bc2e50d7d1cce41587250e651cd622e83510c361b02399c82b0896104c25d47319066068c44081a8897f12fc4628302889b20d422f845d08721132397c83b026a1cb641d83430aa11c3e414870f07fa) (q (ReplayFast.packedGroup 6 0x2732324c6490fc11d4609a873586921862399c1ef03da189a016c829019a00b235acb7d0b822dfa355c3df157e2b5231bcb7d08362dfa317c8bd1851169638285a48c4f1ecc41a45af81f20b422d2c43b0d691666088862e87bf107c1ef437d883e0df21f6c41f07d90fae20f83ea8b03107c35543c7883e0f1a1edc41f07b5144e20f863687ff107c1ff44f591b21f3a152c837064a03e441b82a506360b5a261c35b0f19122641981c50345121e390853e87230e441b9402d905200b4059446d90760a841a1833288871c8428943a995860f9c2fb8626870f21b43f1834c85770aec41d4381904e20ba1bfc34b068216921bdc83b069204d419742f59066204c4378754856729942c08a6685171db4417425996fa1a5c5bf422795822a242f541dd86960d0426141db8fc621aa0e1c1d3116e152a091c7330bc620aa090c1cb0a360ea41e740ff8c9a104433940ef8a9a22d42a540ed81fe20ba04bc001012e20bc41480ed08ee0a3a04bc097105e03b62cb87cb0b2a219206cc597105d02fe3bf8734812f000407780ed01b209642cc812310760e1c1c08835017e0d2c1a08121070e0d241a088370fae0d2c1bf8381022a0b9c18e8227090a121c3dd8833034a20ac0df876309ca12e441881db012d04860ee8442817f20e441d838101de03b4309835f0b320cbc2e38485000202fc12c81230e2e0dec1c388350ea60d641aa87c50f96048431882f5082219340b4847f0eee113c3a8882b05161c0415983ad037e093c41781c30a06208c2b7878b1132226c0fb86bc888720dc2218595105d110e2428717090e1eec19c883310561044299816908da06a440081cb106215b43b287f30ae6110a17ac28f105d048609084f4856706a440081cb10621fcc3c78443081615cc2b341c385b220dc17a848510661dac0d482b3038607044158831082616bc3dd412390760e044168349065e04d441984f50243202c09181210912219221bc437106921ae436886a82ff20b42b9817e913320b436586c708ba1e2c0bfc3ef104501e641881c702fe01e40bd407d80fa0b6221bc43708bd00f601e88388b330e0407680ef0b3203bc41d837f01b221d22ccc83110721cac2cc883290eb20e408988748677202c19d48918e2e1462445c06b10c10a3e2ca859706710a1e14782868e831d04398441f95c606fc5704375883e0dd443e8a5a86eb0dd4539487d94ca299c4458a5290e7311443e8c468b8f210c2e3883289af135c26e83508457077411583388ea70ad43a94851906e0eec47085fc8b27164c41742bf8026003c41c82bf0742044405b484f8b1220ba425c595105d212652085d1105a29bc538816114a6147228dc1cb038e1da42b341a79066146c0d344e589ca20ca367c4850dd913e636784f88ffb20b42b784ff0a951356415872509a91fae38d86ec8d1f20cc0d2887303551a063478681156a2adc5568aa111222a7a2afc8370fb2157a3acc17110011b8e46d87ce8dc31b841db883a8dc3202c0d245159066050c3f544199056272c1f080ba87570eac41c40ad815a1062211c4230831101621186e087bf0f7c20243d987b229ca20fc37514e9106642786e287cb213c61743c58a2a2f445f4437d87ca1d641be83c5083d1026204875908322d9a2ecc40916c5175e2048b608a2b1454428442197da1082239c08b08e620aa1d2c7fd074a20c2242c08b090a20aa0dfc5d7105e17640df88288baf20b42eb882e8907022c241882a902b09bc3784083803e020a32cc815106d042632c883a81ef03dc08447fb8fe620c43b7884a8fc314cc3f041bb836a06ec3b1854a8f6f20ec3db88490c251a4e3fd883a88db06d40dd87630a890d5e1a08692828b082c0a242bd801a0d5a101c2bd04051036206846c88371a342e08697083522166228c470602221241fc8991065170e41f883a826f05cc09b85c30345174632d85d08de71c1423886f28ca7194c41448e3876e20ea061c82b00d6030a46fc6070d690e261c4883091af071c41848d5856e0ae419248d38126188a468c7f3030620e20efc58d03bd233e41d845b119b0d04197437797d61082022c04506ed232e19883f101611e0e3f986bc8e230ff419882188713071c0c142b3906e0dcc3c142b182e20e22072c71105660ac41924097905e175c28180e4812b024c04a83248117022c04b8828919302b437048c796aa2d72462c8af11662112461c3c3080614ac0b08a52850b0a142f3883490c320ac0618861018d22fe5ea88bd90a22f9c28a47958f2a311a3c5c5730f1522ee1ae8838822f0a0408b48b784c60d42142cbcb050a2f3206ac01f003a278c4f0876101aa20a440c882a90232044283475b8eb61082459cb7d04a22dfa458c6070bf522be5bf824f16f9228e5be88a316fd18fe31f83e48a8319242a048ad8e42104c33b48ab90561c8425d44e781a6139c4144133825e04cc19240af815e20a2072c8d70ac5037e3a580df01ca0c6a278cbcb09e22f32454caa9157d1b7641489b70db9229e390882a914b0f44465844e91431bdc46586ec8f671f6c3d947a98f6620d22cdc19303122112041c45701051206123859a81e30b9c07882ee840709640f082030f510bf60a4800d041600a444940d180520862067c0cf01a20bf422b433b89021832079c33f0675028604f80a101e6115a1f3cac507ce) (ReplayFast.packedGroup 6 0x2afc1f5490b87c2242a1afc35f10751e3e41489b70f1d24b65c583fe92270cc42fb882e92230f745aa490b8ba224e247cc92f105923de15488ce918302243c841778c6205dc0bc88c091cb04942ac48c19076116c1bd47699062162441746638c9e1a4a2edc7691155103e04485da87c7103c1f146038c06198a35dc6bd11ca1aea2f9c705114d048e242808902450f7e2f9894507bd1dde1f584088e9f104c0f2442197aa10820bac5d916e902160ba8084881711a43a7840b0eed176e24285da914f11c448545db914e1bd2083c5db0ed9012e0258106883b21741a643f987f2107212ec59110650016002825c89af278c26b89e0902b02ec28e46b9971622e2317cbb70c75188e036862281d3278c07489e084b324c440982590c6a1356440833080af20ac20985e309a900fe01f80568c5b2f145ec449d918218b2113c6cb0d7d00165508831093a001411344378296049421b4581926629922bcc62f1891076e62281db188d159e532857914cd101e203856688d70d4422e846a84eb09d440a42fd8022003c17e44098b0210221e3c3c708111ab62c086ac89ef0f1c356440f89ee103a1fcc4f707f10ffe1ff86b891df0ffc5d848b987fe2eba1ecc3d911f10dd61ba88f887d72b6c1f5467194e223da240c34709010b563da867105a921ee46c88b88c2b164430a4145828a20b20d7c171035d1d463a8883a8ea71d4c41d47598eb220ca28dc2bb076e0cd2043c1c50a35020e00e8082804b021c01240f7857203da024c41500910406076810080e301c4477422b833a08aa1f6c87b07d9030641580cd0181214e4f189e112861d823bac85307d901560bd805503011d6e5e2875a8edb1dd43b64499976e2efa1efc49907bd23ee23a8477067116ae55a8ab70b562442295c52b0bb51c1e2f5891b0a55161e38382890b0d23ce3f285a490f72a2442947458e8a244a424c84911ed204e5c488fa825f20b40da812f11e51dd64a28abe8ecf10ac111441988320f843ba89b4800b14ac002881302c9036e4f180db13c11c564f189e1125a1d82373c7670dce0792169c83705b221ec16941298df61c5437b410f8252043a4a2c5f71541241648283ec9287001426b4941956a172c55b4909956a2adc0c6c18d121118ce1f6859b0c6512765508abf044e12744404191956a2adc4408191031a10fa027c04f0c3d24fe1f28c3c920b182431948e996fa2dfc12c88e8893b1dec29541bd837a1272451c8330b1e0de22c5c8fb1146162a171c2e31209038e07180de927b2b641f5493b988a0e1c623408b8116147249cca6f11ed24de097859890b3090c42c4935838e1282499c45514cd24c65c388fa925f00cc2f2492d86d2135a11ac231046a0eb2492cabf124924ae28e852a92531c040624927903a0d32492cb7115aa0f7c5ae48b58a562a52304c52b0bd514463048510883f22d420f49238c6a18dc20f492196be2dc248fc8bd16ba2f545b88bbf123b2e1c47d8baa92372994533816506ce15e248ccad507bd245e2958a95155124564da88291056272c40c85f092271d1c29244ff988a1f7462341458ade13fc2a440418082021c0a2402580520092289c5130bf2107a46bc8c50d2318d420f45b1956a16c455b46159066164c2c488d7034507ee30a81fa84332df43488b7e813b027410c40bf8e4a02fa488c5b5108d243e416856f09fa1532486c82d0ae60fdc2a3490794a6241a485c7210de906f60de8464920f14dc48349098b620d32483c52b0fbe1ffa482c29d0cf115e62bc857b06a1240e30386f08edf1dbc1d087ce84bb2ad455f423b86ce0d42117c22f0ac6097411d48b98b2a165c2b541b1906606c40e081aa8cfb144c20f46798cf222e433e4901975a2efa47fc57902a523f630387a891d31a341a848e78e2e1bd232bc6570a21230e23886dd8e361bd2045c08b0db91ffe473808b11850df65c9808b11ce0df231cc8e701161ffa20fcb930c71001e473808b083e001a24cc08b11ce126235ccb930d71145e5c985168277022c09d45138116239c28945f18116239c2f8448b8116239c2454537811614da429c08b11ce214a201c08b11ce100a1e1c08b078502ee04580ba8a57239c295441791ce022c20b467591ce19d2005c8e700162a1c54e44f791d213da288c8e90a2123ee5c98b9a91f3239c54248f791ce2a0a1ffcb9317390f6e4738b9301160f6c31c88eb07fd1f761c383670fb90ba61c382e891eb104c0f2853e8be717cc1ef48f3905a00cc479489d913a085a479c82d01f20d3c0a848f190561c8442b48ef820a02441a648ed869e085a475c8a316d123a641c8c8f074a32421f3caaf07cd16c62d881911061043e07c810e91cf164c53d48e190622a84556883c8c5f30ec5ea862e91bb21dc61e48db8c96193419c48b7806e0862068c28901a1223e144888e817320dc0f680b8916b18d4198c63307d900de1988037105905ae37a816b093922660f68220911f00bc111486d88ee1934447486b956a063455b481383222a2455b8a93115106be0e38135036a02241da81ae8fc3071c04487f48f67164c46e8833076e0bd23c7c08b105627343e983c28c330d2c30c478d8bf60ce21f4c08b1056272c40c83c287c3022c1f486dc8117267c4d083e1011620aa3b6ca951552089a2c9c1730b2620ca3b2c5d716e90fa61f480bb1032)))) (q (q (ReplayFast.packedGroup 6 0x1a1434085f715162a5a21fc48b087d13864f184e113c103be077882c887f244c4ae40db81aa036c21f84ec81e703cc19a4981905602240e3888a883b193c37a41e7905a079c1a4841c8eeb00d4019854485170cc43ba828b1301102e321840a8af72994533801b0af613fa2c5c58b1261204e1d286ba8c6b24c440988eb0c69269e41d81490a4d26960b8825d105d1466390851888330dd41ec83a70cb6294c20c8a3e8ca3194432e86768e5b013439645998ef2166419245c9837e17240d449a387f20edc1f144e793c6278406a84e70c6d26860ac8380933f0aec15083ba8fe716244174293838e0d6c14983a30011188e3bc862282f70e943f9817a933b04ac0d6499b826a069a4ccca53094a263a2b4c3a91279098e131823d0ad1265e38783d289d301bc274499586aa0d6442241418e420502178c2f10bd5186630c883a86d30da40ad46d18da22f2a358caa115511abe35786b111d62dd242bc857105514761f0851c9327078438c499190760d241994005800a24624c7ca5b1271263605d83e1139a11c44db498b905200cc144813d10f126261af830281a3082c06842b185460ac23c6c9cd088626da30bc7170c421ada12cc5a704b1180630b86010f19239e38288e68f332ab456147938f261e64423497d8bba17a4423425992fa0962405c2bb065d08ee159823a8ea318dc4984723811a163c22d81e10e45167e10287508b3b07bc10f44839016167c2ce848310c9261e385889088f31c5c23c47738bce1dca298cbcb04f62f32121c2430a61261615b8094897f12fc415498390d625d2368c6d117992606435885292ff21ac21f8880919b0a240198712850320d41ca828104d50276144809c89b7190c26d487f919a20ea42ac62905a5033e06782ff060a21523afc8db0e2e19ca22aca6714ca2ad455b85b10b7a1152181c87f0ebe147a0ebc1e50606075c1a8497d91d624c2346c0290661154e5b889310d1a2dfa014c5b1005114c60f3821e893f0d0424f43138ce60c4c33d42f3857614c20f5c83906aa0bcc16940af8aa607ac00f80ae92f7192c2574883907604d444149799056104c10743fd905a0ff43d840298bee2204418800310d60d32008c08f0052004211dc57d047605921b9c1b906e525de19c86210f1925d6279800302b507ae2a981ea92e71e942af46f986861be24b8c1cb0bc60602225c06f089605f24b7c92b103d157e2af88368d1b24c412c868d16f918be45e862f17ad25b62c9883e92c320cc3bc82f48b8b12142e284a083d720dc1a6831b03d522de41d82b90a3d011e0e8804702bd02be4148457015e0d32178c3e105e118e631c87ff105922261ac874a874b0e9441c47ab906a04940a5845d0c55135e0aa814b0fa6135c415449d840a22da1ecc3d914ca0dd41d38a41147e22245334345906e0d143d542a78a820a9a1efc3df105d105e24e8834880725b441940458806105a008c0110089218e41c8831021a218c04887808e6b1cd44244899913220da4aac961107510de1ae895484b7055421b408584b602123f8c7f11075056e0ad8bca928b2514424401b8036005c0b2492b804200740b2415d822a05742b4465f8cbe2d52483c0350c3d1d5641987790ea9220e2fa883890ff20ec28f88830c251ee61a085c28e6b196c41d89450a7228fc52d8a5306c61cd22e3c28f105d132e3dc835086d30da427942f1920e24aa176c64f0b8d0b4e41c82f110fe0bb20f5c1eb05a5056e5e6828502b512f64b581c281c720ac2658351088212f206fc0df01c6037418d496d838e1de40d144c78692087225dc7210dd9034e25d80d3098d23e6416834911f125ae41b85030fb20b7a0efc1df06490216031808480571e9401548998a061f642fe480f868222623d6c80f10651e9e32788a68e1f1e9c3d645c790760d2c197456b905e20d43ed88290e1e10ec425847708ea15aa29cc939094a21221c2c1350a7220ca161c5c7065d0b0616082c3070a228a495ca53105a28fc252892a92d30d541ac88548db32f345e585cf0baa1b4636886d9108d046e1da811b105d259e2f38ba292cb20a401780cd0c3912be38b84ae92c72f5c45e4415882a19ca2afc5030abd02be03280ae8fe30d8c10287f08b5f20dc1a181878b5e20da041c083030e063c422496186ba1fc24afc0d90e111db61308269015104f6414828900b1011609e804487532a4c4708aaf07511196414843b0e0a1192153c3390f760a9a059c8290ed602ca13bc1ed04ed105e1f0865b14b624e454a84170eda20ba1efc48b07bd25765508774929720ac4e687d30a6d1be641d82a106ba0cd20b2c165094a20b21bcc5930b220de2244c59309121be441848f791ee20ea398c833038e1de439843838706252a4adc3fb10451fee3808541018901f603e82d088a31f3c2c987fa82f711440bd47378a2e1b0a254c9e309ae12a4253873692b3278c26f89e092af15cc2a441f383e60d32251c7a50a06128a438c839022621c222cc1d108b12556096846c92a7091410d4185830a091a4a8c72111b61bb24a7c06f0579253646d83d092970dc4423449d889a117424e494998aa141a3cac7951889100620083388e6b04b439a4947822605ea454c8a9123125162e884a51271250e31486b6911720ac065888a92671e9c309410795122a4c083882e818720ac06580c2925f) (q (ReplayFast.packedGroup 6 0x2f324a3c6ab056616fa151caa1054620c24a2cb55128921f65ae887c80a32a844188b550eca0144330857d0b7e2d724a2c9450aa615f4304494596aa2dc42a9893112de1822475c8b511d524be45a852a923309fc0b249138b4e18d243ec6230cc10a8e544873d0545144641d88d512a910965508aa9106224bc1f582b3071f2a2430442a38b7e0acc355426d90760ad41c740cb8a22315421240c7906a07b41c9826c816f20e417c82a3021a0e8405b406b905601ac06580c68c83190443e48df8b8a0cc45aa869112de0f6a3ebc7d711bd074641881d1128d1ac64178a890b122a4c35845a3956e168c417490b8d2221ac2d886b4883f00a420f48f98ffe30a2477c5f90d7123ae55485be891707b41114459905a1e943fe878b12b60d42098c4591061003e41d8013001e04c424548cf96ba180a0bcc1791081139e28e860906622da434884e707b5230619882b307d922f63d285fe91772d7c2d348b9810a2102454c2bb065a22ec41d45818b8a182406a8580894320cc2508887035109ae41a806304d521f630286f0870b08fc1c2882c909331143cd8c46907b24b435383fe901b0f844cc8a408d5f294c35747b984761822330c6b90cc21a9e4758b708d132e843538ba28bbf072c2ef81a2804f0524013467185420d6c10287b8817303b42818837072602e21f0c3e1127219c443e851c8b7f2a2441786ab0c0217dc55086088b6b209c2da85bf0d12211a3ffc8bd12ea2f523f8c82b1396206429b479992721f9c05d47778c121f9c2e24767856e07d401e476390720d6c169407b91f201ec4344735837e1d8c2b142278882089a315c8350fca18aa36bc18f048d1b4e2e888e086e30dc436b86d306a10ff62e983fc8e5b1474304472b8e2e1bb2205c717081501465aa86b90cc2207c5b8892b10d62d7445a88a8809f014402740bb817624e4338887d10291abe4d58a5b0ce2266452088148d0b20b451f84a5121519d62cf88b5094a290219dc6750675106600585d10d02238420c413b935604ea330cb8d1171196e5c688ee87ff2e341ff4639971623ba2ecc5d90d5d188e2ec8b768baf175c35746038bae2dda1f5cac107d51806560891887b30f6454b45eb87b22a621bac375152d17461ba8a9880170dd400545c58c7217aa2cfc63915290f861f085d08b330f8432d40bb817617422c1c34b06be184a2a2c601067104ce09985988a730034311448b8e5a20ea1efc8db12ed011602283de8907167c41d447992e620da103c5930b8900461038010886f10dc41d446f824e26821e3c6690cce151219bc8350c92180c19c412b85761cac41c4107820e16444194107820e272c05d812b0cb60dd42458a89152e1e64204893d0b222b32095c12b16aa041c415883b09060edc19b84850c190cee340846e866f20ec2418887020e272c05d812b16aa0cec5668479036a196c1ba85890fde257452983c714b624f429c833686770cec415405980b200e40f38766890720ec08389cb01761a14083882b0e6a1c840958b55082620ec3bb89cb0176023c04684830fe21984333865106be20e446a832d0b0604d42af882c8d0b164434247f18c86103a39ac83b020e272c05d865b06ea081439a891315321fc42418acd078e24f454483a88fe3041c4e580bb0fe2041c41d882b02562d540da81350676069a3f8c59108f11dde08389cb01761ffc2c88acd0eee196c3f884788fff041c415812b16aa0cec08389cb0176196c1ba8acd0ffe041c415812b16aa192441c883d020e20ac39084130576272c05d884902562d54321883b101a160c2078684909304ac5aa8643109212141e84849959a02ec32d837508f206d4424883b12aa14d428a48499332244c54c83c7127a2a241d4483d906e1ce414747ff9092244c54c83c7127a2a241d447f185760dd43f8899912262a641e3893d15120ea23bbc83b040a0aec416813506920ccc1ad88388d5b194428c468588f218c60da899a8b0704ac5aa8651110611e229ac20b04121de223ccacd0cb60dd451f894512262a641e3893d15120ea220cc93d078d041e0448107151214d441d85930b2218c43ab8acd083228fc54b895d074e11e22b4c04d119d14d6544808902562d542c88acd101a20ec2c985890b2e16544188aa1038e1fd451f83a706ea1a1454b83c7155a24f441e894507c2263429a89b688f32664237c569078d041e52083a706ea041c566847908de041c0958b55109226340e380bb139a20b441d88c1076e183223cc48b078e24f43cc8a89152d11be0838acd14820e9c1ba891315320f1c49e8a8907510cde54c88e0820f04ac5aa833b139a1f4c0958b5508f229041d3837501762124489882d136e1ffc08389a90eed04ae19b882d14820e9c1ba812b105e11bc27b8583159904ae550895d09ee1ab4565882f025629041d3837515122a5a095c8e1155a212456180bb08aa272c49c8a5b14a604ac0da80890fdd11be19b8a41074e0dd4005868115122a5a19bc33706ea196c05d83e1139a26dc237833706ea196c05d89cb01120e9c51f81b507b2294c41785910b26267219bc00b15122a5c34084f7066e2b324d5c0bb0cb526a654c8a9507cd1e664188a9f0bee1e624bfc0cb00ca02d2159c5b100360acc4bf495d80161a045448a969227002c54c86808d0b002c3408a89152d122e54f88310016) (ReplayFast.packedGroup 6 0x245649889d31229225e313886d112d27ce46d85f2912f181c1474731905a140c1818933100a1962192c8330d2601dc1058093026501de419869304161cc201bc83b00ee2104192834b0086225c01b84b88ef723544c8401b95422aa441888eb0d5620bc00d877b032127164e2887c907b2da441e49f190760d740a182a106591c2e41486930e0a1e9a06dc9cd01b610fa1a1c70b09d50b3643586aa82a30d0c16681508ecf0ddc211876712c616da4f7c9b5105220ac4e588190b8927b634089df10ee27262f3875c930b0da43ae468b97462edc3518c45188e1e1449d87e306ce1a2a28fc8331022068c4c2851e9367007c4cd823a91df272434847f9802e26ca2dbc377084624fc3fc87ad11dd0e0e2db838293d71ae443e801f1336246c475452d954226d41f0882913960fa4177852c93d30bbc55449df8eca2e8c5ae887d13bd1a2e474897512622eac3ae8bbf06ee108c3454741906611cc23887409117238c44549e7988a24ec16d805482c3058441649e5917e259c31749df96e21a8a162c2c504fa14a24eec86d06711036206833893ab14c444249c9803e246a296caa9000913be24c837687fb0ff44164431905210c427743718a5a0dc24b1c963184518be31e862e8933126436448e3976e1a02330c833012a13921dcc6bf077214a2301c6030cc10e2e392838a821320ec15081088d47275435189c88f5b238c3d649db86ea002a4ecc5830aaa151a4ebc4410981275631c87738d0221dc4e387730eb91fc6198872d94a61cb23efc9b50fe220a2383c01f0e0d13b630487df09d9274e00f899b12351e6e5b4893d0eca1e6c35c86ab0042207a396c82d147e129439649cf8b162eaa45bc74d07bd20460a388b68ee3000c071476798521d9c4e7865707f220442dc458191b6240a276c9b5105218243b885c50b02055427649d18c121f7c2e2468b917e1a2c49f8c2312c61fe2374cc2b0ecd1a2e6148767139e1a2c37449c588862d52283c377084622fc49f89c50dd6142c32b8c231346141c345428397962f3413d8283132900ae41684f306d200ac3fe48ef87ca23ba33ecb690cfa0f6a47ac8f51055273e3758c3692c7142c41c4923917e258c14289230c7527263408ba3138e21dc5d5875d1262005c1b449c7976e1a045df86c910ed20362cc880c938b0ddc21183e5127e195c62685071345270e2f588e08f1b14743c68814907b05d441e49438d8a2eac4a1488f8492223a4e0c5b91345241645788c50e960b623dcc0290f7105965e58bcd050a09fc36a8165120926fe06f885e937b1eec3f549838042260a1dcc3a50771241601489049377093c3b549b98476263a4d9c6910c791f263e4873b0e721eec37647e78fce0f820c2c18b030926c63c9845c8af313fc1b48578935f093c10b48c78c421eea395c47d0e5510063dd8400907b24b441e83dd118d07660ea81d884db1644419883b02860ed4136883892b715dc0dd48f996aa2512140c83503da0a24140482797962f3413d82830ed51a2e61b8839189a313c6228c470f0a30ec18588f88b6b16d4345882684ef0e4c13b48ef8cae23ba4a1c62d10ed1f9e3f3898e804700bc0118682827702ec3f3813a8ff31bac3fc46e98cae1ba2377cc290ddd24e65b486b31222175a1c5c621071523be1f18c4d0a0d222e3ae887791920ddc37288dd0ff3195c62686e987f2141e28385b8878b2f541e246458c8a312a1f2c3e50dd11d9e1f28c3e8df321dc37446ef90ee30fa364cbc517b51a065e186c88ce32f0c5ed400b80161a0232bcc7d0ddd0d4e63e83528b7331f432b406b911601aa174c3a505d1014e0298830825b04b437c45398b7220ba151c2a3105d0a36049853884230ec414640278422009a2cfc7671071139e3fc883a802319c441d400d801a004220ac8ef0f110bbe1f0859e8187139c177406b818601ac393841491bf273451f80bb105a26dc3c7895a827704ec49c47618a2e1b123a8c6210cf51a9e3a88baa89170d3c245441f86121e743f1841e8d47049c498467b8e4a19ea029c06d00a6060a273c3a512860b4a17fc1ef08f103a607482ff0ec10a06215824700ca0a021b6c79510920db444244d38e1e0cca25ec0170d210e5e2be88de86e71a8c5d141d983b2150a19fcb69139a20ac35384e6860b12f41ab40d183da0342087c16d021d0a3619f8397051a0dca074c761060a03a21e4c79510920f2426949ad96aa1e1a3dcc7b90661214e6228c470f0a0c2c4294633915e22cc31946a78d220084435881e830b061421546398c721a9c32d48478f2a2124423478996d205d43cd42c7858e1e224d4c65d0155268601b821c8b172d7c5b8858a8cfb244433e499d96aa1a42237c01f0e29008655b846f1569007e010801f0d69049e092812711d1266e0aa815911d1005e00b80190d691e6e35c891110f9020e032808289a73114623879510061e6c269498d8b5a0d42495c92b10a50a2e4db851d105218241454259866209622dcc5b909fa158a295c52b0b7d25de31a8baa8f33296c3cc42cf872a0b3a475caa111d510964d586d307d605844168a3f0b3e10924b9c8370fca181c1cf43eb916a0faa4b7c5bd03b52576498865a85b30e5416c494596ba251220fc81f083d256e4a3859f15510fae5508aa9071e0faa063c8350512018c06348ef82ea23ba4aacbcb0506))) (q (ReplayFast.packedGroup 6 0x16645d184a50b1220c455086d3083224f449c8517012a2e8c56689b50b3201dc51f83e10b12106400d86d3127a24e428b8aa1106220b4414883913f21eb4005886d094a315441d87171012201c5f085d316d220cc61b87d90a060ff45aa801913e20a84529851d11d61e244718a890e5a23e45d584990ece18bc2c987c70b2e165414788db07be1514000862109f61d344a084b906620cfc20988c301d6124419685631082172c0494095906e309428589f114a614744758789138e2eac2c58a890e5a23e41988443004221ac06d409380da0e2200cc82913f21eb4005801b00ee0ff45aa8ba3159a26d42cc8a3f07c2162420c86d3127a24e428b8aa1105a21b462a883b0e2e20244038be116d2308c2c987c70b2e165414788db0a8a188427d894115121ac4355878916ba04b4414883913f21eb4005801b00ee0ff45aa8acd1012165c2ca88db105a21b43e38545100e1c5c147862109f625044da8a3f07c21ac43558b5d0b321624369893d17461e24544800118462da43b284191272145c4198aa118aa20ec5f08c3701260254420839b0e5a0cc400c412d8eae1cb412c8bab037904ae41d8833034614d42734077801627e43d68833107220ec349820900ee0c942c4883080ef006c41c883313f226d42cc800b0f5a2a244ed837510761a4c104820b0c9e2f841a4813518aa2da45668c37105220dc611812b00ee1de42398093012a1a3c0d888e7130e23541cd884d036e20d45aa833514a620340a7814d050613dc1d48a931482299449e851d0a5624e441e8589154218245db863882571624418400b93f21eb44198839105604ac416870b0015015e5b483ed121619f2005c82f136a16644e588291056206409d85d10256290417783e700162b3449e8409003624e45d1851707d220b43928b6913f21eb44198c3710722f8422188071012198c41d8c5516aa04d43b28057082614b44f58aa116ba238c11f850b025a17d452988ad0ce6245430d8a89175625042768499066216dc112862e847f006c5b4882b1052110c5aa8057025629044168819159a14b45ae8b7113f21eb44da89cb027616642e882ef07ce24f43b283e9174627ac2098c5508e22f8400584091272145c3928c37106e308c2d3422591de0f6a095c82b105220bc2cb812b109627ca095c9b5139620a44158819027616642e88acd15120cec00d83a9127a24e44178b6913f21eb461b88391746145c62a822514a6015c3ef8aa105461e240958837184a142c5f08443138e2d544a28baa825726d44e588291056206409d85990ba22b34544833b00360ea449e89391746145c112805714a61f7c151878911c62a844e88413094a315441d882f0ba604ac5b489f90f5a20cc61b883917c2110c403880910da2d545ae8553175612640de8767184618bc1a082a1047e193c3d386ff0586220c3d78a3f0b560f6a161c4af051d08fe414882b1032272c4da8693058628fc410843f07b612f40c841bd8932238c61b81bd1071089662a883b136a272c414882b103204ec2cc85d1159a2a2419d801b075224f449c8ba30a2e2a4c417812b0e4a2da44fc87ad106630dc41c81c5022627c40a1835d082620dc611832d0b122a845548be1088611c45aa859313ee2edc4ef86ab004221ac3cd8975111507de1cb867c837b271c3b3841f0c5d04ae41480571061006e41988390036004441b4037906a10ec1e6890d08bd006e283883113f21eb44198839105220ec008820506b61a4c416801b038e20bc3ec85030ba600dc425843b01b2164c39885630a3e0adc1c288410b9a01b41c483810d8e183c2d24037905220e44198507106220ec00d89f90f5a0814349882f07fa2d5441685d30a061f64544835b00222a845668807006e17340de89b5147e0f845498aa9105a20ec355860111021cb409581430c3225aa0decb5d037a200c21a85630f8216cc11281f708c61af20dec83b040a27e43d6883310721a4c2838831003620d44178829105a140c2e98037037a2f8456689b50b3228fc1f084190da624f41fe8b550bae2e8c28b80111846315461b860311c621dc5db875c806f20cc41d81c7105a1eb41ad8811047e0c0c28f816f056e00da0dec829105a174c28185cd07fa0da427982490ffa243c38789a0803727e43d68833107220ec1028693105a0044414882b100e202438d847100361c14417843b0ba611943e381bd02d61334267828f12e626c43eb401b97c220a44158819136a27e43d68833107220ec1028693147e0f844e583e90cea2b3428385990da624f420c882d0022308c62a8aa1186e2e8c252801b138a176428b882f07fa2d545ae86230d162b3428389b50b3227e43d68833107220ec1028693147e0f84369893d105220ac40c89cb07d219d400d882f07fa2d545ae862315422a244f7882d0ba6140c5d184190bb2145c4e28be10022308c1ad8c55186e04ac0a1861912d612e400c83f709a91a2e52983ed0031169e4718bb70d461a2c6228c470f0a1dc2283c589105d00664718bb71746244c2d38bab0ee61a2c24c8bbf0f0a00644ba85068c732d743b28acd0aa618e436288330eba27b4283841f120127e641488a50c9a192c147882e93ef3114623878513ce1dc63ce877093eb05bc28a49d391b62292206c597081924565b889150aa5107e6228c470f0a107a09dc13b1019) (q (ReplayFast.packedGroup 6 0x232441d835306ee1d745e58bcd12aa1b5408288c5005224942dc407182f620ec020871710720d7408e8089039a050c2c882a113e20d041db83b30666193c104820d11421de40d687f5037e0e0461285030fb216242cb841103da0a8410882890112073416482cb019e03d422d806900c609ac029885f00e11046438876f0e861c240b484b8870320ec08e817b107227c41d980890286164402082a106ba0d0419982090ef206b40d98bb7159a2a241368717076e193c45089b70b320dd40e687f50d0a0ea40d18a3f037e1bdc1068be10a1608440898c37174616243588aa104562d54166833f11920d4c1bb875d093214c41f5874b0f1e12d4061422b8cd2197433384fb0c420a3c11584110a8e155c32841d191921d741c0417b8b1220c20b5c7bb12a1047641d811d03a20edc42583d4823b20ec41c835d0b7e20b413687db01121f4c0a18591159a11d41db83b3076216244188113151205ec3e785970fde06fc0d9811d008e15dc15d883b06ba050c0848205106e1ce4269873f0375047641c8bb70fb61f3c15d85970b2a162455089b70d0a1cf451f83a70ba2238449e883117c2179c41d835d186e20b45b481a30e2e10840b588db16aa1bdc3b284910d3e1b0435d86290c42186c25a82d310ea0a3c39f89cd11be04740b485c50f0e23144ae875d06ee108c1f188bf177e098434883311102168c24a44758b2220ec0a1808909110f561ea847513a50746044883b02861644244417b874a20e441d83b70b1220c4089835d039a1c5c02085930b2a165c0bd81d111b6235437b848f0d3e18a427445bf811220ec0a181b50fdd108638084ea880b108420245b9808a232448e84ef06a516de5b484351242126402285b687d72da44a387870a5908ee35985d7003e266c11d83ea8b6f23241c045b5855221fa2d3c2050b4b0d6c3bd458b86621022096c12d0b8d1016202835391ba1be41a9456b96d205d419a43d58e0a0f522adc91f07c513de45f83e287031b941c0837709ee268a2a9c513177d14b621a891d003e266c3dc43e587ca0d4e1cb83531381126e5aa849a8a5703d422d4513954220c4460805707d10f8e49f86eb0702144c1f14523923a18cc21a42cd927a0b3228fc435123a1c1c1984517974210d45df86c906ee02b421883f9927e1bac1c083f90a2716e41cb839b12c61df2276cb690eca1e1c3c4837b11921b941c083f90b720e5c46e84ed06ed13de27b85b888632e8421a8bbf0861141e62489630c8909be13787a889ef23741cb42cd8f120b343cd43e787ce17aa279c3b90bd513b63ae867117962f341428bbf0dbe1a9a26ac92f0b7d133e45f867d07d22efa171c75d0932179c1714431974210c21a7c1ed069e227438940db81b620d2266ca8913b5132e0fc84ca866b2da419a833b12221e1a0c2cb6912420ffa0c0c9ad12b9042e418842b021606140c044c98e36228225ecba313920dda00ccaa112ba00641ff449b80ae0acc03b4491866a0cec3c388af1166166c3554477867e1cdc43e8bcb179a0a1448c88ea88e72ad455b802908cb04e42da4463905613244eb445f917625da192c5e7064910c6218814b084910d65b489ce88632e8441a88bf11ca10965b48922883f1c24182c82d106e184c181893306090df656683ed10662da402b828d09320ddc46e8bbf0dd60df431782850efa076c1cd8c49083d0f1600f899b0d190df656688330c760f143be839b027e268c0658c490c8a1e140ed88e90b620df220fc13f0196268a204c8bb12ee2efa1ffc95d12220b0a1f4c26112220a32171cba31239058647582a302c109f617182af077609f433c4045976e0dea003c045087e2d7c00343e78b321f9c40643b98d5e26ac3cc439b989e25221a9cc4d06a50e5e6268948871330ac61d438596be188a1c0cc550cad04fe62a813e86f70ffc340433f8a2e1a0219dc92d0d850cd61ff86c2864b0ffc36242ef916a0f9a161c6350cb50a3631a8bac84c324c45d6425d920e20a212cc5130cf908fe2ad89d8844b148c1dc415182a220b209dc13b084907de408883a837b1ddc17841b782da24da0d8c4091271068e49e833b1271002e00587cb105220bc0d1882d10da06c4325828e8363229441441a3836e06c44188829001620ec417825d134a20e415a81a306f61d043e5820c836f164441741b18b1220ba0d1c00b023620ea0b5c71711b61bb20a7c57b0c12107a0a6c98506ed04b641a87e511f900de2e98705006d04ae44b883481b7181c315400b801620ba049c7d10fd21f3a03bcb6903ed006e3208b5480171644005401993660fb2005c82f0016006c5b489f90f5a2b344198c37107226d42cc882900ee20b451f85d307c22f8438b8c550032179c21d87050126213c55086d3083224f449c8095106e309428589f114a6129428e88eb107a2a2406d8ba10ad61e2447c894281b720a442588330f5a20dc41d82a106821ccc41885d30e2e10ec38280930fb6202440380db1052174c38b843b0e0a024c134825f04c204ac23a8431083a1c42095c833038e20ec414833911b60004473828d08e6210409540db85a203b406c85630b261f1c14788db07be188427d86a1093616d42748388812b1f1c2cb8595051e181c1ef4093905211dc0b540199052006c62a8be1136a01dc51f83e1105a002c5b489f90f5a2b344198c371072) (ReplayFast.packedGroup 6 0xb242888838808f20e40848837105a140c41d8205001a0d8c01188350b1220c43ed81430b22044c0238023106a20ec0d88109106e0edc2cb85950b0205aa023c82b0112011c082857709a620ec0118835105602240d883b7021220dc0a185950b2e1fbc4a68659033a06ea0d8c83b0b1220c42c8859305e9062e0848837004620d42c48831038a20ec0a187010c22190c207818b076e10820c5c83b0b2222a43c8847910590426084883882c31d745df88c906ee13da084c16102122d541368023106a2f842c48831038a2a845d0883b02861644566835d13e2142c11583b70c9e082c10480910ef21fd4544882d147e0e9c2668375176e179c452820d136e0f84470873d127a06c416687370eba0ddc2118c3702160f8c61288bf12062efc1f5878f0b2a1eea0b0c0111071057e3ae810f86ee042a084c023106a20ec08483b70841042e41d88c906a5042641d8589106216442c982f481e32efc05d40e9840e1832068c595039902ee41d8671080902460448485097620aa012c089090a1b74415402384d6071441c8025105620ec0a18591004606d416480910b2220ec1358023107207140a183b70f22023c0874091840e1fac327851100ff023c3f7402384da008c3ec8589107209ac08981c5004a20ac41d81430b22042403f84130122027c05d82bb05720adc228858f0b2616542cb84890a2a015443288db07660ca418f847f0f760f7c31081ef0cf60eb42e0824f04a2062c3b540bb84da0094415883904d6008c03f8091013e20ec0a181c508262da42c88acd0b12272c4d58a3f01761744470893d083204245aa85d701a2308c416871b1542044c5f0835d065a0ecc1d8887110ea03c407486290b2616542cb822513a6236c3af89b7089e15841e189e90a9e083c4a388390226071461b8055176e076c038409f8fb21dbc2ca85970e72236c4de409184d61ecc41d407f82120a24011882d0a060094415871b04da1f642c4883904d6044c0e2883b06ba050c2c88205001a043c1db83b30762058415d82b711aa0c7c3e784510ede1de4164885900aa042c10e8221005e027c0f7834d133e024403f818b05d20dbc0af876b0c5208e414f827b0449058641d8143040a20e41ae882d0046134c2c8826b001a043c1db810901a20a2428187d90b12044c0e280251056164c2ca859710ca236c23f87bb0e121bc43b785fd03de21c407880550616249a087c83b06ba0cb415b896082130344011882d0a060094415826b0f4a058416540d180461f642c4883904d6044c0e2883b06ba0094415814304220a84084810f068227c411580d10766193c104820d0e5622943bc848508fe1c243b782c710e20eac03189be86670fe45df830b0ffd0b2e3ec860d08fe11f42ca85fe82c31ecc41d410f8046009441586410c8604242ca89bc821320ec3d9826a804720ec13588370046043c2c881b5059220e422d8436804716445668589004a272c4d58a3f01761744470893d107220dc41d82a1099a09ac08981c517c20d7461b882b028609b438d8289021207b44f8822b16d206c41db864f04160824106844f11421de44db80230b122a8401289cb017609ac41d81430b2220e41ae8837045609b44f883b715121cf4415871b0c9e22844db8109089e104c1d989ab099a2b342e888e1127a06c428582a1042230940898be1186e0f7432e867b071a2edc30d82f701d200a41e186ab0359008e5aa8161074a008c1d54161976e11fc38d89ab01761744470893d106e142c6128113038a0a3c3108617044a129c2a789e300e20f0c0b042c79072044c41d835d02860a84163852b04550b2604689f485671974062426b8b1220c2115c49f107507460b6877908b6264a0dec9cb102a26dc415828b0afa0acc0de8330821f0ab408741cd8b2e1fea0dec9cb1056182449581bc835b2da40ba883b02f62e8c2f3870106762d54464878706a62574171837682f72da40ba883b0f1216dc19f816503a1053641d83e30dde30d428583e482630ee41f089cd0be626da08eca3f074e20b43c486b90d56007c4cd89b90e7901f63ec85030c921e942cb85fe808320dc0f6881f118a0e5403e4025811220ec0a18025105a06d43f74025808220ec41c80890286162408e883b028620e41ae8591011201040128109106e1f642c48831020a0cb41db820513221c5c07a87b1037e1fba08ec7ef107608141ae85910112050c0128109106e1f644188105065a0ec41db8113008e15dc26989910526140c14481cd037e06640dd84b90a6600d42cb87090ede157c02a810b0b3903d633486550ded030e22f8499177e0ddc21183e3117e27944aa88d680e320ec3b284150f0e0cfc2dc88c9002e049c0a68352808320ec0448143026220ec41c808902861644020817b00e220dc3ec8589020a1fbc41d859102f62a240da8a3f074e0dd40d981b9037e09b40a18071106e16245db8aa1184620e4089871716d20d7461b811d17461f4c566832d076e0ecc5f085950b2e236c43289d30dee26dc115868516aa0ea40d1873d059a24f419f8765119203d4622887101860d4c1ce84b506ee231446f878705c504c641681b50fdd041608982bb056e23543bc875502620edc3b740f5867e23240d981b9186e20e42c88acd04da03d4623878506021e7418487e3103e209c014875d0d560ddc2ad40f5867e))))) (q (q (q (ReplayFast.packedGroup 6 0xe3c19841b1906a056409c855913362e84316891d036226b2124c721082614fc2ca88da83f7236c29f41f18b2e00dc0bb8721025a20d441c87cb0f9a16543e2816b11b61bdc3bf81fb10760e84154800d0826121c1af878b0ada045417386290bf61a7429441d3865a21fc1af864f0a7d06be5db843082ef165c2978843107600dc209873f11b620e4150832d06be12ba0b9c8db066e100433787391161036e390841303c608e44bc80db0f75051646d84130a0620d43ed87a50c921c7415381c50e122632096c5891061032e41d813510720a8419688830cc603ac33b84d9053614240eb40a78c8624a201bc83b105602240b988350bce20ec0538205001a294c4e684f30d5e20ac04487d317422b340838be1035e07c44c081c715120ea449e80370196308c61b8589028a28fc02385d90492041c0068a5309e61abc54483a9127a176461184a5106a179c41d82050bf21f6c5d08be10a6614bc09689b7087e0e1435c876102ee2d5422f862d06ee074c0854249827e2d5443e87610492042c1bb8bb70eb905ce0b9882c849320d43ed81d383b624ec21c86cb0f5600bc12485870b3905de28188350fb610cc45e414586c620ea09fc83508660e2425187390289032e0538011107100de566800d14a6273427986af105620ec0f88a89075224f40e380a7130206bc28184a5106a179c10280890fa61f6c5d0810717c20ed40bb84e502e21d6451f88430b92205426a85d904b6308c41c8c370ea60d2c01b81bb03a60f344db8577036210fc0668b55070a22ec22f893b10fa0c9431688c906ee1b9446e8397027e268c0658579176e2efa12dc0a7002220e20f8c589106106be0538837002220e20b9c5891062071c0b987f4814f20ec053882d105602243b481c70b261fd2095c5891061029e41a85e7001a294c4e684f30d5e2e845668be1094a0e0454483a9034624f40d780a7025626dc4a5892f09aa1e243b08c3703e21eb4210858916aa2a841f5862d06ee108c1f188bf176e2efa0f8c835035e029c61b85e7001a27343578a5309e62b34415883b07022a241d481a3174224f4252812b136e252c26a87890ec202243e98be10c6228fc21f84350c5a0ddc21183f90b1222fc550863d147e1294529867d0936008421986410e7e0e22053c1af001a27343578a5309e62b34415838115120ea40d188350bce20e43e98ba117c2029c3d684210b122d5461b8aa10e7a0b343b0823b06ee18b41f58537136e212c1ea40a7835e2b340068a53139a13cc357882b10760e0454483a9127a068c0e384a50e2e20d42f3883901121f4c3ed8ba10c6228fc40a84d50f121d841c689b70c4e174c4368705087607c412d8445051e21ec2c9813704de09c425088e709f6029c052848d0d06243c34b8350871b2f8425288350bce2e8421f84350c5a0ddc11d8c36835f2b34415883b070220e404483b509ca210c1c6800d107620d44158c370b122a845f08ba114a6273427986af15120ea449e84a5035e28fc40a84d50f12179c3e9812b136e10fc21a862d06ee068c3b08423074a2a84010867d0c7a2edc1cd43a58712126c31e88bf06ea18fc5db863a871b2a2441a8837184a30dc1c689b710961f2c1ea438d906a179c00689cd0d5e294c27983a903462e8449e84a5105620ec0d78a3f102a13543c4876117c223243e9843f07190e6e45f863b0c7e0dd21c6c50b107610d431683770df223741cb813f1346032c624877d117e2edc5df43898a0620d43d287010c22071420b43818b1220c21bac83b0dd20e24375839b027e268c28380ca858330dc11d4177907604d4160817686df022441d85891062071c1b1c5930fe90d7641681b510ba262c2f2404380860bf219bc573080d00fe435890908ae00fa023caa11062294c4168a3f008e20544a342f591f6239a0d8c1b110690336066803e85d30ed445c8660807f00bc124803e846f15bc11b815d12e10b26566833115121822114c2290ec50b1e544872c806f00dc41a42c388be18b2155caa115121cf2151c135076a05dc04688f6853f19943d84283915a104c1af8855078105de1da817684b310fc12c8691115e166a13dcba300e109d614782750c8d09b6306847d105a192441b87d90a061e942ca85fe838b0714416426b8e2e190c38086f6847720dc612850b021508e641587210e9d0896464875d06ee042c1fc857b117e18242c542218662067645d845f008a06720a2c7a50e121cfc1fa8144843b0fb445d41cd888e1cfa0e2c3fb12ad06c6380844c833b13bc085418b92ba0f1416141618fb610e42cb83368287071c5d18835184a20dc41c8c370a1616e427284670292042209dc1b7114503ce150853112aa0a0c0794113923a0f1422f400f836a04d4397800f034e0aac2c74109872610b4158407f94a620b451f84a50f1a1822023c6af14a620b451f84a5102a245a011c3eb177d00362c48831038a20ec0a18591008e20e400681b50592044c03f8510801b30dc023800d16d2062c5aa8109184620dc1368107004620d45f0858910622a845d08591159a20b451f83a7176e179c38b85950b2e0f5446d8505136e240c3dd83e1105627343c785d111c22a2435887d302760a8c028823b07d615ac0b041138c9e082c1048091020b1de43fa40478b1220c43d9883a801b1624418883b0b2200341028047036a) (q (ReplayFast.packedGroup 6 0x17cc4db883b040a1a4c0068aa10e5a2e8400883d30576128c5aa84a5101a294c1f38a3f0a3a0bbc49e84d510fa1f6c39083610276041c2eb8c2317c204a40ac813912d60b942ac88030f461d143b086fb021616ac1bb8331058504a600883d30576128c5aa800d094a17cc4db880d14a60f9c41d82050d2628fc28e82ef127a135443e8aa106c2041c2eb8c2317c204a2090cacd001a129441a80370be626dc4068a5307ce20ec011820510721a4c51f851d05de24f4083808700220aec2518b550bae04740a488d506c2210c6118c370a0600f439084130fb62e845f0812115121fcc26a8aa110fa04a20a5c4df11e104fe3c58351047a0f3a09dc39f12e607bc3dd83390fee12743ea4129976e179c481833f0802220411241218c1e0abc1cf829d0cfd047641d8023040a0d6c0fb86930022021c281812d006e20d43ed84e70c320cb415d82b706fe0b7c335858f034e06fc06c873f0386036c4b64087804620dc0088838807b00f4325864d051d00f641d8037004620d4096811d040a20e4293835b106e0ad434983a10a0605c4390800d08261f6c3e48087106e140c3ed883910760ad44cb87210f920b7c1ad820506061a4c1d08413039615d401e866f044e0c142e785d505aa1f0c09484b0810f021c39087c50efd021e18280870b9e17542e482d50f860242043c8370a0620e44cb82df10760d6c102830303ee1a4c3c5830502ba17242cf858e807b072c20984d9010e04543c5813b0079047600888388047008c325864d051d008e01b8721106a008c3d6811d0dda11fc481828e823b0474325864d051d047641d800d14a600dc390883500461eb437989b707ce203408d812d17422b345f0892916aa20e461b8a890752068c2c48aa10e7a0b342f3876104760ddc5db875c8047165c011864b0c9a0a3a05bc64f05da140416f878b0241008e0118c23106e16245508b69025a00342528037106a1f6c5d0883b159a041c5f08a530be626dc40689c3127a24e405b811d029604940aa871d0ab222045aa80db107230dc0a28a3f0556147435582cd05921d8421a88c90c5a0ddc1fc8353117e1fe427f40db8396071c2ca80da823b02dc0838acd0b1200345298835006e17cc4db880d138624f449c8023025a12945f08839186e04740b0800d14a62f845668589004620d401b85f3136e203408389c3127a24e405b8c37023a04b441d81c7139616540bb8135008e04fa0bbc595006e00345298be1159a162401188350be626dc4068107138624f449c80b7186e047420981cb090e0d7c09681c71396223441c8c23106e2a845b48ba110760cb415d82b70572128c4518b55147e0aac0238a890eca1474166878707d60c942f389030c5a2324200837710060d4a0b0c145147e14744758595127a04fa0a2c83b026a06c4349413f984620dc5d08835176e240c09f840116aa200c276411d906e20d4481873e816f008c41b8835006e1f2c2ca890302d5008e2cb80230c96193414740238b2a02dc0838acd0b1200345298835006e17cc4db880d138624f449c802302aa0494440814b0ab204740e5883b154204b42528ba117c205845aa8593107e04d451f82ab0a3a0b2435582cd086a1d843168377015a30dc0d783f8816f165441a8037004617cc4db872102c22d5405b8629044d02de61b8be117422b342c4800d14a620344e1893d02aa0494440883b023a072c0968171107e04d415586ab0f12041c49c8b6902ea20d42528aa1147e14740a582c912420c942ac84350c5a0ddc05680b7103e1a4431e88bf06ea18fc5db863a827718a411340238046192c326828e804720ec096811d0396003401b817710720a840f88135028e05241a08589106a2b342f989b7101a04ec15582490f5e1edc10487790b1e165455088350be626dc0068a8903961724529880d138624f42528a3f0a3a23ac5d08789020e24e461b88390bd22f840a28bb70bce1cdc3ae8377015a08ec1fc8459004622fa124c13b0b2a003441d8835006e04b40bb811d039620e415081f108261c8433b867305362e84566858914a617cc4db880d138624f42528135147e14744758789020e24e461b8aa117c22a243968bb70bce12bc39b82a708022d5444083310a2d008e5aa802283e320ec43f81b18a6a20fa09dc11d0b2a00dc39087cb0f8a14140b584b30c2d04762cb811d0b2a236a08ec595020e2b342c4800d14a620d401b85f3136e20344e1893d127204b40d88c37029604942ac8155110207c455084a5174220ec5f0816116aa047409a8a3f0556147435582cd05921d845db8516823b2da45668589001a294c40689c3127a06c401b883502c22d543b28107127220ec09688390542052c092855902aa220426b81f115422e8443f820b04121de441f813b1512071c51f82ab023a272c06d86ab0ec20e320d8c59517422b342c4800d14a620ec01b84130e4205dc41c82a103a604d451f83a71332270c49e84a5106a0d040f882490f6e193c2f989b70a3a23ac3c4810712720aac0968835006e30dc41c81770b122a842098ba1159a2f845db85e70e6e1d741bb842304760fe448188bf054e2efc5aa8a8907d5051651f800d14a620d42f989b70a3a2da425287db17422f840ac8139133615643b081b106ee108c11d83f9028a183c45f8b550f0e247431e869108ba149437d87030b56) (ReplayFast.packedGroup 6 0xcc0da8289105620e4150807508da23341a1802d0c3a013c057408794a613cc35783a9127a068c41b850b184a2da441d8be110622a7c2fb873d0d5605d43c485b706620bc445289b680eb0d2414481b5006625fc327820b041201d400982a5114a00b203ac64f08b6229421740738ef21f8201ec36113ba10ba007c83b026a0d24002803d0aa2120c0078087107604d41a4820505e602341028135069200cc0da82890462090426388950446224c0f7807508f221a201ec03d0fb2008c5d1883b026a0d2401981b5000a0a24566810717c200345298b6900e602240468485011e20ac4e584130e421abc41c86930cc62354104845b065a0d7c1aa8359098603ac14d8629012220c455089c3036e05140888779127a308c0e581c1186e189454489390bb6079447a81d701da1cf4037856700421e1435581750f12029c076883102220e443e482bf07421e7c0be885101f6047c0f789af1089029e2db83310c12205452084d90a7608f436787c70bf9024641585e303ae142426c88ff0ac901ce41d813506f1013e1ca8968807b20dc0078837107604d4019800505120034441803d08261c8401b820b0412013c044808d090a04840978839026620c42f180ca809f20ec09a8378807b20ec09a882b01120de2011c023006606d40028289107601cc390804f0f5a1bcc01e87ad0e421bcc1a48033036a193c1058091125203140a086ed087a1a9423f83650e120f7a01ec03d0e32099c30f80910c961934147404f814e01cc390800d0826008c3ed883b026a06d400282890c9e082c10485f3009e20e415c832d06be03ac261829b017a02242428091081e201c40486a50df61aa42c48831028a1de40e5884d10ae075c11782650f8e1e4c07d40bd907604d41bc40a78d2620e2043c83b0c6216244184073907620ac04485891062071c2c987f4804700cc0028289106e01cc011834f001e1eb40684023906e00cc144883b0e42021c3d686f3014e1eb401981b50512193c19480910046187a053c03d0e25021e41b80330512220c01b8837110620ec10881ed026a0d2401981b50512193c2f988ad009e0ab407c85af065a008c16b81570eda187c05e840f0e0223b41278889107101ce1b7882a801f20ec2c4800f106100f63218928806f1c4c24586430d0e22b2011c83703da0d240318269030e116a002c83b106a00dc011882d00660d2409a8825010e1eb400285510906162403a88310c6212142c780d7077a146411a4005800a029c01b8721001a104c41a8023007a021c3d6812d18462024403883b105a0d24019882501da04d40da8a410fb62e845668be114a620e461b86630be604c44db85eb0a3a04ac03a807310360cb4544868f03561214207835f0752068c0e5870104fa24f437388f116aa159c1e484d5025104ae011882d010e1eb441c883b0d2608242c78631025504b641d882d026a04bc3b481210c61001605380370e42003420980870f5a00f441d8023105a0d240198825026a06d4520883517422b345f08a530e761ce428d880b107230dc3dd864f01d6130c20e85f302621fdc14d8701136e17ac5aa851d000a20ec4168135036a01ec1a48033025e054409089a8800b308c027807310362a2434781ab0752068c49e812303962a840eb873d0f0a0014094cbb709d9013e104803308b6013c45140a78f96021e01e8037106a165c2ca816b11b6240a01ec83b004620b409a8837025e00f43d681210c621da201ec023105a20dc097803d036a20ec09a807b0692290401b88350fb62b34083800d02520d9c2cb86b5010e0814215869b03fe03142ca81ef0a820eb2043ca5315120f6441a8b690e421acc37989b7101a14741d4893d106a2f8441c8c37014e2d543b280868253008c4168837025e00f400681b5107604d403d8037159a04a400888388253294c54483d9105a290441a87210de626dc406851d0752068c49e8b69174220d45f08839186e029c5aa8765010e007c4cd86370052246c142892f09aa1e6c3c387610b1208ec55083770a3e18b2090c83b011a023c2b44087906e142c61280870f0e135422a86ab0e7a1624550403d90760aa41514023806e008c01e87ad106a165c2ca816b11b6240a08ecc45188e0c044428307050e254a011c023106e004441c408797421ae4043883481b702b41fc4087864a247408585e70eb500f601e864b0c9a0a3a01ec0870a0600dc390883b0046081409688350fb620e40088693023a00f41a583210242128c1bf82df0abe19ac0f781290cde089c011883b006e04b4043820510721a4c1ad811d007a0d2c19088430242004441a84a30a060dfc3ed82df0cd6157c0f781290e421e2c18285cf0baa04e43d787b5106a118418a80da82731bd423f828e8253003442185030826098c09c81250b2e165409441398f160d442a483ef051d04a639082050f760ce43fb87d5103a00d43ee82290d05048601b87210e761ce43dd87c70dd9036e41a883b0046140c1a5854b0b9e0b5201ec595025a20ec011820510720d6c0fb83d3056e163c08e81490ef223541b08087002220d415d84a3001a210c61b8503007a00dc39087db159a04843da87af027604a442188350fb6072c0e380db032a05cc09f860f0b5a1e5c17285250c561eec230814b039d04a62e48a890fe604a42dd889b03fa16cc2304129906a))) (q (ReplayFast.packedGroup 6 0x193c00e81410e42104c5b48005051220ec5f0820d089e229423f89b7107230dc384851d11d605d400f801d0c9e20e441d820d08fe104c1da82b5065a0d7c257828e803f09d404984f516aa165414787ed0f0e0f7c481862103de2e8c27d83130f120c34022847b003e003c416864f0e420034209883b041a11fc0a0828f0c420c4c38484f50fda024c22784fb061a11ec4818ba30b2a0f7c0f78b6904ea2d543c38c37114a26dc281889f000a0a245668be10e9a076425c8035042e094c1b48bb70eba0ddc05683e3117e2efc1638112803f308c5db8071188a311c3c2830b0e8e093402784b8802f007441d82090416193c0078a3f105a0014566800d14a620dc6128033110e051c420858910621de45db820d089e22944db8839186e1474285810900b20034529800f147e0e9c41684a5131e2b344758107138624f449c800510622edc5508be1038e12d425580690b92014c54481ad02f6007c00b812713362e8c344818d0d5214e4235405995120162019c005106e0074327800f147e20b4566800d14a600cc2c4844f114a26dc41c8c370a3a142c039800d14a6003c51f83a7105a12944c78acd11d620dc285883b0542041c4e1893d12722a844188005042207b461282090416227c5f08403004e0ecc54481b3176e24140d64073976e2a2402cc9cb16d2003452983a7094a263c4e1893d136e14744758175020e24e45508831184a2f840de81ad02f60614490801f13362e8c02287150061013e01a86828067104c41d820b0c9e0ed428682a9065a0d7c26c80331062083425788390f760d9408440338a1e0e2c4de401d90760824105864f16d20034529800f147e0e9c41684a5131e17ac566810717c220ac4e687d3102a0bbc49e8939003a140c0198887006e16244188aa1008e1de40e381750b922a245db86090e2e113c452802d136e30dc5aa849b07da1e1c2898185009500ce007882d003a140c0838acd001a12945298a3f074e263c2f589cd102a0bbc49e893910561f4c41d82090416193c5b48be1006616244188aa1008e009c0ba8a89037e182438b844f114a00b44db8c3716aa126c1f687870a260614022849906ee02b41f189e5176e2efa025c045009312645df837713ca00e605683e2806f001441d8209028e0ba42c48830806720ac41d83b50c2900760838acd001a003c41684a514a628fc1d3898f0bd6273440a82ef127a24e441587d31076193c5b4800517c220dc612801d006e16244188aa1008e05d45448bb7114a26dc1f68185124201144648031174610d424c8bbf06ee053431788bf130619f200ecc25106e041c566800d001e20b42528a53147e0e9c4c785eb139a2054177893d127220ac3e9883b0c9e2da45f0801d0b1220c4550804702ea2a2445289b7087e06144908045119200c45d1843509320ddc0a6862f09360f744398032806f08244208063028e082c144817905d210b413b88d31062031c366806f0e2e1e0a019cc370b7100c640a8aa10c122f841358839186e2d5411d851309dd00b607a86670971009e3bc893480470b0441c401d907620ac1da8614801f20ec09a802d001e023404780271071003e41d802d001e001401b801d0045009e2d3883a80470a240da8033069204d403d802308e2081420987210062081409a8349006606d414482fd004e08cc263822309c604f40f3403188861c642bf81e100ca25fc05a84d111e2216c0e581051061008e0a9820500b2187200ec83b005a04d41a48205000a06d4011800f07660ec400e82f3006e046c3d68033051200c401c88310092018c217816f016a11c43fa84d1039623c2024c83b005a04d410280490b4a20e2024c02d000a00cc41d8349026a08141798289009208cc17e40498692122c26382ff044500e63ec86e2806316240438830803b00cc14488370062122c00e80650502037405a4037907620ac2c488310b261f82018c83703da122c21580fd02ae058c04082cf048d00b60078005005a02244158413011e1214046883b0f5a0d24144883911aa00c43d6883b090a0832018c5c306be029c39183650b2e2192016c83b001e1eb409a8349006606d40028289001a00dc027872100e6024403d8153104a00b422184710e2621e4018806512fe02d4070885703961fd40b680750202012c024402d90760d240198091104a03b409a81b502a601ec0168839006e013c039872108261f6400787ad000a0a2430e813d06ba00e432181e7069a088c343810309860a0c11582bb0e1a113a053c7210ca2136a048c02d107200dc02785030e42104c3ec883b001e1eb409a80050b2a165c46d809110761e9432485ff0566130c23640918e3207bc37889bc810f20ec2c987e080eb05bc09a81b505fa03a40e840738b1220c2027c83b1056013c2c987e0809f16244184037907200b400787ad000a00dc027883b0412082c3bc864f0282104c1a48033036a0a241e888a508fe10bc13a870908b6165414780f707be18840f780ab0cf5013e2c48830806f20ec104820b105601cc2c48830805b20ec007811b0f5a008c09a8033000a0a245668837005a20e461b8037151220dc5d1883b069200cc0da8289001a193c105820900ea272c04389e301aa206438f804e810f021c09988a5085d00de236835f006d013e21782a4805b001441b883b001e0ec43d681350692) (q (ReplayFast.packedGroup 6 0x13f40f482d705f2207c4ba803d08e61d24014403d96d22f8435581750ad608ec1bb875d030a2574198878700fe2d5201dc843032a06fc418882d0cda0b840fc86b70f1601bc1e783bf030616a4128824f0836063c1d1876a806f30945b480ed09fa0b44234825f16aa09ea004c0170f96005c3d68831007a072c544800f105a20ec10582090ef206a400680050026294c51f83a7094a263c1558acd0f5a20b441d820b041220c43bc81cb0b9200342ee85030fb2193c4208c37020e294c51f83a7094a263c4e1893d12722edc550836110861c842098809100e2da45f085950f8e1f0404085950372193c0068209108220c441c820b0ef2018c1b083270656210c3908413113e20b414481ed00b606e40e5882d0a061f6441c820b041220c43bc889f0c9e155401b81bb0a9a0efc27d874d0c520f7c0f582d311960be417b80df023200ec22b82550746002412b82970e4e0a5202dc8ad0ce612bc314828f081a0a9c16987d511960be401a80df042e0e8c02d824c8103308c0408c23105a20ec105820910621de40e585c9001a177428187d90c9e210461b8839020e294c51f83a7094a263c4e1893d12722edc550836110861c8444f8b6905122f843d785550da215340778b550eca024441685030cda0abc02c81d503f214a40f7835106221e4c1dd409196fe13ec19d861b0c42100420687bb110226dc20e86ab0a3a1cb43c381ad03161e1411280bf17450206456827d095e250420687bb054e1aac4db841d16aa05d43c3872d061a062c198884706f6067425e810a80b7170402d8236807b005c3e5800d001e20b43278017100e2024009884310760cac193800500a6294c51f83a7094a263c1558acd151200f404040878882083c35f40819846193c006883b0412210461b810714a628fc1d3882d094a263c4e1893d12722edc550806306c2210c390841305122f842ca80810f821f1c611800d105a193c4038809108620ec19583270412210441880530a061f6461b8839020e294c51f83a7094a263c4e1893d12722edc10587791542018c390889f05122f8433682af03f214a44a0878b06221aac043882d0cda07e40068503055e1e2c42181bf00b215340f781d5027e0eea043c0750a9a1f542e985cf012a26dc4238ba30a3a05ea040cb7f09f6186c310828f080210343dd87d5119622044db841d01a61aac28e81ad00f71104401407584ba125c4534053882615d4390867309b2121c0b38629022a110427c881305cd00f600281ed001e20ec1048013108220c441c820b0ef2018c193832b002e1eb444f8289007a071c400806900a61f6432788391062210c3908809100e20b43e0805909f618a431082d30b0a01cc147403d90760014007801304122104418820b0ef20c9c1958017113e00f2039c2f708ae232c3ea403d83da20b428187d90c9e20c441c806306c2210c39084131012201c14485950f8e1f0402784fb03f20b843c58059007a174c12e87d5116e152201ec1ed0c9e20b41df854b042a1d34378803c80b3210c0ca8036809f20e4314862105a61eec19c84bf0132232c07380e1063500de0df882d0a0619b417086b703f201bc3c58183077e15342e5821508361cd4249805a8027162401b80170f5a20ec104820b001a294c0078a3f074e20b4252898f000a2b344188aa113861de43948403127a177c41f89cb0392011c5448b6902ea003452989cb102a041c49c883b106e0844612820b0c9e12945f0801d107230dc009850b01e604245db817b0ad62e8c11d85f306ee0a2c0c2875c806f1624007882d001a005c40488070f5a20ec104820b14a628fc1d384a5131e001456688311542270c3bc87290806069c49e85df107e272c0dc81c9008e193c41d800d107200741b0801f06be0cb415a800d08261c8441d820b04121de43278839003a0d8400f835f065a00cc5db8c3716d205d45448a5313962054083893917c200dc327800d186e20e45298815094a2a24304872108262da441d8be1054203cc196835f098603ac257829b12820cc40c28921008a2edc3ae8377015a0fe445f8bbf0a5a0fa45d185f301b226dc39f867d09ae074a01bcc2302f62e8c2f985e7037a15ac0c2815e806731141e4836d05b60b741f985710796112a00fc721082612bc39f88f508fe0a3a00ec64f10721c84209883b0416116c46a8365065a0d7c25787bb11ea07342ed401790760824105864f16d20034529800f147e0e9c41684a5131e0014566810717c2007400b858910622a844e18779127a24e400f8887028e2104031820d114a11fc4db88390a3a23ac0ba8033006e0424136842d057a308c5aa8a8900de1e1c304818b008a23240278903051d013e5298a8916d21e1c4e58c37094a0a242ca8ba302821c2445289b7176e1c8441d8be1137a0f7c2a2852103de09cc13f86db0e2a0df2019c83110760824420864f1072027c0a0820d08fe1c2461b88a5089e2edc03183270656210c083893904161de441685030e42104c44f8b6905122f8413a809309ea2d542ca828f0fda0f7c481862103de2e8c27d8313061a11ec01981ef1072210c418882d0a061d3425c8775079a097410b819504a6093408683aa8067308c0388c45188e1e141858747049a1dd4341401f820e2b340068a53001e28fc1d3882d094a263c2c489c3127a24e455080170a06) (ReplayFast.packedGroup 6 0x4fa027c13700d620ac209871708e2229c2e6804f01c501ae4db81bd12420ffc0238b691242294c51f83a7105a12944c785eb075224f40ba81a3008a011c5b489210b2a165c46d8c3714a628fc40a8413154220c4416806b0a5a0fa45d18903054e2d5424d846f0d2101ae51f882d14a612645df8377015a0fe445f89e517962f3413f86db00521c5422c807680572da40068a53147e0e9c41684a5131e17ac54483a9127a272c02381750b2a165c46d882b186e20545508831034606cc0dc81bf0a061c5c1448be113a6113c4de81bd005a240c378892107fe2d545d181ef0a5a011424c8bbf01860ddc0e480ad07c604dc45f8425024a00aa034c3310309014646d871716d2294c51f83a7105a12944c789d3089e26f44db802d120614745d1805080bf236c38b882d10da229c2e6840d07be125c310890f0995016e46d888112821d442004059806a1ef46114057886a12645df8377015a0fe445f8bcb179a1b6c22c8b55084900e646d8c371072071c5db882d0a061c5c41d8be110ca113c4de84b5096e00b400089030c421bc430b8b5510822e8c27d81ef07d6112424c8bbf03420ddc01588bf0071013e24b890e80931eb461b8aa1106200345298a3f074e20b4252898f0bd62a241d4893d034606cc0dc81bf0a061c5c5b48be10b2a165c46d886513a6113c4db802d0a3a1cb45aa84d50eca1e1c0c58045007a1f4c0248b690f0e1eb461b883910760ecc443871717c2104c4de89030c422e8c07580c30a5a08ac1988165177e308c55a8ab70b6225bc05d4049939a015c2898048807b2da400684a514a60e9c4c789b70a3a13543c385eb075224f40ba81a3008a1eb461b88391076221c55088310e2e2f8441581bd08261eec4818621174603ac21a822b0932308c1bb88c90b6e0f8c0a7862e801316240044037906e222416c8994802f309441b8839186e142c0bd84bd047500260838acd001a003c41684a514a628fc1d3898f0bd600244e6881505de24f449c882b0fa6005c3d6883b0412082c44f864f000a2f8441880470ef2100c0e388011086051c19583271082172454482e906c201a401b803d106e07b438b8809100e1eb43e08053184a20dc38b8bb7147e273440a882d094a2a843048b69159a0e9c4c785eb05de24f40ba8831009e18a431082d3051e20e461b886d0a160bdc4db817b00520fb433e800717460ffc1f485e706f603c2027c83110562da4416883b159a13ec0fc86b712821e2c1eb833108a6109c49083ff06d617bc2f68323009e03b427e82d111d2097c0a1404f81de0d142a5403d95121c5c40488070f5a193c3e080530fb220c441d820910821c5c5db8361105a082c3bc882b038e1724006884316d212945298a3f074e263c2f589cd102a0bbc49e804702ea2a8408389390fa6227c5f0804f105a20ac41881c70b92210c327828909f607e435b86c10f1611641eb8311104606ec22981d50f420a6434c88390426106c02c806a806f0014418883b0412002441580170f5a082c201884100d201b40318361028e0ba4007882d0ef2071c2e48327065600344218801139a2b340238a53147e0e9c252898f05562054327805b0e2e1eb4416883b041608244188779038e172440488070c9e1f0402988d9106e07b438b8bb7151220c40e3883b041608243bc8aa1020e003441684a514a628fc1d3898f0bd60bbc49e8939113e193c1448be1006e18a431082d3051e20e461b82f905ee21b401484570162217c10a84f116fa00f2029c61b098900de6128837176e2a2455084fb03f21b0441c8c370306142c029817b006e0dcc2b1405b95121c5c5db8b69001a20b42528a53147e0e9c4c785eb139a2054177893d008e05d45508107127220ac3e987ad17c21f04009861b009d014e23285ca809f18841478c3710da05fc4db888107da19f400383ff07d20dec01dc499177e0ddc4f280da802720ac41881c7105a13ec35b86c103f20b8418883d70f1611642298839079e208c0dd82990b5207543d08699073a0e8c12889ba8013162441d820900260cac0a38721002e202440387ad0416227c327800d14a6003c51f83a7105a12944c78005159a041c4188aa10556270c3bc893d176e24e441c8c37001220dc084803b03961724544805b151220ec0a380050412210441c87ad041620dc0848361064e0cac421800f159a00342ee8c25106e193c61b8839020e24e45db87211012201c41685950f82013c46c8595001a177432788390a1607b461b810712722edc39084131076227c5b48a3f105a0a245f08a5305c2250435580530c521884169828f054e10343dd82f905f61f545aa89b7083a00d4038851d061a06b410b854f0432207c34a838280a71c84209875f062614a42ae8555062215344be81d5062e0c641b8404f96fe22b427d87af0c3618843688401110200f201dc013159a0014007864f1076227c00b832b064e0824420800d14a628fc1d3882d094a263c155820b10621de4004814710721eb441b8109001a20b44038809108620c40298839106e142c0f68c25186e041c5298a3f074e12944c789c3127a24e45db806306c21c845b4828917c216543e387c10076165441c84130c52188402782d3051e0be4039403b89f607e429486b705c225043c5806f0d56017c01b803b00ea1f542a483df0cbe1a8413d405b81da)))) (q (q (ReplayFast.packedGroup 6 0x23c242808d0b1e21043bc8365107e14040e5897b005622ac223873f03f5006e415883b041221043bc801d107d00660028b69001a003c004808913962b34023882b0826121441d8341105a28fc00d808d1062023c02680230f6e005c5aa8787094a294c1d3898f0bd62054177893d02ea041c49c81ed013a26dc3de809b13c2006402285c304222f8441c8c37176e0d641aa8a89003f2a842f8883116d2096400f4023905620ec104884103e200760e5801c803720ec044882b090a1eb4443820d0035008643685c6802f1c843564013906e140c4af866b051d0026002883b002620dc01188870292051c004842d002e0e4c1588838802f162441840098b1220e40838acd001a294c0078a3f074e20b4252898f138624f449c8aa1106220ec00988370682002401188870f6e00141088b6917c20a8428585c3176e0d645448017000a003c0048013107620dc1a08023110e1edc418882d0e2e084442182a10b86104c4bd8030802f273440a80470c1205d40108b6902ea309461b801702f6259c19a402196d206141988ab5156e00840c485bd0082102c0c04031906e0a841a081ed0512164c2ca85970e52236c15380370066130a011c013106e002441d8023076a16d2011c5891076004c41b8341001200c40078013000a002456680228063139c41c40239076041c0068a53147e0e9c41684a5131e270c49e8939106e084454480390fa620ec1d987ad147e0e9c41684a5131e270c49e8aa1106220dc5b48be10b2a165c00d89d3139a1e3c46f89b70c1205d44608921030a01140188ba30a4612641bb8022807320ac41b87ad003500ce127880e8037104c38b883b0b2a165c46d89bd10721884075822a8027162400d8005107600cc1da801310621d6441581710e2e1f2c2ca85970f8a21943dd80010c4221044a786b6806720ec00d83b50026164c0d2401b8b12004c41d88310036071c2c984a0803f144c01d401b96d22b340068a53001e28fc1d3882d094a263c4e1893d1396011c0ba88151056104c0838939154220c4009871710762f842c985950b2e128446d81cb186e007c2e985a1136e2adc54481bd12420614022801b110e210c2ba8bb7005614fc3da86d90eba0ddc05683f9117e2efc29683e9174619f448180d5054e18dc4ce401b801a003c56689cb008e2da45298a3f074e20b4252898f138624f40ba801f0ba620c45508a89037a06142ca859711b6164c415801300121b840d28865137a006c01e402b9056104c38b8087118e08e200fc0131076164c25081cb0012003c0028039001a0a242ca85971086007c46d882b08261c5c416806703c601d4015401f90760524443882b11b620e4209882d0a061f6438b801f06be158c100803300ea018c42088d50002170c4de83410f8e0c1201cc0130b2616542cb88db001a20ac5668a53001e28fc1d3882d094a263c4e1893d0556140c38b80090dc2069443280510992113c0168b55151200f2019c82d00571f5448788230e12151430540138b1220c4015817110760ed40df87170012003c002800d0f9616542cb87c510ca236c41c82b5002620ec416859710720ad42ca88db0f8a1f2c1da85030e2e104c4de86210de212bc27d8583131207641e684ca802720ac0e38615010a119c09b8149108210b400081e103be0a3c314816901fe08fc009402b8b2600340078a53147e0e9c41684a5131e0aac5668009000a2edc0248aa1106200345298a3f074e20b4252898f0bd62a241d4893d037e2da42ca859711b600ac3e981c70c2a04dc01985950b2e236c5db8049154220c40068a53147e0e9c41684a5131e17ac54483a9127a06fc281871716d2104c01c8051100e20243e387c100a6017c02d89b70d561cb40ba80688073003420985950b2e236c54481bf105a140c38b82890096201c40487c70f82014c02d805f0d5626dc3f88b69001a294c51f83a7105a12944c785eb15120ea449e81750b2e16545db81a3037e0a24490837b007216542cb88db186e104c5db8717105a20ec5f087c100a6015c5d189030bce1dfc04a82a708021d7440187d506ee0164085403993a6022c01c404b91b62edc5298a3f074e20b4252898f0bd60ea40d189d3137a26dc481851d17460cfc01c4033939a011c0ba80330f1206145d183ed12060bd44db403396d2294c51f83a7105a12944c785eb075224f402381751542205430485950b2e236c5db81a30a061c5c5f080330f82014c61b804b136e0ff443685cd16aa0254440878717460cc41bd805680972da45298a3f074e20b4252898f0bd60ea449e8175034610fc490837b00ae2e8c2f380950eba05fc1bb8881015a133c1fc403396d2294c51f83a7105a12944c785eb075224f402381751542205430488db1062068c281871717c2274c2278c37136e00b421f8b5509362484289804a805716542cb88db176e2a84418800d14a628fc1d3882d094a263c2f58a89075224f40d981b9037e140c38b8b6917c220ac4e5804702ea00ac40388090f8e1f04029804f0b2a165c46d871700a620ac61b88391396011c5298a3f102a104c5db8aa110620e9c41684a5131e17ac54483a9127a068c0df87d91076072c0ca81c9003e139c280834106ae00cc611817b00d62a8448186410c4216b45d18b5509f625043c4847702f62754112406b97460a3c39f877f02fe) (q (ReplayFast.packedGroup 6 0x4441b800f105a265c1e985030fb22b3400a88071012000c0068a53147e0e9c41684a5131e270c49e89cb008e2d5446781070bb220ac5508839002220dc28187d9184630dc41d82050bf20a245f0847108fa11fc4db870906ae157c0f7881d0032006c45d83ed12b213843c984a88007000c2e9886d0b2e118c20f4003959a0034529800f147e0e9c41684a5131e270c49e89cb008e233c08385d91076001441c883100120d6c00b882b0e3608141818011106e265c5508503184630dc2fc828917c2000c00d88bb15120a2a00ac8390012005c4158bb70022003c4168997159a30dc2fc802b001a294c51f83a7105a12944c789c3127a272c02388cf020e17644158aa1106220dc2818c2317c211c423e847f0b2a19645d186b9067e232400a88bb15120a2a015c7eb0c96193414740279176006a012c82d106e140c3ec85d30b2e0ebc25c84971186201441b87090a7a09c42e34021801a294c51f83a7105a12944c789c3127a041c2eb8089154220c441c8011106e0a244db851d0e5a23ac4678021004703344ad8964804320e441d829301120cf41a3882d002220dc2818c23186e17e41448be10032006c45d8331032606242cd890904f2120200fc8370c820a3a00ec05d0151000e41583c900321304001807a80372edc4ae82e3008a043a00cc82d127613fc03285730a9206ec12e40179076221c3d68831001e20b40048839002220dc28187d9040a005c0448043038e006400d82bb063e0adc46a876f004e1de4036886100f2028438684ea80371eb438b801f0e2e20ec443800f105a002441c835b002220dc10284d3020e2b340068a53147e0e9c252898f138624f400c89cd008e176441880171512071c3e987ad0a06001400e89b7087e0e1400d84eb005a06fc103401f8dda192c326828e80372d5445d801a803b20b42e9848d0971006e41d8bb710720d6c10285c3067a260404483b107661eb40088c23106e30dc2fc828917c22574171804506ee23240858015188a311c0ed893b1746033c18386cb005e030440e829103de23cc05940199062005c0e380091076010c04483b10766221c3d6800f105a20e400888370fb20814002828900320aec18f82b711aa1dbc3e780270ef216542cb806300da06cc03e807911a2216422b828910b2219446d89d30f761bc442f81ef069a1b5c1d64019802e003c0048005105a20e400888370f5a20ec443835b040a134c2e1833d10620ec41d9809f003220dc3d6882d0a060b2c41881c7051211f423f82070e1206fc0d981990abe12e443181ef006a207410f8243069a091408b808280331fac325864d051d005e566800f0012001400b882b0e361eb441d82bb063e16542cb8505105611c44db87bb08fe00345298a3f074e20b4252898f138624f44e580471072004441b807d16aa233c144883b040a21643ec87cf0fda024c08385d90e362a844188503184630dc5f084130c9616b448183df0dee1c545d181ef0be2230443e888f075a12740ce84ff0496311c3ca857308521d1c1878542802f005c3d6882b090a1fac325864d051d005e3d6882b159a0014007882d147e00244e5800d008e2edc00b8839002220dc3d685031076221c1ad820509a60b2c5aa85c3020e003452983a7094a263c4e1893d0bb2205455088310fb2308c61b828917c211c423e847f136e1c242c985950ede0d5c2af865903de2e8c40e887d08ee232400c810d02b61d741bb810b07c6214c45f85f11182102200cc3b310720a243c08307070e205c02a81970ca5005e3f5864b0c9a0a3a00ac83b05c624742dc8c45188e1e145df8377061625d427b40098012048c0068005001e20b400480171062023441d808f0b1a0ed4044882b0e42006c00e8001002a078404b81df0c52006407f828e80330024044882b001a003c4168485002e20c40b888390742001400c883710760ed443780b9011a023c2c687d90036007400081e1012e00540ef8629003e210c0cd80210bba1ed42c185550a92152c2ea80230c9a0a3a011c837011220ac3908413090a1f241e880250cf622643e1830d03aa1e4c256402190561c8420988ab0472111c2d48595079e219446d878b0f86014a00fc83710561c84209883b065a06ac28080eb039603fc4558239088e1d7c39f8709016d00660b8808d1076023c2c683b50112039404b801b0039005e0048123001a003c4168009011202340478831000a2b344e58019002e02244158721090a1eb4376864b0c9a0a3a00bc01b1056121441d8839186e23545db801d000220b441b8503184600340238aa1020e12945298a3f074e263c2f5881505de24f449c841317c22a2400b8843003e2d541ee87a50c860b2c1cc88910dfa06b440483c7109211ea00fc00d14a620542528aa1151218245b483a7131e17ac177893d02ea041c49c8be10f0e062c022802311922e8c2f380210eba26dc1bb810b07f2214c0184017801a294c40a84a515422a243048b69074e263c2f582ef127a05d40838939082620ec5f0832d065e14041aa8359068e005c5aa8787031601140118ba30bce00843ae89b706ee00ac00f4033905a20dc28187d910561c84242883b0ba621b404e859708c61c2418e83048063154c45f402b90a6042a011c78702ea01140388c45188e1e14184830b0f3a25d40148224803b022441587210826) (ReplayFast.packedGroup 5 0x294c0078a3f074e20b4252898f138624f44e580470bb22054415883b001220e41ad8205002e2a844188011106e140c6118c370bf200141448be116aa233c00185d308e2004c1a5861910b2210c2e6871b08c6200c00d88bb000e0cc454486088027003c41680030ba62b340068a53147e0e9c252898f138624f44e5804716aa233c08385d9102a20ac41d80091072081400082bb1542004441b8503184630dc002828917c225ac2af84b903de0fdc1f8881d110213fc0098a89174618244e2822080330a7c23c4015988a047416e802f13cd001e43585b110ce2422001cacd001a294c0078a3f074e20b4252898f138624f44e5804716aa233c08385d9105620ec0048839040a005c0008aa1002220dc28187d9184630dc2fc800505122f844db800706961e843d18859176e1c6c001895d05c6006c0228377188a311c3c2885311920fe43ce830b12ea22fc0148bbf04c22a241ed4007936e2b340068a53001e28fc1d3882d094a263c4e1893d1396011c5aa88cf020e1764415883b001220e41ad8205002e07dc00082b70b1e0aec5508831002220dc2818c23186e17e4002828917c225ac2af889903de20740038bb7136e2d544e5882b105a140c00684a5147e294c0df84b9151200d40de824311761c54014895d05c6006c02283db06ee31143c288c9051a0cca003c1a710860c8400c885900361c5410e400391760fb44f189e112b2138438a84dd0962056430d82c5095a267a000c017159a0034529800f147e0e9c41684a5131e270c49e8aa1001220e400888370a06308c41d835b186e08142fc80050512041c5f083d3132e0c0c00087d301122a240018a89107220b4008802500422d54324801e8007273440a80470c12176400183fd038a008c006804714a628fc1d3882d094a263c4e1893d136e10fc1c28aa11062140c00c8191000e006a001c107001a294c51f83a7105a12944c789c3127a17644188839002220dc2818c23186e20ec10285f905122f845aa8021119e174c2e683af0eea15dc121803f019a0cc427f8026800320ac41c80090022003c41680010c92007a000c107159a0034529800f147e0e9c41684a5131e270c49e89cb008e176441d8005107220c4004835b002e0cb4415871b040a0c0c0088837132e0f4c0fb8aa10a061f646118c370bf20a245f08b55119e000c242886f0b1e067c0cd81e103ea20740198763136e00044038809002a20ac41683c9127613fc26080650ae601bc2a48183006a007200ac01b11760fb44f080d501360e1c121835703ba1c543df82c4800300043f5864d051d000e5aa883b000a20e4004835b002e20ac38d82050606))) (q (ReplayFast.packedGroup 3 0x4441b87d90ea60d2c15a8289000e0d5c2af81ef103a0e1c00140078e76236c3e4400390721e043b1810d03e500062c480091072004441b883b06b608140068a53001e28fc1d3882d094a263c0028acd10620aac00b81f700020aec15b858f0006010c0e384030ef22a2419087291002172400c81b9106220e441d804311aa01b415b8779038e0a4c0068a53147e0e9c41684a5131e270c49e8aa10022308c61b82050bf20a240838be116aa21642eb80070d56233c00a801b11760cc439689b7014a028c10d8233045a0322001c0091072000415d800f105a004441b882b0006192423c8605051d000e0838acd001a) (q (ReplayFast.packedGroup 1 0x8141da835b03ee0044007882d10620ba441580030f9609b2001c83b076a081441c89a706b607dc10185271082163c17582bd0bc210b403083a106c2) (ReplayFast.packedGroup 0 0x82f001600042c88832800316442c480051076000400488390406))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x8044008848000000880000000000000000000044020000010000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x8044008848000000880000000000000000000044020000010000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H4_R1_H2_R1.H1 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x8044008848000000880000000000000000000044020000010000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 77, 86, 90, 175, 179, 207, 210, 215, 219, 230, 234, 243] 0x8044008848000000880000000000000000000044020000010000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
  · change Q7.OrbitH7.ext p d 89 ≠ false
    have hv : Q7.OrbitH7.ext p d 89 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 24) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
  · change Q7.OrbitH7.ext p d 105 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 40) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 40 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j10.mp hpred)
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
  · change Q7.OrbitH7.ext p d 115 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j12.mp hpred)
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
  · change Q7.OrbitH7.ext p d 121 ≠ false
    have hv : Q7.OrbitH7.ext p d 121 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]

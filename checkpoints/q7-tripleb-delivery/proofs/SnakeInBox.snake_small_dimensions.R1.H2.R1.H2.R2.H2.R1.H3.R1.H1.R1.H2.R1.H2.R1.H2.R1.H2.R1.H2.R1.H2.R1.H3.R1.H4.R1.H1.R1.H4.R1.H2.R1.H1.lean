import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0xf21d439865) (leaf 0x13065927a))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xc758723e)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x102121) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1b62ec4d893) (leaf 0x160eba572))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0xfcdf23e2)) (leaf 0x1ae354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x19e27c4788b) (leaf 0x146685508))) (.fork (.fork (leaf 0x2a0340380600a213824010) (leaf 0xe25bd24e)) (leaf 0x19631461883))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x16e2bc538a3) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xf21a432849) (leaf 0x11361f26a)) (leaf 0x3e86f0dc1b63486509a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xda17426845) (leaf 0xd5da4346)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0xde19c27847)) (.fork (leaf 0x14227c4e891) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x108e0a264)) (leaf 0x1be3646b8c7)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x2023f4768bd)) (.fork (leaf 0x16e27c4c897) (leaf 0x15269d28e))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0xee5d5254)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0x820f41a82d) (leaf 0xb6d66234)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0x1398c2)) (leaf 0x1ce394718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 6 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(bitC h 15 0 0 (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 50 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(prev h 21 7 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(low h 40 [39, 36, 48, 56, 8, 104] (by decide)),(inc h 14 3 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(inc h 28 3 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(prev h 10 6 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 25 3 (by decide))⟩,(up h 107 [108, 111, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 46 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(inc h 17 6 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 26, 22] (by decide)),(inc h 1 7 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x105177) (leaf 0x13666527e))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xced96242)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x24c2983303605c0a013806) (leaf 0x1422741081d)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x14d86a))) (.fork (.fork (leaf 0xd619431823) (leaf 0x102dfe260)) (leaf 0x1e636c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x16224446889) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xe75c7250)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1da3ac728e3)) (leaf 0x1da2b45288d)) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x118e2a26c)) (leaf 0x1fe37c6b8cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1ee3d479873)) (.fork (leaf 0x13623c45883) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xdcdb224a)) (leaf 0x1822fc5b89f))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x2023f44087d)) (.fork (leaf 0x16a2a4528a3) (leaf 0x153876))) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0x10de14266)) (leaf 0x1c23646b859)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x6a054)) (.fork (leaf 0x13e2744d893) (leaf 0x159eac556))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xf5de4258)) (leaf 0x1be33c6584f))) (.fork (.fork (.fork (leaf 0x1021041c821) (leaf 0xbfd782ee)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0xea1cc29833) (leaf 0x128649276)) (leaf 0x1da3a472865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(bitC h 58 0 2 (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 8 6 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(low h 19 [20, 23, 27, 3, 51, 83] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 23 5 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 15 6 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 86 [82, 70, 118] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 29 7 (by decide))⟩,(up h 111 [107, 103, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 12 6 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(inc h 26 6 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 48 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 19 7 (by decide))⟩,(up h 103 [101, 111, 39] (by decide))⟩⟩,⟨⟨⟨(up h 32 [28, 16, 64] (by decide)),(prev h 4 4 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 57 [58, 41, 25] (by decide)),(inc h 34 3 (by decide))⟩,(up h 114 [116, 118, 50] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1f23a473869)) (.fork (leaf 0xf21d42a835) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xd214424809) (leaf 0xcad8e240)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x13a2540e815)) (.fork (leaf 0x1ba2f45089d) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x1021842c851) (leaf 0xffdf825e)) (leaf 0x1e635469893)))) (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x11018f) (leaf 0x14968b288))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xe45c1380)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x1722a452889) (leaf 0x2b7))) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0x115623444)) (leaf 0x1c237c6d8d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1de39c678af)) (.fork (leaf 0x15224444809) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xd9dac248)) (leaf 0x1fa2f45d89d))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0xf61cc2d853)) (.fork (leaf 0x1c22844e891) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0x10ae0e41a)) (leaf 0x3786c0d71a43184b056)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x87)) (.fork (leaf 0x1422644b889) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0xf1ddc256)) (leaf 0x1d636c658c3))) (.fork (.fork (.fork (leaf 0x2782f03e04007a0e81601c) (leaf 0xbbd702de)) (leaf 0x1822c4578a9)) (.fork (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0x124e42274)) (leaf 0x1d639c71863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 7 5 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(inc h 22 6 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(prev h 14 7 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(prev h 28 7 (by decide))⟩,(up h 111 [112, 109, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 11 7 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(prev h 25 7 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(inc h 18 6 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩,⟨⟨⟨(low h 30 [29, 32, 22, 14, 62, 94] (by decide)),(prev h 3 3 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(inc h 33 3 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1fa3b4758ad)) (.fork (leaf 0xfe1ec3985b) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xd259d338)) (leaf 0x17e2ec5989b))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0xde1ac1782b)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x105603262)) (leaf 0x1ea3646a855)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1aa2644a893) (leaf 0x14ee9628c))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xea5cd252)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0x820e41a829) (leaf 0xb2d5e2ba)) (leaf 0x17e2bc5382f)) (.fork (.fork (leaf 0xda1942682d) (leaf 0x138840)) (leaf 0x2023846f8d9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x15a2744680d) (leaf 0x144681286))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xdfdb824c)) (leaf 0x17e2ec4f83f))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1be35c4f897)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x15587a))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x110619430)) (leaf 0x1b23544c859)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x11620c05803)) (.fork (leaf 0x1b62744d88b) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x12e8ac)) (leaf 0x3b8680cf1943184704e))) (.fork (.fork (.fork (leaf 0xca13424845) (leaf 0xc357f2fc)) (leaf 0x1e62ec5b8b3)) (.fork (.fork (leaf 0x1e61cc31833) (leaf 0x12c651278)) (leaf 0x1de39c63867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(prev h 9 6 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 24 3 (by decide))⟩,(up h 106 [108, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 45 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 16 5 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 20] (by decide)),(prev h 0 6 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 112 [111, 108, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 13 5 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 27 4 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(pinD h 21 1 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 50] (by decide)),(prev h 5 4 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨⟨(up h 57 [49, 25, 121] (by decide)),(inc h 35 4 (by decide))⟩,(up h 115 [119, 99, 51] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1d239c728a9)) (.fork (leaf 0xea1cc32855) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xa212422809) (leaf 0x120810)) (leaf 0x1722dc53897))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1ba2744d88d) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0xfedf625e)) (leaf 0x1b6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1f23d4728d5)) (.fork (leaf 0x19e27c4780f) (leaf 0x148689288))) (.fork (.fork (leaf 0xb615429813) (leaf 0xe35bf37c)) (leaf 0x1a632c61883))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x1ce2dc53827) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x114621440)) (leaf 0x1fa3746d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x14624c41803) (leaf 0x141852))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xd7da8248)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1822844e899) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x109e0c416)) (leaf 0x3d86f0d71a43184b056)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x2023c470881)) (.fork (leaf 0x1ae27c4b893) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x12b8a6)) (leaf 0x1d636c678cb))) (.fork (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0xb8d6a236)) (leaf 0x1822c4578ad)) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x122e3e272)) (leaf 0x1d6394718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(inc h 22 4 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(prev h 14 5 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(prev h 28 5 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 11 3 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 25 5 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 94] (by decide)),(inc h 2 4 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(inc h 32 6 (by decide))⟩,(up h 113 [114, 117, 81] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1021e434839) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xd0d9a244)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x15a29416825)) (.fork (leaf 0x17e27c4b81f) (leaf 0x168eca592))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x103e00260)) (leaf 0x1ea3746c8d5)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1a22c448889) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x129822)) (leaf 0x1ce33c638c3))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xb0d5a2b2)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x11ae2e26e)) (leaf 0x1be35c4f85f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x13a2444688b) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x12681c)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x1be33c4f88f)) (.fork (leaf 0x15a29451825) (leaf 0x154878))) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0x134838)) (leaf 0x1f23646b859)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x2402803004003004)) (.fork (leaf 0x13e2744d81b) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xf85e925a)) (leaf 0x1be33c4784f))) (.fork (.fork (.fork (leaf 0xaa13422843) (leaf 0x11e80c)) (leaf 0x1e62ec5a8b3)) (.fork (.fork (leaf 0x1e61ec39863) (leaf 0x12a64d276)) (leaf 0x1ea3b472865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 9 3 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 23 7 (by decide))⟩,(up h 106 [108, 110, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(prev h 0 2 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(inc h 30 4 (by decide))⟩,(up h 111 [107, 79, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 82 [81, 86, 18] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 20 5 (by decide))⟩,(up h 103 [111, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 42] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨⟨(up h 57 [61, 49, 121] (by decide)),(inc h 34 7 (by decide))⟩,(up h 114 [118, 122, 50] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1da3ac6586b)) (.fork (leaf 0x1ea1d432835) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x121892)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0xba16c0e81b)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xce19431843) (leaf 0x1308b0)) (leaf 0x1b635c69853)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1f23dc738b7)) (.fork (leaf 0x14224447889) (leaf 0x1458da))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xe65c5250)) (leaf 0x388390660c818a30842044))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1ea3cc6a8d3)) (.fork (leaf 0x1d22e454889) (leaf 0x2bf))) (.fork (.fork (leaf 0xf61ac3182b) (leaf 0x11762726c)) (leaf 0x1fe37c6d8d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x2023c4778b1)) (.fork (leaf 0x1922a444809) (leaf 0x142854))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xdbdb024a)) (leaf 0x1fa2f45689d))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0xee1cc33863)) (.fork (leaf 0x16629c51883) (leaf 0x152874))) (.fork (.fork (leaf 0x1ce1a433847) (leaf 0x10ce12266)) (leaf 0x1b235c6a8c9)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x5b036)) (.fork (leaf 0x1722844c889) (leaf 0x149862))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xf3de0258)) (leaf 0x10f1cb))) (.fork (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0xbdd742e6)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0x1021c437869) (leaf 0x126645274)) (leaf 0x1e63ac718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(pinD h 8 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 15 4 (by decide))⟩,(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 53 [49, 61, 21] (by decide)),(inc h 29 4 (by decide))⟩,(up h 111 [109, 107, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(inc h 12 4 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 35, 115] (by decide)),(inc h 26 4 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 19 3 (by decide))⟩,(bitC h 36 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 31 [23, 15, 95] (by decide)),(prev h 3 7 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(up h 56 [55, 52, 64] (by decide)),(inc h 33 6 (by decide))⟩,(up h 113 [117, 121, 81] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1e23bc758e7)) (.fork (leaf 0x104a07) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xda14426845) (leaf 0xd45a1246)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x20230440841)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x14f86e))) (.fork (.fork (leaf 0x1ca1b432863) (leaf 0x106e06262)) (leaf 0x3d06e0d81aa3484a054)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x10ea1b)) (.fork (leaf 0x1aa2d44c895) (leaf 0x15069928c))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0x12a8a4)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0x1720e41a829) (leaf 0xb4d62234)) (leaf 0x1de2bc4782f)) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0x11ee36270)) (leaf 0x202384688a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1f23d4798d5)) (.fork (leaf 0x15e27c4888f) (leaf 0x145683504))) (.fork (.fork (leaf 0xe214427811) (leaf 0xe0dba24c)) (leaf 0x1161bf))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x185703604))) (.fork (.fork (leaf 0xd219c32829) (leaf 0x11161b434)) (leaf 0x1be36c4d85b)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x12222408809)) (.fork (leaf 0x1b627c4d893) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xfbdf025c)) (leaf 0x1e2344678c9))) (.fork (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x11f80e)) (leaf 0x1e62ec598a3)) (.fork (.fork (leaf 0x3c83b0740e618829032) (leaf 0x13d84a)) (leaf 0x3d8740e71c431853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(inc h 10 3 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 114] (by decide)),(inc h 24 6 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 92] (by decide)),(inc h 1 3 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(inc h 31 5 (by decide))⟩,(up h 112 [104, 128, 80] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(inc h 13 7 (by decide))⟩,(bitC h 30 1 4 (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(prev h 27 6 (by decide))⟩,(up h 109 [111, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 21 5 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩,⟨⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 36 0 (by decide))⟩,(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1f23a4738e5)) (.fork (leaf 0xfa1d439865) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xa212423809) (leaf 0xc7d8830e)) (leaf 0x17e2e45b8a7))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x13a2340e80d)) (.fork (leaf 0x1422744d895) (leaf 0x1616bb574))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0x12f8ae)) (leaf 0x1ae35469893)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x1448d8))) (.fork (.fork (leaf 0xb615429843) (leaf 0xe2dbe37a)) (leaf 0x19631c61883))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x1578fe))) (.fork (.fork (leaf 0x1d21e434865) (leaf 0x113e2043e)) (leaf 0x1ba36c6a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1de3ac738af)) (.fork (leaf 0x14622c41803) (leaf 0x13be70280))) (.fork (.fork (leaf 0xda1742680d) (leaf 0x124818)) (leaf 0x1822f45d89d))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0xba16c2684b)) (.fork (leaf 0x1c22844f89d) (leaf 0x1508f0))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x10960b414)) (leaf 0x1ae34c63897)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0xeedd63aa)) (leaf 0x1b633c658c3))) (.fork (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xb7d68236)) (leaf 0x3b85f0b015e2a85308e)) (.fork (.fork (leaf 0x1de1bc3584f) (leaf 0x121e3c272)) (leaf 0x1e63ac728e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(prev h 6 6 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(prev h 14 4 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(prev h 28 4 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 25 4 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(prev h 17 7 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 14] (by decide)),(inc h 2 2 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩,⟨⟨(up h 55 [53, 39, 119] (by decide)),(inc h 32 4 (by decide))⟩,(up h 113 [114, 117, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1021e43b875) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x122814)) (leaf 0x1822e45b839))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x7a0d416825)) (.fork (leaf 0x13e26c4b88f) (leaf 0x1686c9590))) (.fork (.fork (leaf 0xe619431823) (leaf 0x1035ff260)) (leaf 0x1ba35469855)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x16228448889) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xe7dc8250)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1de3ac738e3)) (leaf 0x1da2f45688d)) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x1378be)) (leaf 0x1be35c6785f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1ea3cc59873)) (.fork (leaf 0x19626c45883) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xdd5b324a)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x17a2b44e88d)) (.fork (leaf 0x16a2b4528a3) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xee1bc33827) (leaf 0x10e615266)) (leaf 0x1b235c64859)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x2102202402803004)) (.fork (leaf 0x17627c4e89b) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xf75e725a)) (leaf 0x19e32c4784f))) (.fork (.fork (.fork (leaf 0xc612c21803) (leaf 0xc0d7a2f2)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0x1e61d439833) (leaf 0x12964b276)) (leaf 0x1d239452865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 52 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 23 6 (by decide))⟩,(up h 106 [105, 110, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 15 7 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 86 [94, 70, 118] (by decide))⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 111 [107, 103, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 12 7 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 19] (by decide)),(inc h 26 7 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 20 3 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 33 [37, 49, 1] (by decide)),(prev h 4 6 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 57 [58, 25, 121] (by decide)),(inc h 34 5 (by decide))⟩,(up h 114 [116, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1d239c54869)) (.fork (leaf 0xea1942a835) (leaf 0x13466127c))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xcbd9031e)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x13e25c0f817)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x1005f93f0)) (leaf 0x1e636c6b8d3)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x1141f5)) (.fork (leaf 0x11518f) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x1288a0)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1de3ac678cb)) (.fork (leaf 0x1722c454889) (leaf 0x2bb))) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0x1368bc)) (leaf 0x1c237c6b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1de39c5786f)) (.fork (leaf 0x15226444809) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x12589a)) (leaf 0x1fa2f45a8ad))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0xd219c32863)) (.fork (leaf 0x1822844e821) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xee1a433827) (leaf 0x1338b6)) (leaf 0x3d86f0d81ae34863096)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x5602c)) (.fork (leaf 0x1b22644b889) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x12c828)) (leaf 0x394368670cc1963084504a))) (.fork (.fork (.fork (leaf 0x820fc1781f) (leaf 0xbcd722e2)) (leaf 0x1622bc54831)) (.fork (.fork (leaf 0x10a16f) (leaf 0x125643484)) (leaf 0x1e639c718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(prev h 7 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(prev h 22 7 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(bitC h 57 1 3 (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 111 [112, 107, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 19] (by decide)),(pinD h 26 1 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(pinD h 19 0 (by decide))⟩,(low h 101 [102, 103, 97, 109, 69, 37] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 23, 15] (by decide)),(prev h 3 5 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨⟨(bitC h 54 0 4 (by decide)),(prev h 33 4 (by decide))⟩,(up h 113 [115, 121, 81] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0xf61cc3585b) (leaf 0x1408d0))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x123816)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1622bc1882f)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xea1a432863) (leaf 0x105e04406)) (leaf 0x3d06e0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x2023e47a8d9)) (.fork (leaf 0x1aa2d44a893) (leaf 0x14f69752c))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0xeb5cf252)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0x1721041c835) (leaf 0x11a804)) (leaf 0x1de2bc5382f)) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x11de34270)) (leaf 0x2023846e8d1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x10f18d) (leaf 0x144e82502))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xe05b924c)) (leaf 0x1fe2fc5789f))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x14227c4e89b)) (.fork (leaf 0x1ca2b452825) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xf21a433865) (leaf 0x110e1a432)) (leaf 0x1be36c6589b)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x14620c11803)) (.fork (leaf 0x1762744d81b) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xfb5ef25c)) (leaf 0x3b86f0d019e3286304e))) (.fork (.fork (.fork (leaf 0xca15426845) (leaf 0xc4581300)) (leaf 0x1e62dc598a3)) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x12d653278)) (leaf 0x3d8770e71c431853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(pinD h 10 0 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 58] (by decide)),(prev h 24 4 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 45 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(inc h 16 7 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 92] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 87 [83, 119, 23] (by decide))⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(inc h 31 3 (by decide))⟩,(up h 112 [110, 104, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 13 6 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(prev h 27 5 (by decide))⟩,(up h 109 [111, 101, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 21 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 50] (by decide)),(prev h 5 6 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 35 6 (by decide))⟩,(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1e23a473869)) (.fork (leaf 0x1ea1d439865) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xd212422809) (leaf 0xc9d8c240)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0xde13c1780f)) (.fork (leaf 0x17a2844e895) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x1021842f859) (leaf 0xff5f725e)) (leaf 0x1b635469893)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x31c3385709e11e2284300e) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xe615429843) (leaf 0xe3dc037e)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1be35c678c7)) (.fork (leaf 0x1722a453889) (leaf 0x2b3))) (.fork (.fork (leaf 0x1d61b435863) (leaf 0x114e22442)) (leaf 0x1fa3746a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x18628c41803) (leaf 0x13d673282))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xd8daa248)) (leaf 0x1fa2f45d8ad))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0xba16c2a853)) (.fork (leaf 0x1422744c821) (leaf 0x151872))) (.fork (.fork (leaf 0xde1a433847) (leaf 0x10a60d418)) (leaf 0x3d86c0d71a43184b056)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x85)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x1488e0))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0xf0dda256)) (leaf 0x1d633c6588b))) (.fork (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0xb9d6c236)) (leaf 0x1e22c4578ad)) (.fork (.fork (leaf 0x1de1bc2782f) (leaf 0x13a844)) (leaf 0x1d639c718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 7 3 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(inc h 22 5 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(low h 71 [69, 67, 79, 87, 103, 7] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 14 6 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 117] (by decide)),(prev h 28 6 (by decide))⟩,(up h 110 [106, 126, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 11 5 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(prev h 25 6 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(inc h 18 4 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 14, 94] (by decide)),(inc h 2 6 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨⟨(up h 55 [39, 23, 119] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 113 [115, 117, 97] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1fa3b4758e5)) (.fork (leaf 0xfa1ec3985b) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xd1d9c244)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0xde19c17827)) (.fork (leaf 0x1be27c4781f) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x131832)) (leaf 0x1ea3646a8c5)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1a626c49883) (leaf 0x14685c))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xe95cb252)) (leaf 0x1ce35c678c7))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xb1d5c2b6)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0x11be3026e)) (leaf 0x1141df))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x15a2744688b) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xdf5b724c)) (leaf 0x17e2ec5783f))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x1ba3544e895)) (.fork (leaf 0x16a2b4548a5) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x1ce1dc33827) (leaf 0x10fe18268)) (leaf 0x1c23646a899)))) (.fork (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1b62744d893) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xf95eb25a)) (leaf 0x3b86f0d019e3184704e))) (.fork (.fork (.fork (leaf 0xca15422843) (leaf 0xc2d7e23c)) (leaf 0x1762dc598a3)) (.fork (.fork (leaf 0x1e61ec39833) (leaf 0x13c8c8)) (leaf 0x1ea39462865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 9 5 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 106 [108, 98, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 16 3 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(prev h 0 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(inc h 30 6 (by decide))⟩,(bitC h 46 1 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 13 4 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 51 [59, 19, 115] (by decide)),(inc h 27 3 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 20 7 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 5 3 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨⟨(up h 57 [61, 25, 121] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 114 [122, 98, 50] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0xfe1dc39867) (leaf 0x13f84e))) (.fork (.fork (leaf 0xb613425843) (leaf 0xcdd94242)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0xbe16c0f81b)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x1025fd260)) (leaf 0x1e635c69893)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1a224447889) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xe6dc6250)) (leaf 0x1131c5))) (.fork (.fork (.fork (leaf 0x7a0d419825) (leaf 0x1ee3cc6b8d3)) (leaf 0x1622b44682d)) (.fork (.fork (leaf 0x1d61ac3182b) (leaf 0x117e2826c)) (leaf 0x1fe37c6d8cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x2023c4768d1)) (.fork (leaf 0x13623445883) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0xdc5b124a)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x2023c440871)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x10d613266)) (leaf 0x1b235c6a899)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x6604c)) (.fork (leaf 0x1b22e44c889) (leaf 0x1596ab292))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xf4de2258)) (leaf 0x1de3446788f))) (.fork (.fork (.fork (leaf 0x1021041e839) (leaf 0x11d88a)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0xf61d439863) (leaf 0x13b846)) (leaf 0x1ea3b4748e5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(inc h 8 4 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 23 4 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 15 5 (by decide))⟩,(bitC h 33 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 18] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 86 [88, 70, 22] (by decide))⟩,⟨⟨(up h 53 [49, 21, 117] (by decide)),(inc h 29 5 (by decide))⟩,(up h 111 [109, 103, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(inc h 12 5 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(inc h 26 5 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 48 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 19 5 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 28, 64] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 57 [58, 61, 49] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 114 [116, 118, 122] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1021fc3d86f) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xda1742884d) (leaf 0xd55a3246)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0xda19426845)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x10760740c)) (leaf 0x3d06e0d81aa34862054)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1aa2744a815) (leaf 0x14785e))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0xed5d3254)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0x1720e41a819) (leaf 0xb5d64234)) (leaf 0x3b85f0b015e2a84702e)) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x11fe38270)) (leaf 0x1d639c728e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x19e2bc4888f) (leaf 0x145e84506))) (.fork (.fork (leaf 0xc214426811) (leaf 0x12781e)) (leaf 0x202304588a1))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x1568fc))) (.fork (.fork (leaf 0xe21a432829) (leaf 0x111e1c436)) (leaf 0x1b634c4d85b)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x15222414809)) (.fork (leaf 0x1b627c4d88b) (leaf 0x14b866))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xfc5f13e0)) (leaf 0x1a233c48851))) (.fork (.fork (.fork (leaf 0xce12423843) (leaf 0xc658523e)) (leaf 0x17a2e45a835)) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x12f65727a)) (leaf 0x3d8770e81ce38853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(inc h 10 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 24 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(inc h 17 4 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 92] (by decide)),(inc h 1 5 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(inc h 31 7 (by decide))⟩,(up h 113 [114, 115, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 20] (by decide)),(prev h 27 7 (by decide))⟩,(up h 109 [105, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(prev h 21 6 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 33, 51] (by decide)),(inc h 6 3 (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 36 3 (by decide))⟩,(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1e23a4738e5)) (.fork (leaf 0xf21d439835) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0xc758730c)) (leaf 0x1722dc598a7))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0xba1340e80d)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x12f82e)) (leaf 0x1e635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x19e2bc4788b) (leaf 0x144858))) (.fork (.fork (leaf 0x109151) (leaf 0xe2dbe24e)) (leaf 0x1a631461883))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x15787e))) (.fork (.fork (leaf 0xf21a432829) (leaf 0x113e2026a)) (leaf 0x1fa3746d8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1de3ac738cf)) (.fork (leaf 0x12622c41803) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xba1342280d) (leaf 0xd65a5348)) (leaf 0x1822f45d8ad))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0xa213c2684b)) (.fork (leaf 0x1822844f89d) (leaf 0x150870))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x10960b264)) (leaf 0x1be35c698c7)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1ae27c4c897) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xf617c2d81b) (leaf 0xee5d53a8)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0x820f41a81d) (leaf 0x11b806)) (leaf 0x2f8580af1542984702e)) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x12163b272)) (leaf 0x1ce394718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(prev h 6 5 (by decide))⟩,(up h 91 [92, 89, 83] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(bitC h 39 0 4 (by decide)),(inc h 14 4 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(inc h 28 4 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(prev h 10 7 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 25 4 (by decide))⟩,(up h 107 [105, 111, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 13] (by decide)),(prev h 17 6 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 26, 14] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(inc h 32 3 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x106a0b) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xcf597242)) (leaf 0x1822e45b8a9))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x14227c1081f)) (.fork (leaf 0x14227c4d897) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xe619431843) (leaf 0x102dfe3fa)) (leaf 0x1e636c69893)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1a224446889) (leaf 0x14c691520))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xe75c738c)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1ea3cc728e3)) (leaf 0x1da2b45282d)) (.fork (.fork (leaf 0xfa1b435865) (leaf 0x13783e)) (leaf 0x1be35c6789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1ea3cc71873)) (.fork (leaf 0x19623c45883) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xdcdb2362)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x2023fc4087f)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x1538f6))) (.fork (.fork (leaf 0xee1bc33847) (leaf 0x10de14426)) (leaf 0x1f23646b8c9)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x79072)) (.fork (leaf 0x13e2744d88b) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x12d8aa)) (leaf 0x1de33c6584f))) (.fork (.fork (.fork (leaf 0x8e11421803) (leaf 0xc05792f0)) (leaf 0x1e62dc5a8b3)) (.fork (.fork (leaf 0x1e61d439853) (leaf 0x128e4a276)) (leaf 0x1ea3a472865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 8 7 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(prev h 23 5 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(prev h 15 6 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 86 [82, 118, 22] (by decide))⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(prev h 12 6 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 35] (by decide)),(prev h 26 6 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 103 [101, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 35, 1] (by decide)),(prev h 4 5 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨⟨(up h 57 [58, 41, 121] (by decide)),(inc h 34 4 (by decide))⟩,(up h 114 [116, 122, 50] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1d239c64869)) (.fork (leaf 0xfa1d432835) (leaf 0x133e604be))) (.fork (.fork (leaf 0xd216424809) (leaf 0xcb58f240)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0xea1541a815)) (.fork (leaf 0x17a2844e81d) (leaf 0x1646c1298))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xffdf83ee)) (leaf 0x1b635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x3e83f07c0f51c83505a074)) (.fork (leaf 0x11318f) (leaf 0x14968b514))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x128820)) (leaf 0x1ca31461845))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1be36c678cb)) (.fork (leaf 0x1d22a452889) (leaf 0x2b9))) (.fork (.fork (leaf 0x1d61ec3786b) (leaf 0x13683c)) (leaf 0x1c237c6b8cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1de39c6786f)) (.fork (leaf 0x19224444809) (leaf 0x13e675282))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x12581a)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x20238440861)) (.fork (leaf 0x14227448821) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xee1a433847) (leaf 0x133836)) (leaf 0x3d86f0d81ae34863056)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x4f01e)) (.fork (leaf 0x1722644b889) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0xf25dd256)) (leaf 0x1d636c6588b))) (.fork (.fork (.fork (leaf 0x10213d) (leaf 0xbc5712e0)) (leaf 0x1e22c4578a9)) (.fork (.fork (leaf 0x10616f) (leaf 0x125643274)) (leaf 0x1e639c718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 7 6 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 51 4 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 22 6 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(low h 122 [124, 126, 114, 106, 90, 58] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 53 [55, 61, 117] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 111 [112, 107, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 35] (by decide)),(pinD h 26 0 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(inc h 18 7 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩,⟨⟨⟨(bitC h 29 0 0 (by decide)),(prev h 3 4 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨⟨(bitC h 54 0 2 (by decide)),(inc h 33 4 (by decide))⟩,(up h 113 [115, 121, 97] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1fa3b4728ad)) (.fork (leaf 0xfe1ec3585b) (leaf 0x140850))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xd2d9e33a)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1622b41882d)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x105e04262)) (leaf 0x3d06e0d81aa3104a054)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1aa2744a893) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0xeadce252)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0x820e41a819) (leaf 0xb355f2bc)) (leaf 0x15e29c4782f)) (.fork (.fork (leaf 0x1da1b43284d) (leaf 0x1388c0)) (leaf 0x2023846e8d9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x144e82286))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xdfdb836e)) (leaf 0x17e2dc5789f))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1558fa))) (.fork (.fork (leaf 0xe21a433865) (leaf 0x110e1a268)) (leaf 0x1ba36c6585b)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x12620c09803)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xfadee25c)) (leaf 0x378680cf1943184704e))) (.fork (.fork (.fork (leaf 0xca15424845) (leaf 0xc3d802fe)) (leaf 0x1762dc59833)) (.fork (.fork (leaf 0x1e61cc29833) (leaf 0x12ce52278)) (leaf 0x1ce31c53867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(prev h 9 7 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 24 4 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(inc h 16 6 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 12] (by decide)),(prev h 0 7 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩,⟨⟨(up h 54 [50, 38, 118] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 112 [110, 108, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 13 5 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(inc h 27 5 (by decide))⟩,(up h 109 [110, 101, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 21 3 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 42, 50] (by decide)),(prev h 5 5 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨⟨(up h 57 [41, 25, 121] (by decide)),(inc h 35 5 (by decide))⟩,(up h 115 [99, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1d239c72869)) (.fork (leaf 0xea1cc32835) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xb212422809) (leaf 0x120890)) (leaf 0x17e2dc53897))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1422744a88d) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x10aa13) (leaf 0xfedf63ea)) (leaf 0x1e636c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x19e2bc4780f) (leaf 0x148689510))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xe3dc024e)) (leaf 0x1c632c61883))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x1622a453889) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0x114e2226a)) (leaf 0x1c23746a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1de3ac678af)) (.fork (leaf 0x18624c41803) (leaf 0x1418d2))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xd85a9248)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1a233c2884f)) (.fork (leaf 0x1c22844e899) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0x10a60d264)) (leaf 0x3d86f0d81ae3184b056)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x5)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x148860))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0xf05d9256)) (leaf 0x1b633c6588b))) (.fork (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xb956b236)) (leaf 0x1622bc56891)) (.fork (.fork (leaf 0xfe1bc2782f) (leaf 0x12363f272)) (leaf 0x1e63ac738e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(prev h 22 4 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 14 6 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(inc h 28 6 (by decide))⟩,(up h 110 [112, 106, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 11 4 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(inc h 25 6 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(inc h 18 3 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 14, 62] (by decide)),(inc h 2 5 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨⟨(up h 55 [63, 39, 23] (by decide)),(inc h 32 7 (by decide))⟩,(up h 113 [115, 117, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1021e42c839) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xd159b244)) (leaf 0x1f22e45b899))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0xea1941a825)) (.fork (leaf 0x17e27c4781f) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x103e003fe)) (leaf 0x1ba3646a895)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x13625c49883) (leaf 0x14d693524))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x1298a2)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0xb155b2b4)) (leaf 0x3b0580ad1542904602c)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x11b62f26e)) (leaf 0x3bc3f8700df1b43384f05e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x15a2444688b) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xdedb624c)) (leaf 0x1fe2fc5d8af))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1de33c5788f)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1548f8))) (.fork (.fork (leaf 0x1ce1dc33847) (leaf 0x1348b8)) (leaf 0x1b235c4c859)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x640a813024043084)) (.fork (leaf 0x1762744d893) (leaf 0x15ceb2294))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xf8dea25a)) (leaf 0x3b86f0cf1943184704e))) (.fork (.fork (.fork (leaf 0xca13422843) (leaf 0x11e88c)) (leaf 0x1e62d4598a3)) (.fork (.fork (leaf 0x1e61ec39853) (leaf 0x13c848)) (leaf 0x1da39462865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 9 4 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(prev h 23 7 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(prev h 0 3 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 30 5 (by decide))⟩,(low h 111 [112, 109, 103, 127, 79, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 13 3 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 51 [59, 35, 115] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 49 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 20 6 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 50] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨⟨(up h 57 [61, 41, 121] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 114 [118, 98, 50] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0xf21dc39867) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xcd593242)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x13a26c0e81b)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xce19431823) (leaf 0x101dfc260)) (leaf 0x1e635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x16224447889) (leaf 0x14b68f28a))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xe65c5388)) (leaf 0x10e1c5))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0x1be36c6b8d3)) (.fork (leaf 0x1da2c45688d) (leaf 0x63e))) (.fork (.fork (leaf 0x1d61ec35863) (leaf 0x11762744c)) (leaf 0x1be36c6b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x2023c4768e9)) (.fork (leaf 0x11e23445883) (leaf 0x1428d4))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xdbdb035e)) (leaf 0x17a2b44e83d))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1d239434865)) (.fork (leaf 0x1c62cc51883) (leaf 0x1528f4))) (.fork (.fork (leaf 0x1ce1a433827) (leaf 0x10ce12422)) (leaf 0x1f23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x5d03a)) (.fork (leaf 0x1b22844c889) (leaf 0x1498e2))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xf45e1258)) (leaf 0x1be3446788f))) (.fork (.fork (.fork (leaf 0x1021041f839) (leaf 0x11d80a)) (leaf 0x1622b448831)) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x126e46274)) (leaf 0x1da39471865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 8 3 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 23 3 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 44 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 15 4 (by decide))⟩,(bitC h 33 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(finish h)⟩⟩,⟨⟨(up h 53 [49, 61, 117] (by decide)),(prev h 29 4 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(prev h 12 4 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(cycle h [50, 52, 114, 116] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 19, 115] (by decide)),(prev h 26 4 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 19 4 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 28, 64] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 33 7 (by decide))⟩,(up h 114 [113, 118, 50] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1e23bc758cf)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xa21342280d) (leaf 0xd4da2246)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0xba15426845)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x107607262)) (leaf 0x3706c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x110a1f)) (.fork (leaf 0x1aa2d44e895) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0xecdd2254)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0xf20e41a819) (leaf 0xb5563234)) (leaf 0x3b85f0af1542984702e)) (.fork (.fork (leaf 0xe21bc2782f) (leaf 0x11f637270)) (leaf 0x3846f0dc1b034050060))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x19e27c4888f) (leaf 0x145e84286))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xe0dba372)) (leaf 0x2023045f8b1))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1da394568a5)) (.fork (leaf 0x16e2bc548a7) (leaf 0x15687c))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x111e1c268)) (leaf 0x1b634c6585b)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1322240c809)) (.fork (leaf 0x17627c4d88b) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xfbdf03de)) (leaf 0x1a233c64851))) (.fork (.fork (.fork (leaf 0x103145) (leaf 0x11f88e)) (leaf 0x1e62ec59893)) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x13d8ca)) (leaf 0x3b8740e71c431853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(inc h 10 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(inc h 24 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(inc h 17 3 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 60] (by decide)),(inc h 1 4 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 55 [56, 39, 23] (by decide)),(inc h 31 6 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(prev h 13 7 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 27 7 (by decide))⟩,(up h 109 [105, 101, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(prev h 21 5 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩,⟨⟨⟨(bitC h 33 0 1 (by decide)),(pinD h 6 1 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 36 1 (by decide))⟩,(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1d239c728c9)) (.fork (leaf 0xfa1d439835) (leaf 0x13e84c))) (.fork (.fork (leaf 0xd212423809) (leaf 0xc8589310)) (leaf 0x17e2e45b897))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0xda1341680d)) (.fork (leaf 0x17a2744d895) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xfe5f525e)) (leaf 0x1ae35469853)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x15e27c4780f) (leaf 0x147e88288))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xe35bf24e)) (leaf 0x1c631c61883))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x11462126a)) (leaf 0x1ba36c6a85d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1de3ac7386f)) (.fork (leaf 0x18622c41803) (leaf 0x13be704de))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x124898)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0xbe16c2784b)) (.fork (leaf 0x14227c4e821) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x109e0c264)) (leaf 0x1be35c63897)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x16e27c4b893) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0x12b826)) (leaf 0x1d633c658c3))) (.fork (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0xb8569236)) (leaf 0x1622bc568a9)) (.fork (.fork (leaf 0xfe1bc3382f) (leaf 0x12263d272)) (leaf 0x1d6394718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(prev h 6 7 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 22 3 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 14 5 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(inc h 28 5 (by decide))⟩,(up h 110 [109, 106, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 25 5 (by decide))⟩,(up h 107 [111, 99, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 62] (by decide)),(inc h 2 3 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨⟨(up h 55 [51, 63, 23] (by decide)),(inc h 32 5 (by decide))⟩,(up h 113 [114, 117, 97] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1021e43b869) (leaf 0x13766727e))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x122894)) (leaf 0x1f22e45b8a9))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0xda19416825)) (.fork (leaf 0x1be27c4d897) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x1035ff3fc)) (leaf 0x1aa34c4a855)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1a228448889) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xe7dc838e)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1ee3cc738e3)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x11a62d26e)) (leaf 0x1fe37c6b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1ee3cc59873)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x14267d284))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xdd5b3364)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0x10e615428)) (leaf 0x1f23646b899)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x610a212422843084)) (.fork (leaf 0x1b627c4e89b) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xf7de825a)) (leaf 0x1be33c6384f))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xc157b2f4)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0xf61cc31833) (leaf 0x129e4c276)) (leaf 0x1ea3b4728a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(prev h 23 6 (by decide))⟩,(up h 106 [105, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(prev h 15 7 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(inc h 30 3 (by decide))⟩,(up h 111 [107, 127, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(prev h 12 7 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(prev h 26 7 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 20 4 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(prev h 4 7 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 57 [61, 49, 25] (by decide)),(inc h 34 6 (by decide))⟩,(up h 114 [118, 122, 82] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1de3b47586b)) (.fork (leaf 0x1ea1d432855) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x121812)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x4207c0e81b)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x164ec2582))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x130830)) (leaf 0x1b635c69893)))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x1f23dc738d7)) (.fork (leaf 0x12223c46889) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xe5dc4250)) (leaf 0x3883906a0cc19031442044))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1b235c6a8d3)) (.fork (leaf 0x1d22c454889) (leaf 0x2bd))) (.fork (.fork (leaf 0x1d61bc3582b) (leaf 0x116e2626c)) (leaf 0x1be36c6b8cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x114a27)) (.fork (leaf 0x19226444809) (leaf 0x13f677282))) (.fork (.fork (leaf 0xde14427847) (leaf 0xdb5af24a)) (leaf 0x1fa2f45a89d))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0xea1cc32863)) (.fork (leaf 0x1c22844e821) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x1ce1dc34867) (leaf 0x10c611266)) (leaf 0x1c23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x5702e)) (.fork (leaf 0x1422644a889) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x12c8a8)) (leaf 0x10d1cb))) (.fork (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xbd5732e4)) (leaf 0x1622bc48831)) (.fork (.fork (leaf 0x1021c43786d) (leaf 0x125e44274)) (leaf 0x1e63ac718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(pinD h 8 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(inc h 15 3 (by decide))⟩,(low h 98 [100, 102, 106, 114, 66, 34] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 53 [55, 21, 117] (by decide)),(inc h 29 3 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(inc h 12 3 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 115] (by decide)),(inc h 26 3 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(pinD h 19 1 (by decide))⟩,(bitC h 36 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 31 [23, 15, 63] (by decide)),(prev h 3 6 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨⟨(up h 56 [55, 54, 64] (by decide)),(inc h 33 5 (by decide))⟩,(up h 113 [117, 121, 97] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x10e1ed)) (.fork (leaf 0x102a03) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xba14426845) (leaf 0x123896)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0xea1cc1a833)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xd219431845) (leaf 0x106605262)) (leaf 0x3d06c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1aa2744c895) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xf61742d81b) (leaf 0x12a824)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0xf20e41a829) (leaf 0xb4561234)) (leaf 0x17e2bc4782f)) (.fork (.fork (leaf 0xe21bc35867) (leaf 0x11e635270)) (leaf 0x2023846c8a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1f23d4798e5)) (.fork (leaf 0x19e2444788b) (leaf 0x145683286))) (.fork (.fork (leaf 0xc214427811) (leaf 0xe05b9370)) (leaf 0x37c3f8600bf16c2b84f03e))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x16e2a4538a3) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xd219c32849) (leaf 0x11161b268)) (leaf 0x1be36c6585b)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x18620c21803)) (.fork (leaf 0x17627c4d893) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xfb5ef3dc)) (leaf 0x3b86f0d019e3286308e))) (.fork (.fork (.fork (leaf 0x18a19426845) (leaf 0xc4d82302)) (leaf 0x1e62dc59893)) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x12de54278)) (leaf 0x3d8770e81ce31853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(bitC h 53 1 0 (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(pinD h 10 1 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(inc h 24 5 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 13] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 60] (by decide)),(inc h 1 2 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩,⟨⟨(up h 55 [56, 53, 51] (by decide)),(inc h 31 4 (by decide))⟩,(up h 112 [108, 128, 80] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(prev h 13 6 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 27 6 (by decide))⟩,(up h 109 [111, 101, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(prev h 21 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 50, 98] (by decide)),(prev h 5 7 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 35 7 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1f23a4738c9)) (.fork (leaf 0xea1cc2a835) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xb214424809) (leaf 0xca58d240)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x7a0d40e815)) (.fork (leaf 0x1ba2844e88d) (leaf 0x14c868))) (.fork (.fork (leaf 0x1021842e821) (leaf 0xff5f73ec)) (leaf 0x1e6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xe615429813) (leaf 0xe45c124e)) (leaf 0x1aa324628c3))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1de39c678c7)) (.fork (leaf 0x1d22a453889) (leaf 0x2b5))) (.fork (.fork (leaf 0xf61bc35863) (leaf 0x11562326a)) (leaf 0x1ba3544e85d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e07c0780b) (leaf 0x1fe3bc738af)) (.fork (leaf 0x13224444809) (leaf 0x13de74282))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xd95ab248)) (leaf 0x17a2ec5683d))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0xea1cc2a853)) (.fork (leaf 0x1822844e891) (leaf 0x1518f2))) (.fork (.fork (leaf 0xde1a433827) (leaf 0x10ae0e264)) (leaf 0x3d86f0d81ae3484b056)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x7)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x155ea4290))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0xf15db256)) (leaf 0x1d633c6584b))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xba56d236)) (leaf 0x1622bc56831)) (.fork (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0x13a8c4)) (leaf 0x1d639c718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 7 4 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(prev h 22 5 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 14 7 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 61] (by decide)),(inc h 28 7 (by decide))⟩,(up h 110 [106, 78, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 71] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 11 6 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(inc h 25 7 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 47 3 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(inc h 18 5 (by decide))⟩,(up h 101 [103, 117, 37] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(inc h 2 7 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 113 [115, 117, 81] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1da3ac728ad)) (.fork (leaf 0xfa1ec3585b) (leaf 0x13866927e))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xd1d9c336)) (leaf 0x1f22e45b839))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x620bc1682b)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x14e86c))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x1318b2)) (leaf 0x1ea3646a895)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ee39c5b877)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x1468dc))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xe9dcc252)) (leaf 0x1ce35c63847))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xb255d2b8)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x11c63126e)) (leaf 0x116a2b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x15a2744888d) (leaf 0x143856))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xdf5b736c)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0x110619268)) (leaf 0x1b235464859)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1762744d88b) (leaf 0x15d6b3564))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x12e82c)) (leaf 0x3b86f0d019e3284704e))) (.fork (.fork (.fork (leaf 0xaa13424845) (leaf 0xc357f23c)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0x1e61cc31853) (leaf 0x12be50278)) (leaf 0x3d0760e81ca388620a4))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(prev h 9 5 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 106 [108, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 16 4 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(prev h 0 5 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(inc h 30 7 (by decide))⟩,(conC h 10 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(prev h 13 4 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(inc h 27 4 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 49 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(pinD h 21 0 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 5 4 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(up h 57 [49, 41, 121] (by decide)),(inc h 35 3 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xd613425843) (leaf 0xce595242)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x13e26c0f81b)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xd619431843) (leaf 0x1025fd3f8)) (leaf 0x1e635c69853)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x14224446889) (leaf 0x14be9051e))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xe6dc638a)) (leaf 0x1ce324638c3))) (.fork (.fork (.fork (leaf 0x7a0d419815) (leaf 0x1d239c728e3)) (leaf 0x1da2f4568a5)) (.fork (.fork (leaf 0x1d61ec3582b) (leaf 0x11862926c)) (leaf 0x1be36c6789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x2023c4748b1)) (.fork (leaf 0x19623445883) (leaf 0x14167b284))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xdc5b1360)) (leaf 0x1822fc5d8af))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x2023e440879)) (.fork (leaf 0x15a2a4528a3) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x1ce19c31847) (leaf 0x10d613424)) (leaf 0x1b235c6a859)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x6704e)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x159eac292))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xf55e3258)) (leaf 0x19e32c6384f))) (.fork (.fork (.fork (leaf 0x1021041e821) (leaf 0xbf57723a)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0x1e61ec3a873) (leaf 0x13b8c6)) (leaf 0x1da3a4728a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 8 5 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(prev h 23 4 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 15 5 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 10] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 86 [82, 94, 118] (by decide))⟩,⟨⟨(up h 53 [61, 21, 117] (by decide)),(inc h 29 6 (by decide))⟩,(up h 111 [109, 103, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(prev h 12 5 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 35, 115] (by decide)),(prev h 26 5 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(filled h 38 (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 19 6 (by decide))⟩,(up h 103 [101, 99, 39] (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 16, 64] (by decide)),(inc h 4 3 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(up h 57 [58, 61, 121] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 114 [116, 118, 82] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1e23bc738af)) (.fork (leaf 0x1021fc3b86f) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xba1442680d) (leaf 0xd5da4246)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0xea1942a845)) (.fork (leaf 0x14227c4e899) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x1328b4)) (leaf 0x1b235c698c7)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x2023f4768dd)) (.fork (leaf 0x13e2644b893) (leaf 0x1478de))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0xeddd4254)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0x1721e41c835) (leaf 0xb6565234)) (leaf 0x3b8580af1542984702e)) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x139842)) (leaf 0x1e639c728e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x15e27c4788b) (leaf 0x146685286))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x12789e)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1de39c578a7)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x13583a)) (leaf 0x1b632c4d85b)))) (.fork (.fork (.fork (.fork (leaf 0x240280300400420700c010) (leaf 0x19222424809)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x160eba296))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xfcdf225c)) (leaf 0x1b635c6a8d3))) (.fork (.fork (.fork (leaf 0xce13c24847) (leaf 0xc6d8623e)) (leaf 0x1ea2e45a8a5)) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x12fe5827a)) (leaf 0x3d8770e81ce38863066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(inc h 10 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 107 [108, 105, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(inc h 17 5 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 60, 92] (by decide)),(inc h 1 6 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 113 [114, 115, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(pinD h 14 1 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 109 [101, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 16 [14, 12, 8, 32, 48, 80] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 21 7 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 6 4 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 36 4 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2ac27b0ceff155d3d7e77f8aac9ebb3c8c5524f5b9e16293a7accf0b14993d5e7858a4a9eab3c2c5244f539e2e28b2788cf1114393d467888a1a9e273c4c5074f079e26283278ec9ff1e3a3c1c4f84f4f9e3a27b27a6c8cd0d313d2e46686969e9323442474f47919a11ca7a2c8cf01293d0e465808e9e83228479fc6ad0fe93cf617382d69e77235c2e1896b0b813ce62be85c09e6f03644694f3597ba1abc5ef4f33977e3b9c5e04f3182e6235a797c8451086235c02988de9e5b020c03d4f2b8fae1f6476d4f2991aa16bc23882469e4f053c2d74dc991ba09246e482509e4b23542d689650b553c0e5128a271dfb12f404688e09dff2aa47728aaa9e1b2b1c5648f098b122362782cab712522ae2780cad51dda2b5a787c4f511b53c8654a8a93124229a278dca7d019a29fa791cf23151e29f453f8f151e463c647858a8f1e3628fc5278a611e463c2c78b8a8f1e362a4453a8a7714d229745268f2114793c56529891f14a93c6e53f8a7d146a245451b4f239e463c6c7858a511e32290c78a8a331e22288c7878f011e0a3c247868eff1dfa36646cb89b29dfb3bf44e04eff9dfe273a786cf0d13b13c2678489e69e0b3c144fb4f019e02281a787cf0f14293c6e7858f191e2e3c447898a6514ce294c52a8a4f147e290451a8a37145e28745078f1b1e0e3c0c4f789f113d6277c72989dc9e3727fc4fc89fb01a63c6a791cf0b1e323c5c53c8a7b14d23c7c5308a4f14823c865168a251222289a78fca6914a6246c52a4f1d9e3a276c77089dc9e3b3c0c4ef4f1b8a4a234a785ca451dd6291a78ccf171e2a28c278bcf171e323c2c7838f031402280c4fd89ef13e227ac4ef8e5113b93c667898a109e2f3c4450f4f159e2a3c4c7878a129e2b3c445104f1394123ba45054f11942e3b8c50c4f0f9e023c2c5024f019e0a3c044fa4f059e123c144f24f099e1a3c244eb4f0d9e1a3c3c6cb8d9513613c3e77e89be9e1b3bfc4e64f0b9e023c1c4f94f019e0a3c044f14f059e123c144ea4f099e123c2c6ca8d93135d3c2e77e89bc9e133bfc4e54f079e023c0c4f04f019e0a3c044e94f059e0a3c1c6c98d9113593c1e77e89ba9e0b3bfc4e44f039e0227447818f051b1e36344d44f059dfa26da781ceff13893c067808f031b22363c4d54f039dfa26e2780c9c71dff233c4e14efd919626d277dc00912c6002a77cc00912c2002a77bc00912be002a77ac00912ba002a779c00912a6002a778c0091272002a777c00511fe001a776c00511fa001a775c00511f6001a774c00511f2001a773c00111ee000a772c00111ea000a771c00111e6000a770c00111e2000a76fc8d1119a23aa76ec8cf119623a276dc8cd11a2239a76cc8cb119e239276bc00b1192002276ac8c500153b4e460800a9da322fc0054ecf917a002a766c8b500153b2e459800a9d93217c0054ec790ba002a762c85b00153b0e42c800a9d831ee40054ebf8f6e002a75ec7b500153aee3d9800a9d731ec40054eb78d82001a75ac6bf000d3ace35e80069d631aec0034eaf8d72001a756c6b7000d3aae35a80069d531acc0034ea78d62001a752c68b00053a8e34480029d431a1c0014e9f8d0a000a74ec68300053a6e34080029d3319f40054e978cf6002a74ac599000d3a4e2cb80069d2316540034e8f8b26001a746c591000d3a2e2c780069d1316340034e878b16001a742c55b00053a0e2ac80029d0313740034e7f89b6001a73ec4d9000d39ee26b80069cf313540034e7789a6001a73ac4d1000d39ce25680029ce312ac0014e6f8952001a736c4a7000d39ae25280069cd3128c0034e678942001a732c49f000d398e24e80069cc3126c0034e5f8932001a72ec497000d396e23280029cb3118c0014e5788c2000a72ac45f0005394e22e80029ca3116c0014e4f800e11640024e4d800e115c0024e4b800e11540024e49800e114c0024e47800e11440024e45800e113c0024e43800611340004e418006112c0004e3f800611240004e3d8006111c0004e3b800611140004e398006110c0004e37887e002271ac43d001138ce21580089c6310a40044e2f884e0022716c425001138ae1ec80089c530f5c0044e2786220022712c30f0011388e18680089c43084c0024e1f8422001270ec20f0009386e10680049c33082c0024e178412001270ac2070009384e10280049c2307940004e0f83c60002706c1e10011382e0ef80089c1307740044e0783b60022702c1370009380e09a80049c0304cc0024dff826200126fec12f000937ee09680049bf304ac0024df7825200126fac127000937ce09280049be304140004def820600026f6c0ab000937ae05480049bd3029c0024de7814a00126f2c0a30009378e05080049bc3027c0024ddf813a00126eec09b0009376e04c80049bb301e40004dd780ee00026eac0750001374e03980009ba301c40004dcf80da00126e6c06b0009372e03480049b93019c0024dc780ca00126e2c0630009370e03080049b83017c0024dbf80ba00126dec05b000936ee01580009b7300a40004db7804e00026dac025000136ce0028023000d36c60028021000d36be002801f000d36b6002801d000d36ae002801b000d36a60028019000d369e00080170005369600080150005368e00080130005368600080110005367e000800f00053676000800d0005) (ReplayFast.packedGroup 6 0x2a945498aa714a63c7c78d8a55152a14145134f1b945a290478d8a5514a62a545498a35146e032c29188d29e37293c51e8a4d14c629d478d8a8a9eb33d6452e8f5d1e4229c27adcf5d1e423d6c53a8a8d1e462a9a782cae315d943ae5808aff21d62bbc7828af0a1d73d945608f6d1eea3c4e5718aea9ecb3d947898f11151a43ac7ad8a769e272a8c7888a8714fa29fc5508a9512462a4a788d0eb14e629c478f90ef9eae2962875cf571eb2297a7abcf5721d643bc7888f1321da3c72877cf03145543ae86b8a3aa1db43b487588d313f212244fd50ed91be43b487588d313f6121c4fc50ed91ae27ec02c89f8a1d727e482e89faa1d32ec47788bb2a1cf2fac7778beca1cb23745fc822517f5438e87188d3197a0c1465f50e3997a1ea465f50e19a5e418c6984ff59fea356c2068d589feb3fd44714f539af63be46be50df9b063bec6c24f5b9eb2298c7ad90d71e3228fa7accf5921be3c0c7a950dfa1ae28f286ec8d90b0e198c30a50db823a06040bd4fb591ae06140228fb4a1b32da40df8b6aa1af28d47e68a36a1ab2a4c54a85530a9a3b7a869cc2d1882310c6198c35184e252c60e4fd791b2161c3318fd6a1a311b428b50cf91ae05cc6fa8176a19b3b7c865ceeb1db9432623785aea18f15f42df50c59dce08748624eb79d6e3b7a862c1eb03cd430e41189951039430640987fea08b0bc417390450a3542fe687837f1a2142f64178820a177424c85a50b989c611b423350b789c2138c76d50b58d921b3c16b50b391ae16f48578e6f1dbd42c639988e0a15f235c8308e870b7942b613f827b1db942ae0ca8150a153238c434899910e1429e77190a500fa01ea852cddb1bbe06a2851cded1bce06a2850c3fb11c5427e46984ff213b19a4298509b91be3e0476e80471fa5426647188a10f9621a284bc7c70f923b6a84ac5a911a9424e17788dca123234c29a8e75211f150476f508b91ba09446e48347067e387c845508d90fe1efc439508b9bfe3b72844c64f03922352843c6ad0ea5421646a813f21072354088818102b14206064864b007a235283fc6c70d9a3b6a83ec0b111a5417682e805511ad41ee1d3831f067d41e61bb83791db941de19983311db141d6470873913161cea73ac8d30a6a39d429850739f02092a838c73511c141be2a7855111dd41b640488051006201c76f85490a9623ba835cd0f10163442834c76f0ee23b7a833cf811fa141960d4890f0359418e1d988dca0c316ec46b505f86f2044c1a24f4d91ba23847c5873503ee3d3282ec0570916237a82dc5550aae23ba82ccdf51db93f563918fd4a0af236c2fc8634a09b236c325904c9feb35646ad8ff5110a238282ac6270c4623ba829c8db0cca17c431c50518c9618d2827c76b0eca3b7a826c8db09ca19a431b504b882a0a6a824c02f11b9411e3e787cd1db5411625b88e0a087098c46f5041963a2cca81fc9690a7540f6355903b8ea625c43a6503981ba234a81bc63d11b540d639e88e0a0671d4c4b987509d3b1a9c74e8750a063235c7f0892d1f6940be3fc898f0ff940b62b3855ca057160c3fa50299a863bd46a25027863a0ffa812cd0f1a22204c40a8edea047037c46950218c96236a80fc79b1f71407616c894d05a9406e62b8c6aa033332c7798ccca01b35948065017929e0ff280ac61711b1404e18e83f6a023237c1e18262a01f1c5438f82d49fe73fcc6b7500d9fe635b2800d00111c1402e402880311dd40261ff893707e9401e283850d0a6d3fb67f688d8a00b17942ae5003881e0fea7f5c8ab1fd5400614f893f05413ffe425881e9ffb197c2e485c09ff716a47fcc5c90b9a23ba7fbcd0f06f634427facd59082e356a7f9cd691dee35aa7f8c95105b93fa67f488d29fdf17ec2fc8eda9fdb228c7f5c5870c193f8e38e8fe29f87236438a8fc3114a3aac3098e891dbd3fa629889750a653f9e2fb85f51db53f9646d864b0cd2139431b4e739ce63b6a7f1c71b1db53f860be88d69cff39fc76f4fdf8b4e23527e5cfcb11b13f7631d88da9f373e6c4704fdb9f5a3d027ecc7230bee13b42574fd791b217c4451860c9fab1c8476d4fd391be3f444a082629fa3099c46f4fcf8be2238a7e6c4cf11b13f2e2f88fc29f930fe44714f4591b2133c7a24fc78436085476c4fc5867e0d1c6ff83771db93e5e1138f969d571d24755874e9f872364452860c9f833b942f585650ab93efe46b85830b753ef677285650ab93eee35587489f731d444c8874e9f6f228438187489f6b05dc46b4fb39df6213444e88c69f631bbc4c786f29f5f220c443829a9f5b1f4c3ea8eda9f57237c36788430dd53ea645088e29f4f1d444c8874e9f4b1e443cc88ee9f4722c446c4f998eb23e627d0c2ef05ae3e7e14882931db13e7644b86a5101e1fda7cdcf8b0e723e663ae8ede9f2f087c76c4f958b061f542ae4f9391ae170c4bf85bc9f2303840718edc9f1f1c043828eda9f1b1bc446f4f8b91c21cd475887389f133e147c3c289050a3b627c2c2211e793e0e147828d1db13e0613682731db93dfe6c58d9a9e673ccc5e54f7d9e662f227bdcf33178d3de67998bc49eef3ccc5e14f019e022b827bacf0115bd3dce7808adc9ee33c0456d4f6f9e022b62786cf0d15a53db67868ad09ed73c345674f699e1a2b327b3cf0d15953bfe77f8ab49ecb3bfc5594f639dfe)) (q (ReplayFast.packedGroup 6 0x486e638921998ba485e6269215986e447e6108f35a1ca302a7b0cbdb1ec13da65ec8f689ed72f5c7b550e797a63dca872cf7721ca439c5e88f3517c1439e8738beea1cb43945fe4f3397423cca7becb9f1ef93dee5ce8f7aa1d32e647bc4f77a4263ddc8748b97223e2e9a874d0e91769484e5c0921196da483e5ab920d9682482e598920996363d7e5838f67a40e2bca7b7ca9921ad481e87092071ede3d9c55d8a971ebd481e5718ae4a1c32a047a9ca5714d53d564f58f54a1bf27a47aa4f7f9efe437c7a98d80a1bf437c6c44f7f9efe43847a98d7ea1c3437c6c35029a05235048708d36a05340a46a550eda1da34fc8708d34a1db40a46a44f4f9e9e34f48708d329e9f40a46a34f079e0e438c6644f07a032335a7a8cf5121c6331a7a8d01919a93c0e78190e319853c0e80c8cd09ec33d847818f3517d13c0e8738bf69ec343946024f699ed23d8479a8be69ec3439c5fa4f69a1ca300a7b5cf6b1ed23cd45f24f69a1ce2fca7b5d0e518013dce7b98f6b1e6a2f8a7b5d0e717e13dce8728bfe9e673ccc7b9911f175d3dce8748bbc9efb3df47b9911f17593dce8748bba9ef73dec7b9911f17553dce8748bb89ef33de47b9911f17513dce8748bb69ee33dc47b98f63157e3daa7b8cae315d1435e86b8f711ed23d8455e50d795c62b9a7aacf5521ae3c0c7a88f071e9e43b2902c7a911a60c243d288dea0e7052446e814b1c0241ca7aec40b083210547ae50c18d464302901cee70d8a1aa434652019dc612c425750c791ae171c86351ff9dc6020403d51fd91b619a488a51fb9102221c441910b068d47e6772831b021a041a8fbc8d50b9643228fac8d5105e15d42d6506da22a236a87fc88121fd409e4718409204d42e677090b8a157235401d90aaa05b3b94816508da11a238a837c803100a41bc83651f39dce07ac18c81e69de73bcc3b687baa3e31e5c3d287a320fa0b728f7c04b11ae013402788df109616ea77dcefb118d401e80388d29fb33b8c7ec51ed886a207a8f5cf1f0ced3e567728f94a3d314644b6851e9df30bb477c83a9085e10ea8f3c8d502aa24940ab51e591c60ff44a883f89ffb3ff446b51e38c6e236a8f0c5bd11ad477e1fe88e2a3bb0fd447151db87fe238a8ecc61511b1475e30888d8a3ab184c46c51d38c1e2362778cef10cfd47462df88d6a39f170446b51cd8b5e23528e5c29b11c14726773868c9def3bdc45b51c79dde1b0a8e2c6eb11bd470e77c843aa38318e446d51bf8c6a236a8deceeb09bd46ee39d88e0a3731cdc4704fb38f3a3eca8dbcf09119e04828dacee703cd46ce39c88e09f633ec446f51b18dea237a8d7c6ed11bd46b637788dea3573b9408351a9853223828d3c29d11c1469614f88e0a3470a8c47051a19de60c4a8cfc2a111c14676771807aa337092446e51999dc200b28cbc17911ad465612388dca3273bb409c4ef59dea0f6a8c8c17511ad463e0ad88d4a31b055446a518b9dd201ba8c4c15111a9461e0ab88d4a30b056446a51839dca15728c0c26111bd45fe12888dca2fb093c46e517b849623728bcc5ad11a945de2d388d4a2eb3be4461517384d2237a8b8c25f11bd45be43688e2a2db21c4471516b9df6231a8b4c86911c5459e31d88daa2cb21cc471516390de238a8b0c86b11c5457e06b88d2a2bb0354469515b87ee238a8acc53711a5455e77184aea2ab14ec46951538a62234a8a8c53911a5453e31e88daa29b14d44694f158c6e236a788c63311b543be77d8440a26b00fc46e4f639ec644d454e8f2115262a5454f854714fe2a0c53690ef14a63c3c52a5135a26a3c4453f8a7d1e2a3c4453e9135229a43bc5378a571eaa435c7818f511e0e43b47a789e9120a27aa78aca6914da3c54877514d94a602cc52a514b9906413c64251498c6a236a82bc8db0c96415a8a3c15311a9451611582311db1450e47188a30be242a28a0c0bb01723b6289fc6490976146a7dbc6ad1f6d3d0e77e8f42a27b2c5c2e78b18a2770c8476c513981b6234a79cc8d70b8e3ce2857c8d71f2642bc2e58edea1db43b44fe4f119e222a1a7facff51abd44de7fa8d5ca26b3c445444f039e0628a286bd0d7147144ce41c8822a263237401d8dcf049543de1108225042e43dc40d512f9a72211c69d512d822a38140d6512b986609d461a512996d218845b5512799061d7c642512596d218945b54e1791ba092470b824aa2473e1c17582dca243175c0ca8edf1dde3b7288fcba51e3e2e8a88ec60d11b1446e16a891905bd446612688dca22f19a4319511589fe18ca889c6470c6944461e2885311bd443e46e825112060932886c1f50535442e0fa88e0a213417424488d2a20f20bc861510582f6235a881cf1f0cc6199446b88d30792014c7985101823e236433188d6a1ff220c44388e103ea0cfa87ec2db128a0b5287dc8df042e0bfc84d50f9909641fc40d50f79096237a87ac1f5082a0cfa879c75b0eae23ba878c1f106ee0d0a78ec1f508120cfa7aec86f0e06238278dc3c3027e0e8278fc8db1e3e076433688d69e3f19c44694f0b85fe0c044698f19899a14c2804d00911c53c5e46b858720c13c8e08c90649eb30ab43af88e09eb7099446f4eff863a0e9419f4f0d9dc2119a780c8d90afe18743084f058e1a1c2476d50eba1d63c147808f0d1eca2b1477f8f5b1eb23c8c78b8f191e16) (ReplayFast.packedGroup 6 0x3fa29b7c5bb11ad3ab675687f4a6db380c76e536b91ae171c2bd8f3aa6d31efc8b74efb913e3bea73cc5c71dbd4c7e3a4931f0ea639e476f5367899a1d229b2cd0924be4c249b1cd191a363fdc67e8d02a6c31a3c8e4535f84fe46529aec08b267d4d6e58b81911631435e5b4862916d53c8689e8b0524453d967b28f2121ad4d6661e93579822309a9aacb170bb22c629a9cb1703122c62986d30d11bd3a0674088d8a6a32ae408c8ab6a69f235c2be87fd1d26473a9a6ccf11a054d2e94288cb03f14cbe99788d6a6933dd47b1532d91ae3c5c2c3932ca68f2cfc5a3534591ae23642bd91cf1d2240529a1c8d711b215ec8ec8e91239d4d0673b8edea67f045c0d3533d96d218b45b55069990641a4642533b822e0d12744d1d51d12447277dc8491df54ce611782291db146b646f91ad131a3e3299bcb170baa2c6299acbcd250a2f3a740c4c50e9e3a048ea530786ea4c1a999c7531cf21d22998c55f23054cbe2c388451e2e4cb673091cea5c3236430e92e0a657460c76d53299dbe3e643508754a64f31ec648532585fe234a991c05125614c8610191b4a63f237c35087531d6a46c298ed31b1f321d3a98dc973098a4bf298cc2eb05ad399e8bb8e6722f14c5e415883111dd4c564228f16a62733d4988cd071a314c3e17f911aa61b1ab442191b0a6173d6476e5309a452489c7f9922b1eea40347b1530786e623b2982c61f1dbd4c0e16d894705ad4c065a38b5ca5ff12d48ab4eab91a613343a78eab1cfe456297dc8d30f464bea97ecf991dbe1a843a952fb91a6133424291529d2b3a5474591d8a5f345544b8914ca5ef234c29f84c322b14bd6207915aa5e70e9c78d52f18976194c28b52ef91b2161c26688ab22394bb6325863ea5d707ac76c52e99e121fd2962d2c511b14116177853f20894b9e05a80b71db14b963499202a5c723741d5803d23354b862bf91d8a5bf21248b552dd91aa385c94d918ca5b742248e052d982823b6296bd06f258211bc8f450b3a38a46b475490b2a5ab0c6c18c8ed8a5a7042c08f91aaa5a3042c09d91aaa59f212c40d52cda2f624f48be52cb9cee39f48ac52c98f821f0c76d52c78c8e18fa962c4c10c3e4b0e80a898123a94ade3e092b6a583201c4048edea40312fc90052bf827e414446a52bd91aa061401d91e6a57720bc41352b9844202dc94752b78d22480a89dc31f22754ad608b83b103ea43d44aa833ca56707a48da52b1806202dc09e9198a55f044c8c252ad91c6103c0cc90a0a5572384207808523954aa633288d8a54f238c205819722b54a9646e8035252d4a8e0f691b4a5430cbc1968ed8a53f23541d88117253b46244979146a53706040c28edca533022c8e5529791ba07d41d8919aa52b235401d8185230d4a4e46a81c50216451a948c8e310fe1f148b0528f8066051c8cc528d89ee455a945c233046a3b62944c6a723914a1e46e878705ee2382752ce9f1d4a1fd2942c1f711b94a0e46d864722cd4a0646d85031e213d3e6898f4ea4ff33b4682527d99da33fa781ccdf19663c0a93dcc89193949e690a8c78a4ef317c63c527598be31ca905cc39189d43968728c22a427303461150e7981a30a2874d0e921cd3dde5b78b829ee72dbc5c44f79a4122d6290bcb4316b1487e5a18b5e9ebf3d7c5995207a40e2c3a910caf5161d48769038b08a4472bd458450e3a1c6488c68050e3a1c648749108ce0a1c7438c677521da43a3c0c90f8cb4a43b486c90e8c9ea437486490d8c8aa433485490c8c74a42b485490b8c60a42b447c90a8c50a23f3cd488f8c3a9e6b439479a8c24a1cb43947bc8f731eee2f52872d0e5181d3de69088f7924262e6a908d20f24222e12907d20d241e2dc2906d209241a2d6a904d20924162d12904cf5f24122cd27afcf671ebe2c7a7b3d2071ece2c2a796cee31b463e0c79652079ede481c57b511391b604fc88988d4a4e7367c6ce8ee1009a3f1c0165271a40a1eaa866c27f0df61bf413d90cca24317540c99120a00b1f0c77285830ad64012937c7af092949b642b869ca4d7215c249526991761242933c8b90d35499645c8836a4c70c2c1415261884610827fac43902453d4e21b81d2a1c310dc0804f57886e02427b2cf651ead435e7b28a8321ae438454d4f6f9eca3dbc7a98a84a05340a47fa522da05248b2914d2292459497e6868d1ea4bb342c68f525b9a1a347292ccd0b1a39495e6738cfaa4ab339c67c525399523c1a928cc81192d493e63f8c96a49b320464a524b98fe3252924cc5718d9491e6178c44a48b30c46225243985e311a920cc31188d48fe7b08c189e672e3c799523d97223cca91dcb6516f548e65b38b7ca46f2cec5a75235967a2d42875d0eb165548ce8758b289eaf2a0c7b74f659eca3d5c52d4f6594ae29ba7bfcd731efd3d8e6b88f7e9edb35cc6bb4f759ae235da918d23116253c4e9188b10a1d748c48758b149ee33dc457c5231a4623c4c7ba8f6d1ec63d9456152319ee22bf2917cf7115f53dfe6ba8f7e9fe7359c7f94ff59aae3fd2916cd551fe944de6a99136a457354489b50299a5a40a2914cd2b205143b669490eca44f349c8764f4f9a4a3d3a912cd231e9d488e67590e3a4423372783ccbb1e0d3d4665c8f50a03332dc80c90e31989406680c8cd2a443487c9108cb121c63302910d019199d487e64d921d990e))) (q (q (ReplayFast.packedGroup 6 0x529646d865d0c8a4702a51c7cf103552863c287809f57237c3568faaa31f23548c789072309527e17388e0a93b236c788897722cd3cfe4218f3ea937211440d5499844a2372a4bd30701f203f483c54959c3a3b72a49c1a71bca06b2a48c8d916a644a45ae8b72a627489c9fb9312a767346491350d3a1a64eca86dd0db11ad523e01b818502b952360f8929aa917235c2e3857b239d522646c938b1d123aaa7f5cfeb11b1521e38987171db5521638b84cb22ad520e8809102a24b2da45b591250c5e23baa40c28d03d208549ba547f8066466aa3ecb7916a62d72a3dc48328f311b47865477a1ae4cf476f547582160572a39c8dd223224ec8bd541f9f5a507aa38c0ad015e3b62a1dc3871dba204ca1d51319c2e44c476e546f994a341c7a8946da7ee33d2a35c8d50282510aa34c93b2349519e25b8edea8cb0e1c76e54638a06140476d5461a2ba245c8af545f9f9a1d22a2ec8db0a065122a2dc7970e9151662f89457914a21d2a2ad05111b55126a2488daa8a7199488e545180a64042a27c7ff12fe1fe2a26c6490976145aa21c8d50756510a940d28111b5512e8218fd122221abc3fa54498c8e46faa23c5e9110621d2a22c5f1114621d2a21c03d228d51069428eff11b950fe0239038a87b46ac1a78344a8773ba476f543991ba07d484554378d564722a1ac1d51fc150ce46b919712124412a18c10b285f07140d3542d821e0cfaa15c27911d950a60e681a6a84f236c78f93cb1e2150964288f40a10f1e5c8435283a506236a7dacfb511a5508e352874ca503198c94054218f7e507e4508874a507198c941541d81124692a0dcf371bba4572a0cc4351f0939ce72d8ea31ce5505e60e8c3f1812484aa0ac2eb05164c0aa09c8a322d1504658b8b190326065476e508f8a7e423a8a8c1f51f5d46368a38dfb23194536469914d12de45426fec1a71bfa06aaa07c8dd03de45faa06c0e501ce23b2a05ce211db9502646a8573105e45da809c8e30812404a884c0592212237aa03c3a521e950161bb940383e20cf2a00cde91bc60692956c5670ad2102c77f51db91c6476c19992ad20ed476e471840f23be476c0cb8f82a55b3e0c95653ff9f0e4c62871c8d7023a06048cb51b99dda3b7a81ac8e1206a46e29b2c8db09e64522897d12f26c93d56272914e9ee34d4458288d711aa2bc49a98f71161a2c82984d12f26114e9e9d38f5527524cd49a890e2a4a74e9c9294f039eaa4e9c7814f4fa25e3d3a912d12f244940669d39018a45f4d4491750e9a66a43a27b5d3351ed5483e9a893a9241e2e227b4d3351ed148fe99a923e9e274d4478953fda6a23dc2903d3a926a2481a918d351246148569d4933526a248546394f35a6a24cd49d48f34a1cb4ea49a8933521c93de69a893a91ef148369a893a9241948669d4933526a2486288fd3a926a24cd488f8c4ea43b4ea49a8921ca4234d449d49210a7f74ea49a8920f17053d7e9a893a91ebd3d9e9a893a91ecd3dbe9a893a91edd3d969a893a91ec948269a893a924122d7a91bd233246d48d69199234a4f34d4499a93a924f148a68979228a05344bc814522da25e48b2876d12f21d9489e8979226a4af3d5492b52559eaa49527a8d3a71ea13c1e9d38cab1e0d4fe67aa8ce2a7ef3d5467253f589d613bc76d53f389d613bc7954dc7a28e371c8c25117a22e236a9f8cedd20f207c41a053ef905220b447753ed91a6392423c9090a7bf23548fb846f0b964f7a9f5cedf25821a8c3fd53e98bda17bc46b86630b0e3a9476d8e591e2d4f9e9de91a111d94f96334863ea7c71c3c3888edaa6d321fc9b453e191aa47349efc97b21294f768c889311fc14f6e46a803d038a4a7a9eccc33219a30d29ebcb69037a2daa9eac5f11fb94f4e4228822a7a308741118ed8a79f2384045841523514f3647185f1114a45a29e5c5f111b14f26262874ca78f2364451858723b14f1654a854715254f0e52984e914a94f0646d85f111b6199431953bfa7524d447b390411ebe44f458253bd84de09c447653bb8f2e1e029dccf8103fe45ca9dbd285052e3bf483853b5822e4ed29aec41526b94ed601e83b102b94ece60f88df1882310c9d8d12b184e4ebe6038c10a75b30f461f912b180e484a764d12f1a124d8c92f922d244e4e967f9922b201a4e92761cec31d921ff2875c5ed11b54e8e8418f80a75748143cb901ca4674d4491993ab1606437c9d190eaa7573c4c87550dfa6a62bba7aaccd90fa2336a9d4d3a91eaa11c486f53a991aa237486f80411ea94e9e657937319594e966bc8f7ea7473dc491853a189f2131c8ab539f877a0e829ced13d15e14e6e46a8031074e4e6608b9146a72f235c2bd85d5239d4abe0c092aea72b228c3e58874a7273b6c27e847f1e193ab675687fc9d530bac1704eb59d6a3aa43a55315a62a235a7decedb208e16147de5391809a4e329c7c8d51db61594733538d80624662729ce531ca2454a9c5d1591cbe454a9c4c8e3114a458a9c3c5430a8a23ba9c2c8d30a7e13048aa538391c24a1425d9070a06b25b481a538191a63b7c23d9090a6ff234c29f84c122b14126824804323314df646a83b111aa045c94f833f006a4baa9bdc3bf07414de63568800a6ef237c425848523894dd610091b4a6e74dcc17b88dca6e71e3c4705371806a4662734ce6d1cd214527f4c8d3099a) (ReplayFast.packedGroup 6 0x3dee9188f7a9e6748c491c8b631e662ddc91f8b8b248e3df480d93f9249630aca6f8c4124b23154ab09308a1d348c487455cba4623df291ed231247957269188f329e6b48c479a50e5a462439288fd231223d571e451954cab8b26148b255c399fa54bc683912f24be33c49848ce920d6346285ac8dd050e0b9c85a55c18176012c8cc538791b64e1c3288f14ab7f238c441870322dd434e61690d2ab7b238c38a9168ab771f24a7d4e2d822a0de41a2534796ee51f489493469c5f38bc7168344ab73418c3ed87d1067d53c646b847d29e156de45584cb2ac556d646b857d0ba2473a9a2c8d9268a25cc9a155b3962e176c58c55b18d421d6481955af98661bf461a52fba5f619cc46955ad880e470aad5c7f5133e1fdaad4c5dd25054d269188cfd243e2dcc5c38f7b1822309c61e8c5318c631dc64694cd2a5e341c92f92171eee43a4909920b24ea49ec6798d032691489633985870c314d2668d922720523fcc9a4900d226e489468a8d1720d633a493e55819a1e344440a9580ab4f21fca1055a58c86193447755a388fa172c8f0548ba9164c72a33d46711c156867778edeab3f021c064559d9f3255142628fb89f3737fc1a35467a8ce3e6aacdc8db0be255c2a9ec47f2a79551e47087592a8d566696086a50ffd565e6d38da11f3d565646f917312163d6aac9c8df0792014c8b85591a926563e8968edcab1b16148c1558baa560e2c41155898f96206aac3c8e30e3e45a2ac2c419081245b2a98c8e30f8a54c2779c54b1de548c65ca95291725495e92b92312b062c32918d2311649560e58b8b19160a24d458155819a1e50ec688552baa56210c46f557f886a55f61439318aaf739ac76f5579834e38240d45111a2220ef43fe5577899a5222abac6a709023b6aab9c4cd271555c646d86631e2155be0fe91b4aadb23543239408a723050c9c8556b89ee13ec76d556991be014c17f9170aacf061c0c188ecaacb1f147f78874a2af12cc8ab55638e92265c3a54dc991ba0b9c0fa8dc8aac3319c68c8c7b1a0e3244a87946caabf2bc491088d516422c8c9a98b03244554fe10b953eaabb235c242953caab719942729158aab31994272863eaaaf1994272863eaaab1c6c7dd55538e3e3e12aa1c8d508de550aaa8c8451cf217128bcc8d50b8e15bc8bc554f8f36481416c505d835a524c7008f80a213442482e88d2aa9b161c42287f4aa6f54dc786554b91a619842a19154aa933cbc79855478d2a40d2aa2cf991dbe1a943a955439cc24f82aa0c2ed11d954fe17382dea7c74f8ca5a553d91ae19cc78b4fe991a61e8c7f4553b835a244c0d755318e1654c2a9ccb6903722daa8cfc8e1233e244c8d1553780822372a98c87f2a6154d63328f10a47348e45a98b60aa671b4c40e4e7b8a3239ec28b553191c645844c491649ed713dc27d8f2aa7ef3c3c8df53c391a629f49e18f64a4a7494c9fb4f079e0e4fda92acf0724a93dee7bd8f6a9e273c4c5925257a4622c9a9fbd3f724ad54be9fb8cf69ec340646448ca29ed33da499a8f61183554b67b48c16a7f33da460a5019a0324fe27a8cca71ea13c9e2388f26aa5721141e688d6aa53072432d88d4a8973f4ca255507a12e541aa82cda52a0952d672094b4a9371b4ca4d55279c861f5c83f9285239153d672094f4a8af1c0ca2b529991c2105494c54418d2251027aac8db0cd23d529ead3d511b54abe95788d4a7db391c9f653b5838a4ed29c8c0af27214b963e092e4aa4b0e9483190c2a51b179c25a928ca5a704ec969528f844e4a3a796cd9d1e59548e20c8892aa2308aca884fbd9c863ef2a6dc04b29b552061969480a3731bec85686fd237150ee1c4943aa7bb4f7446b4efb8f423bea966d2cd11b94ade38492b69e974a147a55221a45e48827ecc4cb1fb1538e2f094e2aa431b4c3688edaaa3f22848b2551d9106458aa8dc8a522c554668da8ed8aa2f238c83b915aaa2b01448b85513834a045c46a52ed89e6198c2f892eca6d3238c38188a126d154461949374aa1f32947a8550da0fe237aa85c48520c154263e887cb22b5541e76d85810bbe53eaa82d2a126e9540ea8188e2a5474a8c76c55038e06220c2f19388a9d71c0ca75550188e2466aa7fc70311c553f646a846d281153ee2b59182a9f31f2c47154f79d5a3b7aa7ace3d0e021aaca5a54f3a77a45faa78c5cb23a153be4479174a9db1a949978edea9d73caca2bc8830bc6515aa74cfbd1db5539e19183251db153962348f0ca9c712d4a4254e185fe0b827dece3f1c76177c7de513991a644e44849038a9bf494c92a54dd91b6198c36994c6a9b702bc09e938ca9b33d9c7af904126a62c0aa5fd4bf224e2382884d109090e235aa6bc78511c1535646991391216408aa69cddb1bbe06aaa68c7bd10864aeaa67cc8d299b4fe46509018a997236c78a91bf130e2362a64c64b296d531ea608f109bd3379c6f681aa9bc7378c6f481aaa98b146c4b2851c9cf3172c73c54c38c9618fca60c5ef0bda3b6aa5fcc8305623212a5eca95152603ac9e288d2a957378ca5554bb8cca234aa5cc88d22e9422646d9089296f3c544c391bea96b425c34891c89e0730cc4a58c34a4f749ec78154b3a6aa4f62a58c8db0cc6459aa57c8db0da21b4c76d85ed237d52b68358d0319d233c2a55cde9035152a670e90a31db9529e2818501208d)) (q (ReplayFast.packedGroup 6 0x4a22b51d3730f0a0b5ab50c7850a2d5a7e01a937102c6461ab4ec6ad2c7d455e2659156ad3708fc8f3568ba43a5a2ab4ccf99096e41d2b23c4e509e6591ab4bc4ef0bda3e3cb48569589063c32b49c6ff26395a462f685ef20fe530484b9288ad1f4dcc3c282d8a5131a44944568581865a12b46c1972ce1569e38195a6a6834d0c86e8ead26824472b45d041273a584a9d6cc1f11be304c61393acad131e9c8b553bb8dfe4eeab43ce491c9a59ca9c0d37f27015a160609146ad071a4435491c8ad035904b3fd54728cd59f63489070a7c717e42fd907f1fde1aa49f15633aa52192cb1951559c9a392c847915512d24dfab3dcb692c2a2daa9f6d08f27da11e4b3cc97122a959dea9096758f361e02a72c47729ca3b6ab39d2c10ffe40bc351857f1dbd59c608591aaacdf3bac7c0566d91563cfab35c57f205d4bd6471828725e959a67758edeaccf045c8b25665ac160b7ab31ce5f0a295986406881111dd594eb298edaacbf0d2c1a3565d90263b7ab2dc6fb1dbd52d6a5a88daa9b31ab4a6c53a7952652f46de8edca9b31e8ca27c4cd1156558a9a4d22b2019570e200840511d9459620c887f067d52d6a5a870322c9587eb0f95c2ac3b587cb0e9348ac27584ca2794d8a0335874b09944f20313cceb0e961f1e6544beb0f912e9d93587c76453bfac26513c9df5309ac3e4c22918d613289e587491893a6a4175874905520fa89e584c9075249ac3a492280dd61d2035481ea279206a42b5874a27961324624852872d44f2c2643927bcd44f2c263de2906d44f2c26483290cd61d2c26513c9189218a43b513c90e5211a89e584c90853fba89e584c9fd4f5fa89e584c7af4f67a89e3d9a7b2d44f1ec94106b099040a413584ca279208a46f584c91b5233ac2648cc59d8b50a4f35874b09944f246249e27f9d61f1fe54036b0f900cacb358746295657ac262ce2846d613166d5086b0e8c54acab07040c19184a2cb52d408b8391071645941c594b5072258e443f9655284145963e588a122ca423420c833eacab17c446c51ef8bf217ec83f8826a7771b249dd4f55822e102c1a4564591ba192489f964523d1592e4698665211e40fc8ac54b591c652d414a839107160e4c46c964b1eaa237ab29d0470b0a1fd27aac8e32a56045c205963920120d241a5895b2ca1593646f87a309024712a5ad4b511b2593446e4eaf9dca3e7ab25c8d907220e2c08b840b2c720d244ad964a9cd339a47cc8edf1d5e46eab26c8e307220e2c1cb83932a56045c20596390692256cb2588df2c9a59441a58f552012477ca94864b032e594c8a34f5591c60e441ca839707260efc1a588d72012477c33181971f3e453c7aa80351e1e4fd446991ef2331594e01a8f9eaca322ac3de964f8d5a1ffa8f7c58123dd593647196112982456c8f28ee105260a441a58fa31db246ac3de8f091e7d592e1c8838b072a0e5c1c9952b1e364e7c46b85870f7a574ab24c8ad2ac5591e46982ff05a953d616b891d05bd59062be88092ba553ceaa094f2a96b0e2c1c888e3296a237cb2094f52c714c1630e9304ac8b58049b9919aac8704348d556418f9a3a7c1cb839307220e541c5939f1e36235c46c963f91565532b1ec035017649cab1dc0352b8152d63638e3d11c60e441c586a7296a58e608b840b067d4dde3d19376ac6f450416a53bb8f0a13cc9dd511f89e618fa971c8dd05de4b8a79ad6132c3a513c79a920b2c42447a9d2d61f245a4e92b1ad613289e2cfc5a9920eac672354088918f1c0206b2954d2a91e2158c65ba8b3f242d58be417881c9ee73dcc7bd562991aa00f4b14562d8f96450ab15c5f90fb2561ab14c8d5021a589e1d89146a06338847028edc9b971994963c5dd258d36fe6df8dcb206158967c092ccac4723741d89194ac4330747818c1eac3f35844568d62ac3b3124b0e8c490e0e312ab0ec8e10516312a91ad613167248d2a3ecb6328f95146a2888deac373c7c8e0561991c61f2c8b656179e1e1394992901cac2b06f40dc8edcac272cb4597961191b617cc46c560f91c610d41439012abb7238caed91dc9edf0d1c4958342a437323490d53c3a89e4f0cb068a691edd583617795ecac1709648bf5473807609cca39560999224c4ab03d46d1a0d581636286cb1db551fe17a947eabf70bd4afd560383ea3bfa96cc14325b13dde7bb90e8abff07d4aff560188e2010446a55ff88120d1aafec1f522fd57ee01c8252abf307d419e55f7881606b2afac31d08164ceaaf9c2dd12920b6aaf8d29b0226461aaf7c2ff01620b62af6c2ff01620b72af5c74d13361d2aaeac4f32ba957a676d948723915436a8691acabcf0a5416a549f8e3e1c54381949f05b93bd677a88ecabcb513c4698a7d278a3d9aaf1cf6f289f294c7878a549d4f3a9c759944eabc34fe461555df8cd623ba989d50f26254cee1d3933aabbb0bac05882daabb7255c85055d98bca179c76d55d79f0206cc9de4f6f9ede3d949e28a7eabab192c78a55d38ff626443fe55d1828a051c7cf55cf828605047cf52ef91b219cc9774dbd9b8a373488c4dc39b8636f488c554185ca55028a4c8db0c924522ae6cc33215a30d2ab0cf7b16e62e1a7becc33237230d290dd4cd19e15716ae29168a7530c5c78e53358b0e20029a8c10d067d379e8e58de723454066918901926a24cd49d4921b1945) (ReplayFast.packedGroup 6 0x4a6c8f356f9ab72207ab7bc0ed11d95bd646a94e7027a235446e83b1064a539c9e8969f1b6a0adc8cd561fa99a587ab79d041242d5626331949d0bda17bc82390f8ab8f235c46c866311c6571cac4562dac5a238a8aac4c122a944de89b900ca417484c7be920aade3304c6134fe7987a596463153ada75a5962ae3c8d911c61f2c46b95c71d3e228c2c38fe721515bbe99694f69fcf3f9c72c9060addb59ec7779476add704447c05631969258c2b74d61111b25b9e46d96e58cc65272b71ceef21a95b4ea368d4f2da54d069a088d6ac632d4ca488b5d2c615b8663b94ceadbf21fc43a56dd970e3deab6dd04116922d72b6cc07d23395b5e46e803b04e64462b6aca6911a629f49e28f78ada7341c68c922727495b4607a88eca55b4ab446e54f391ba085ca794e9d8d5e3f428e4c1c72b593f6e9ac9658a55b45fc483917ca7ab20b49f7900b11321ff2b05c40b022e0ec4a73833ea9ef4d3ca7b4ea78fa21ef4b66c3b12c714c2692c946d26234c4498451f7a0c658e2a25c32529ce4f44b1d5273870e0e2476e4ffb91ae198c9b552bb8f8a4aeaad1d5a311ad53ee2c294faa51f012c057928ead67120478651ad8f7a46b2b58c1d51e6d3fe62b0857923055aee9348474acbf15fc40a87f69fbf130c7dc51ad90fe5112a16c40b28593c9e447888b11dd412676d928d89924a32872d0e51e6a482ca1ad12b180d3be617991c2a1831f2c4509446ad4b100c8ef5199a426482ab4bce57208d370e45588d729da553280fce451f32130c80f502191ba0bbc8cd54b58d2a1fbaa30d46111a5593683f964cad731a94b5c54cba40a5672b67d6cf11c6532c78794b511aa0e441c583950726236c27784eb20420a547c796472012237c6e183bf0696235c46c8f6f0b065a5c84b85672305370eb6788e307260e54a658f0f11b60e44810829520123e8cb2388df09de1c04275952b0d5a594c46c502187260e54a658f0f2d9e238c46d84f309ca234c27594b511aa13bc1cb902107220e2ca958dc311ae4dec1dc83c10786237c82386ad233224dc0cb819911b25a94455966d2ca64f242bf8f6f067e43043ff8f091dce3b7c08c819d070a3b6446e846f1df2012cb5491cd11da176ca1a5199a996236c27784eb07160e441ca83970726370c46b937b208e0f0c46f8f0f2d9e139446994b52a564664b5288d8a3330f0c46f838b07220e541cb839326f61ab41e088d511c64084a958f6f0816477c8ad833f1f460a4c1488119022a043c8608f3f0ffe3b6474583872332570482488191e4e3b7477591ad1dbd370ea5a88d52042370cb0894b111b1370e6e1841907260e54a658f0f2d9e236c27984e511a652d446a839720420e441c592f523be38dc7d18fdf077a0edcb2f88df2d864f7c46c931d2d763fe27efd6cf11c60e4c1ca94cb1e1e236c27984e50722370c20c91df1f46456c97a84eb296a23542779021071654ac8238fdf1e1e10648ef8fa311aa20bcb588889111a12dcb59968f1ff648148b54fdf867e043c7cf88dd1fbe234c1ca839707260bfc026927305b208fca258f3f0b0e2362a25d44b0b0e23627efc8df1e7e161c46c519991aa45dc8cc84712b8145ae335916a9b8752d446a90211b865844a5888d89b870e4cb6788db07220e2c97a8dc31fbe597a6e1c39307225b3ca6588db25ea0e5447184eb296a23542779021071654ac8238dc323ee532c1c98395296a2354810838b2d9947de20591df067e3e8c08c91f71f3240d475394671dbe4dcc775908a9fbf52d446a952b299613bc2759097105e209c1c9902127be5b0c1ca838b2d9a59fc1de85091fbd5b3627784eb208e2354787952b105e4aecb6685092c163f7e7ef88df0ace41fab66d3df2d01582e9b9960b2d1d3fee46a878b0a123feab67d4b511aa5b3c1df88d711b6192cb6688d89df3104c77c88dcad9f2364b6783c311be532c46d870309d652d446a864b09de1f2ca9585f127aa228ca2292ad0cba199c43c887d104e20ac98b86ad1fb643cc3c996c72392182c74e56cf91b652d446a864b11ae2364b66c8db0be252c2b65c8db0bd246fab64d00d1e9e44dab63c8a32ca54ab683f90a90b0a460c95688dcad8b043c8d553618d3e4d82aacc5f12ab1370e6e18f6f2d8723544179178a997532ca5a88d50c96236ab60d2050f36446ab5fcf3911ae3b7c23c90aead7b0b9ca1c56bba40a5a3ab32d4f52cca4bec46f56b990261fdab5bc6a30df646ba8fac6a52075452646d95d922914f263ae93c8ad6b17bc8ab565f91c6102cb2f91de9ff32354471882f22f24f7c7cc90751dfa12ec25b8edf11ba56c4aa392050f261e8420c8889111a477c8ad841b06ca0a447fc91ab2af25ad27fccff923e95ad68a0954105b15ac646a882f22f24f7c3de8edf0d4a5ac2931ceeb2581370e2be88152ba5466646e8e2b11ae23548bb8f252a0211c42e382e5056a44648cc8e1f04b6370c46f83cf219a0f549318280ad67235441793df2d6546b67378e6123595ac676f92c12a8e5ac43ff56b38f7a41d47cc88d5101215bcae98e871e495ac67d1841923bd5abeb0891beacdf59bca2556ad88ee3b7ab43c9812d0d5a2e581968b11ad5aae732851aad530bec17282d8ad4f12ec448900520e21a449fa5359983e237c46e8c0922564d62b52c7bd09de13ac455966d0d5a1614b29907f1f1e)))) (q (q (q (ReplayFast.packedGroup 6 0x20a484488ab0cca1334b4487e90fc24a7cae987ff2c0215fc2c286a50d56423c76d91e91cb2191429e90f30f2a4fbc77b86031e2158d653f87e12ba61ffc2bf86a521aa58d47bd93592cb231a4bc2924d1922543c783925924523fccb22900d2456489c68c8d072a5e53346468b532421512e192832322820b541498f9f027a512a908d21121d25ce4bc353d3a7a6208a6f1c6510c8a402aa69cb6916d643640da94f2af17236446a88df11ba085c46d974f121a5e2ca698de319d2307c8958c0915e24ff492b92352cae59547b8908d169a48e453495e3282e2d24a3e923d247e491c78784e511a60bfcb408c5920365e8453f8c99160a4d4c893952b2252599446f88dd042e3c3c27288d305fe5a04bd085dd1156139478784bb1046499474d8ea5237615fc7cc855324ce3cdab32ca9524122dcc5c695cb27f230ac620942118ce4934a6f88d519d231642728c992182353c25d9353224e2bc4690882324ca3a6c8dd875916fe5992933cf1f2939499646a88dd0762396c25d93f50daa161436b95d324ca499c7628835111e3d326f1c8dd11be085c78784e511a60bfcbd0968109762244838869127ea53ec46c54d391b2534c46d5705ae0a343aa69c6490bba46fab32ca7f115644a4752857f21aa48245b98b871ef64d64b2c8c6318fa3244a87946d1d9233c4a668c8d18de31da841c78d29dd5e2e46d86490efe1b4436995d9237d519608b90890b0a44b4a4994652ba54f4e36986d109e65ad4a6095212b1a16143ef95d2a27f5ad4b295655ae9e23749ed9654ad4f1b2440d5655aa56595440d4ff1aa9a4fd2b2ad65511be5a7446c53e3a7c6569ab22cd791efd5956b2a969d11b15956ba796552e9e52640b3817102d6237446d96451e1e13cc27288d305fe3fc4b4d8fd10d5e58fc46c5645ac8a2374ba7949902ce05c40b588db2a565a6cb5388d8ac8b2364b22913f2e9e236ca9585872ba6553433188ab11aa5264956825904ae59040b3816f02e205ac46e83b127a65ba4bc59089006a463c841810b1f023e7c775966505ba4b04b8e8f1527da396432291410b8a46d473583dd29a6378c8af84cd2d1214f43ca93d4acab235446e83b107760f2c0b5952b022e102cb919655067a53cc1c288d90b0e574a7f8cff105b15a9e331963f2d4e3a72b4dc23d2d355a9e90282ff26fd44fe36894dd11b145ae453916aac8b526446e88db2c8a236c46e88d52a561dfc3b9913f289a0b9c020978aac8b591478784e511a60bfcb4096a72f430bc47f8968eac8b54ac46d88dd0c925d3c46a83b127a659144168f150cd616c483795d2a683235c46c88ab0cc64cbc9f49340af3f198c2ee8f10ae9f236ca95974f2b8d5e765b98f72ad030a1cbaf574fae9e237281ac7eb0fd240d2732cc6f18ed44fea26913f1cca5a028e3cf992582471c76f579b9fde569ab40c8912d014fb64698e4927d95e661438f3caf2f1a3c8dd520fa41e3deaba7c8db11aa54ac75388d711b2198c99788ab2e9e4fa440d5795a5821ffabc9c8d90b0a177c8eb579188165e3ea73915aae033244b80578d8f2e4c32b26c8df0d5a5932bc5c8dd2a56206c1d8949923354dfe46984cd11564dfc8ac938b2582574c3ff857f2f131a94847578798ca31bc63b578598de31eabc1ce151fa14d3e9a78dc2a123130c8de567991a6423cb3c9090a84722ac9828f9928455e062048f832a115dfe74987f6a67f102c99f5311a4b24c42bbec6752d115deea739638aef31d748dd5777a082487ab0fcc771922587a80fce4b203d5dd6a73970eaee7481487e5771850e54fabb7c47f20c159de3c284e72ced553645586ab0f9a55328e3c6a50d2a471abb6d1851202461abb5cf712119557eaaf908caed3459c4bc91beaecf30fcb2c562989ca199481f4df19e1e4b9c8a78df12c515d9678f9166aec7198ca4e57618a025482bafc2e705b95d7653f8f64aeb74f449b850b7a11e42dc28e5759952a03c45495757868e249c1a051c3875e101417981cf23855d4e2ee9752aeab19249fa91beaea755aca9a5751830a462ab68c0f32da15d3e46c88d70cc6161c9a0574d9db6395c83052c5a58a4b8476f574ba2522d52865cd0f1a2240941c483872195439686a90e4ae9329a457888d511a629f49e29612ae8f095c9565745806a44629f5ce4f1c9239349f557438d925c52b14d5292c5144563329114ae8354bc683573fa336580428b4f49a2123d22a7dc5df29f55cf61a1895706795ceea7390c4ae73302446e88df183e44ac8cc565b986630d4ad7965aa29b11ec8a656abad56145ab9bc21711bd5cd640a943aae67235c58293532419505e57888d511ae2c149a997089e0759647819416ae63309cb86572fae2a207c8319710ae5b5cb405894baae5b3c3c788572b9e1e3c42b13c8d5007a589ab94c0fb292d5c9e0dc9192ae4b2e2cae5503f8bba19248e05381a702423c81f5723885a0bb48e45721a9821994a4e571f862e41e47aa55f7822e57dab8ec66329825272b8dc6d10efe5372b8cd09710455c5e590908cae175c2c8cd5715903e268440d571384da503ab88c3172c7144868908b18ae1f0ec47aa570d987a5962b85c25523295c269119040ae0f065c0cc8ed8ae0b49cc68857038be25272b0fd50f191a587a928d2511922537cb80d50f26115bfe0d4892503555bf68208b48adf7) (ReplayFast.packedGroup 6 0x447aba5cf9120454ba635792e8af635b3cbd84f739ee65d2c90757d7890a39d2bead7cb29814fb672393ecad67394cb5957d3991a3d4286bd0d721a95f4605894e0aedf235c334976eaf9f54b461557cd991e3d42be3d7c711ad5f2e46b866308fe3c5abe4d14129c15de625b9778af5f21fcbd757b991ae161c99691cf2f723b7a82dca9520b62a4abe3cedb0906198c78b57c5a31a3b72be1c5030a02518c96497c18d2250da971c8dd04424b8a9f5c5dd260a18027b1c5871d59593e450964e9eeb3dd47b157ad8b0e5eb2b43d68727d55efe2be87f6af7b236c2ee8663229d5eee01a9076a9235244b6e57b98ba2174c47751bd897213148de5003a5ea256480157b792b2456abdac21729c14a263e39288af673d9491150359882595ab48cc6f24e956c60cc92a10332065c9e88ed91f3e56c2b8cc28727030b9ca7a5003850e400a7b4c8dd042e5dc41738f68a4cb235c83f86e524c956c68da836320115cbeb868f7721cd5a9620d96a4af635ec43e288db10fe516446c57b191aa236cbd8952b227e5cbc89f83c911ae5ba446e8f4d11a95cbe46f88d911a61e8c27296b52e5e199426695b120fe4e0474ec7c90bda158c2bb91829fd3234c24286731fd15ec646c88d52f4a44fc46d97b111be4eec46e952b2d6a3a74b9788d729321b3483f963b2e325a44772882d105252747cf865d0cce53d487982e720695ec689f88d50792235c46e96e91e995e961c997a4af5f1efca2257ad91561ab4ad557ab808e462abd4cc7d19215e9e59f8b5327f554662ee96e4a5bf22a496f569f8d5a56dab87ce592981599620d840323c95e9646d97a52cca192478791bf0bba2362b32c8d912a254ac46a913f2e5e526446e926711b65e9478796b52cca1b34363907f2d22425cb9097191dca5caca5288d3105a20a4333914121e60cb48da86af20661e4c9f7888911361d34305860723061f7c77b566591aa5e9478790892a5644fcb97949911be0f2446b96e92cc9575eaeb81b12779559608b833ea29313cc36986d122915e96bd288d8a8cf392c7229466af4b236c4a888dd2a5644fc46a92672f4a3a7446b972f29321b34363956511aa0c5c1d8970f022e3d341a6969f0332065ca8c57a591aa44fc46d88dd11be0f2446b86632dd252742f88f4caf47181430056b589d65ad2ab2c87f114a559274ec6632e5e52743669690a7ab237410b825905664ab27a6c3172e1e102c1a591e4accb23741d896d72cc9499e18b96cca243448458b52658b024182b32c1170816524cb8f52499f3e43f27b4c25925594dd614893749be358446f8569f91aa04f4b4f54e589de38e4a7257a18f0a5e82954cf0f2c224aa28aad15511a5556632595589ff31f3c2f28ff8a47b48f47b455c9ab923da291fd23d247d3db6ae4923e9fe73fcc7b64f759fe63dd2a10d42124915e1ea108c68acaf50846334f139e26595a92bd2572cad572e5c695caa11b2c8c8464e699cd223829c3c975270d4e069c088d2aea75d4c46d571dae3a236a908d72111b5591e7879646a72754849c95081aa52420281fd03f11b5445688a88daa45740fc46d51578e0a455a806c5e911b55a0e3e09682a5131c049445473a8e62372b0bc4f32c2d58aeb1588e2a8ff51fc46e5377a6ee237aaadd55b11a5537636894dcaa0b3684a8255279c82549ab22c315027e0e9c9bd5659a9321b529acd52903a1420e32b9082ac5358a446d51c3885a470aa7dc7c329f55c8e1da9722ac373c3cb0d4ef38f163bcaac5d0632b1556a6ad488da9ef717b43e18585205958d688488d1091940c66f69030ac1331ecb0451ad87020e0c7c84e2b91ae120c33193149c5338a4715973ca7a70a1caee56b191a65034b5888eca46b23642f784cb0cc63faaadac8d70cbe56d27b8c58528a54d3e455934ea16f0a1c1759302a97702c4a5d91c0acc35984688545391b21334a2954d58af2574c74791829c0f102c8ad4e0daa52524a89fc8d511ba44fc3e58ea711c55d3ea9491bea27f44fc46d93cd11b158ee111963aa27f54ac40d913f11b613acba7907f11b25bd62c2966ca8975c1468c54658cca4e2abc5c8d502764a4a97fc4cb25fd4d7e01d935ea27f44fca95881aae1702e4b6cc0932db144fe46d974f0d5a54ac36686c7227e2362a5cc78d297144fe455913ea1d304f409d8ed8a7f74fec874574f91aa2374ba7803d11be0bbc1d8970aac1b085c177960d12a257baba7d52b2e9e206ab1dc13d2c755d3e46e88df042e5d3c46d88d52a565e2ca328f0f09e6139446982ff2896236446d94652a5659543f08822a8975b3446c83b1022e102ca2583e72caa5b5c19e89512dea0e1c1c490a71db9595645595d30ffe161435593f4a8cb237cbc5974f07760f2ca9594652caa2362a32d46511b138c610b82ff2895519646a88dd0762102c08b833d2e46085cb6b88ab21124a7cb0080352c160664a32912d2bee524c0d38e311dba3e0477e8dd11ba653cc7778387255a383470395d30ffe0bc4a6a857f0d5642dab2ad52b11b65d3cb2a8b0511be0f2c1dd8a692bc6505cbc58f71211a2d2459f963111ba44ac60f8c0915e24ff492b9657169a51f45c695cb27f230ac6209421246a48e491e923f248e49249e98c99235a353c455906b11aa4d4c67e91271a420ec4411972329a658d4a9588db2e9e2374b5a8823105a)) (q (ReplayFast.packedGroup 6 0x381ac0ac8ab2791604e35786ad2ad147d67cc91f51dbd604646c94c128a54116822920505bd603e0ff8edc9e9b238c2f488831e9947be42191eeb01b2284854580b8c96601ac04d3f528a9546e47185f12a35601e9fa91beb00b063476e51a185f24682c01c049208560068a082dcaa3b238c2f4951cafff5d948ae57fd8c9613948f15489a40a0bfca4457fb9056209abfccedd1f02012413554e38a02538abfbc5cf02fd41267c79048a787051c9e157f59bf2380ca1957f3a30640b408c8344afe316148c15359837606dc76e5579aaf24d640d35785832e4b4a869cf2121be5c5ab0ec65d22cd39ae23791e91cd64f8296bd2d720de12dca625749a3a6475c4c388d8a3ff06648ff530f845a4c3a718d5210f01453eb08914ea5974b2c76f4f698d9253428a9d10900a6454abf7c1c3019156ee35786ad1eb556c6323973fabb246fa706c1151db9505e1d58f1a9e434884b8b8f2121193c663328f18a4bf04548328e0506894f56791958ca9a715e4998563785fe58da9e1c1451db138d63e29458acf3062c0c78edcae1f17a43238f7e9e9b458c4d391609eff46fc4bc9166ab5f1924bf3c4f3237d5e96bd297e70e06238a921cc1d11be491c9218c33186a56bc61586fb27f251dc9c4cb732b955f9e46e952b11b25f9c21a93891efe3d341e497a52e1e307c3818d4f224e31bc67e83bb1a422dfc21682950ef6326457893fd24ae48ccb3c8b3f169648e45a98b61293238d446a9353278644ac75383b127b6488441194d32dae5c5c60493d516ee2d1c7b6972516ba491c9fc8b7318565b746208c1128425cc4925978718f63244a878f0724be41ac3f092592ba648a42c38ff3282e4d2490b92271eee3464b9c8d0718ca5b84a97525f822e102c21a8d21193233a4b66946d07ce341c764925f19e248a4a668ff3191a4d2463b922718c6346462c97051c1a5cfabefc5852b1a1f7c4004f4d91aa4e2446f88dd1efe236436697a51d4654ac90888d32c760a54a4c83b10e065c3c7c78f4d062e3b940cc8f552fbe3b62b3cc8d911aa3dfcbf3967911ba56c41e493d5121a5e949c4952b11b61774a4c8ea307625b5c32496292eaa52748df87cf29f63c7c787958d28360464b9e92732ca95e8e448856b2f4656eaad8d67911b2235446f952b11b65e949c485dd11ba3a8cbaa83b10f9e53ecac681192e7a0d44b875679af4a1c0c4714e29a38217f4961573f91ba5cfc7879680a71354acbf383932712418c40f5389afce0e4c9c4952b11aa5c54b1c97118fa2206a930c7ff13021fea9c4d7a50e06238abd2d7e72f4a4e22bf3d7e724c13dc646c88ab1ee15f9e46a83b111b95aeeb5d8f489c6f06c48c95261a4c254ac46d88d51efe236471b82952fce1c0c37f87010e0a5c441e487bd115638a4a4c964711ba59e417f963b21fa02e4bc894e7032e3d54ad891409c535f9cb67952b2e2956c640593210ffd59e645587bd11a619949bf87432ca61fd43ff8e592cf15c3e366970eae2338dc38188d51efe2364930952b11be5c4436688dd2e1e3d34ad8963b29b2234ab88d52b2d9e5c54bf3573f91ba1c9c39282e72e7d5fb6723857127d55f9e46a8f7f26a62bc4bf38a692bc64884b8b88d916a64ff492b8b4d16c24d1c919923924c238dc14a96cf1a4254ac46d8ce92fda52643bd8c992e2258e408b8e2916fe5c9491e97ef0796591c89388dd18123da489597231c624fe462c924529a6234cba4901b0cca58c45a48c6f29b2492c91596dd183e537c59f8c112c3a434ca8796572f0a3242bf7c8df0d9a5c3abf6c8d52d9e4984a9596390fa2206abb9d1410c165dcabf5d2052ac55dcebb99562afd3524c76e575789ca48aabf3c8dd27b63dfa961d2c311b138de93088d51c6e5ec4b88526191c61c0c9c4c8db11c623642f888d527124f343e89667076223729a0c1611e6d47de47185f111465862b87c7010e0a22ac35696529e2f3104a1056798afe201cb3c56d594d2234c53e96d5278a571e7bb91292f4d38deb67913eab735e9c7bc91291eed5f7e1a691f29eff236446a88d71efe5f7c42a95b91c6e0e4c46d86632b8e3c5cb8797151036207c3e891f6ae1f3a8cb8756f9adf2206a71bcf7f2b72584446b97df10aa23642c388d52d9e236c2f895c7052a38dc46b97df10aa2364b6788db0b0e1ef49a097149c6f576c08b840b115e38dc714950927d21ff41e8882107a6418c930973d070a107aa9ed53d11ad56e6bef88d710aa236446d86632b72238c2c3932f11aa5f9c45593451fd613147568edf0fa25ae42059756afcf3dfcbef88db11ae215446c86632fcd56e63e58fecafcf23642c388ab1fd61d14ad553c78efa3c42756c8d711b2161c996911d1d5a47627f6c8d91146235c2c38fed278e4cb4756ce771d595f7e46c88d511b65f7cbf396110be23d3446e4def9bde56e2bf3c8d711b25b9446d57e5a67a5f8e9eb9120afc30bbca7a57df9efe1c0c4714e959c8a41a2ba2c8dd04365d127bfcf7f11aa3a541d888dc9eff5b3c89f4e9591b23a543e88317279a236a74ac8d51d2a238cbd896389d2b235474a97b12c713a5646a966711b24e242f888daae63237c60f912b2e614e067c39380afb3198cbec537584524dd29ccc1c527313ab63fe8ead1d2a3b7a77cc4131df13fce7f98f7eafbb1604a3157db8e9e26343a657d98c92) (ReplayFast.packedGroup 6 0x1dec787953520a60ae48a081e931ae3f62829c8db11a6414c9d084c70cca401aa9acf0f0da2236c36994c1294a1b2446f88dd11c21ddc167877b05725264a9094af2a6a3b94788865111a6199c8a0948103d24c848cf96c7318a631e41c90d6ae8f07a4ba392b2b0f761ec46c88db318e23541638f0f0d921b4c368972129ba237446f88d311ae02ecc39820122825c1c969587b91b63c3cc3d86d30da22364b9094c111a6450477291572a41383e1d890f4b0f72374c638f0f058e0b3c46c86c911be2354a6e88d71dce236c36994c10d921ddc3bd949930f612cca42587ba95e411ca9095291e2256342c28667023261ec70783b1253961ee6d08da52642582c8198757115661ea707ce0f047645ca94ed29d11a9635e77e84b331456356b08841910ca456a7a8cf51191a323c8938c5b24e93ed67da88e0b1a758447d1886723b96146c2888e2b18f3c3cc6388d8ab6356c446d58d1ab62236a9b3c8ab26cd633e13992ccb19b3bb48a558cb911222344775709aa56208ab45d68b2e11623eb83988eb1934e2c76f58c791b6192ca5b517391be3f444869172b18b22843a958c391c207d482558c1b1825264a0b88dcb1831b2446f58bf91c65c1c97a507b882a07b483d586385fe618aabfd28b2afd62f611695ecb17710d4c5cc31d25e542562ed9094b16f0ba41719566b16b48143d1907d2be54c2e64294bf261556667268e49108a566284ec8d308fe13ec84e58b3827e2352a15c64b2c6650aac58c5e9110245b29b6cdc726d962beb00917ab15b4ef4821540f91c207bca078e1d9c3a467ac55c8e103ea4a62b94c0d101913ed60f491caaa6b236c2f88f0f2a6962a646f822d31515b9646d96e5293a3c7c3328fb4a92f525cb9480f720f1502646a865328115c0eb8188dab1530f0cab458a791a60bfc029941ab14b23841758083239550764708411055e5072b26c8df10865932c51c8e1081e0a1c8e558a1a2825b62babd75711b5600617f9800b13f1f2c811589d9086529cb53589b9e2a260c7885871b0e2207ac4cc92f2321625e45584c52ac5625678784f305b957b617595ecb12720bc46a803d11b961ce46f83c900a661ccac950d3a1a6557a9efc8d50c964f7ac48c8e30e2a546c4d193cca2df17a4440916eb11f504c46c588d8f2e228435687152665622e35786df22e157f646e83a52bf947ce10091f2b1133e049ac80892dfd408e42186c910354f7620c840f22d94f2e78f88db27965272b84cb0311ae2354577913d2e11416682c81a51c0237dc9ee56159d263a3c792502b8f9e211481550d78ec21da4477586d8f7a61b2adcd5b921ae3dda7cac5f91f29620e76e81f11f893d3e93e8f4e9e4707ac77f4f599eb23c8c74698832c29517ea2f9022b10f323ca6658858d5a237ac41cee9209d41666f98dfb27b939fe3cd8fbaad575aac73f4dcf9b9e41629dbc785276d37b60448ded2dfd50ce46b929b1dba0474a1952038a0614047d68edb1faa480aa15d2bd1db937966f28deca28b4514a1552af827e4abac40c3a726a1422e6f3908a9f67199c7d9587f8cbe19ac879587d838206b2c3dcde30ff161e62c1932aa0f7045c83d587782ce05948b8587591be54ac797917130e7250c8c05871934a2072c36c845104551a64709469234d37b64708ded28d261b2869d22f11ae2c1458690d2a68f2d1c46c8b63268d5eb642897acb0df237c3cb86c90d5a4712c36cded1bca469ac35d5292c2246fac34cf0f05a94abe1d392aeb0cf48143cd82dab0cb07d4152586391a63b648a0804d2835618610b88dcac63578c9178b0d2e2e58c29d2d2272749617e17597d0b0bb238c205831722b548069008edeb0b73b949fa4f73a41a3dca9fdcb5527f55986b308d0eaedb5db446a534182c64d02c2cc081285d615e18182fb2acd601676c928b2b814d6e6ce8f83010a4672a08cb171632504446a913d11ae4d6cc0258559f9a14a48ae5513aa52192ca89541391c617c4a0958539be637eca19514791aa54a408b9146b0a317c48b4584fac2217a4b7f584d91c61c5484c584ba7965d92c24c8e3114256f29ccd39911a94e6e46a81c5273559263569648b08f237c35687a3238961161439586a05f2184431902eb087234c83c9307008a07540768f36b08308b4b0b520f8d8a518a820d5e3245e2c34b8b9223208258c459f8b53241d60fe6d48dab1b5a43ea97bd20505fe4bdac1ed2d907560e82c1bc22d306d60ee08a8379068160dec1b88d911c61c0c2f890989df30e8c21781cb1df160d608a9835067950be08b942eb01b238c7d6980cb0734dcca7a5837863a0f0c21a9837086a192cae89647296e2362c1bc3a1074a2372987c435261d59d637f96749f373e6c19f5471a8e23b62c1ace031bf205fac19cfad2b1951c6b8394712db15d9646980532eca3cdac18d0431c2645c2bf3c64b2fcd60be27992beb05b1abc3739170b0573e7cb1b4dcb89fe372a755c79b1d555ebe38597aeb053406c92555a78be2569ac13c8332971531625994c4b04b0dac67e5823ac2246fac10c83f2b49607e1778f9f2fa14d66136827326b143be0eb90eeb0371994c0d581d83fe09b41354eaba7163aaaa15d3911db143665b48b6b21b259ec0da82772855606e2f78f10abaf4b9c16b5359a6b2575a9f5c4b927d5606632e90f2af831f04be05817ae0e))) (q (q (ReplayFast.packedGroup 6 0x6326c81879b1cfa6322ca2c50f0a1641d2744c8d90cca133474459438afe20243de87f8b283235c08f83c91e61600e46f8f810792600c9dc4f5b9f0207fc7ad593fad6a594a848c4b7212164f6821952b0ffd56eea9595baa2fb09b48be593ba7de44cac9cc8e10116103c7da52cf8d924b3ac9bc8e30bf261228acc8d30a8a1e548ac5935a21254ac2dc8f30a5f34be4469593383de4ab2b44c8a70cde2104b4458efb1de238aaa4d52b2a91435e86b8c84b2634d4c8205641908a5902c97c323213164b683f8ed0b257210cb534dbb9bea0572708ce111b763b62c94c8451035542ea8588d6b24f52f4a9ad3552dc650429bdc3a526f545fe46e81f522fe57f4a9a5925883210248b0529791ba0bd401e9296a20b0e941e183a09c07380c6fc9104b2473eb4b635921874a5b3c1d050918a7e1d74848591f9c9a392472788ab23e9647638187071c0d646ea49936cb233234c90284cd2ab5645e2048f1d03ea202c1a458f1864e63c2c17d82f11b5645646e83ab043251cac89c8d3045a10d438f94f50e06238417388dca0a3414446d591191aa0eac0c091e6a2fb07bc8be590f821e369cb83840b2925634e46987a31e31531e33194c6a0a7414c46a55959b6236cc46f82191f0207fc1de9594a6e3050c11393709cef476473b911ca02b4054c6991d2b21b0c5c9838344b2174a149714f9391ae11e42e58f92a82b1c0ca0a88e0af7f2054bdf51bda60a3e648de8edeb21313143ae8754b203237c46b81d73201441646b9105121a3f82c83c6d10da6634273fc4cd115639fac82d9050da661c2c82d0471045640e46984cd0f36199427f9158acd34d54b349410b203235c1e58053060e410c7c08e031bf24642c7fc7cb108a208ac7ec2d931f74814a27540d908641fc41051ada35a5032c7ccedb0d4e57a2c77c7c531dd63de46b884b2b4563d68a58ee92615601ec0388dab1e30eacc785017915a229480b58f391b2235c7f584c51156161c9a2932d1dbe4b043528800b1e308649cf58ef910245828cec07f01264672c76c2213079536e11a94dab1d70bec17195f2b1d354ac3fa58e786663e7ac72c18102260572c71ce1b2675638620c83df22d9637e14388e0a7734ee476e4ecb91ae211479c58d9a0c60e94c384ec788d611dc7864ebd9086593a943d837282e2352850c7150f2e1b2c85092870f013b463e598dd9086206ac57c2171f554a1e85088dd0d96236cc6d8221250e1ab43cb87cb1086209c83198af2212120c46b98dd10861f2c4138ed120c6237411087970e2a04fc75e822111b62364c5d93cc9d7b4c3475e8ec711b2236c38a93cd0be23ecca2284351e223c7c32e98d911de3b2cb2758dd91aa236432594b6b15f23748e286f71e1a09d4c5758db8f96210c40d58d991ae0efc9bd915786c23cc2b63c8a12a3e26148b450a18a06236ab48d4cd2d22323a729c4cd1ca549b621a822d30bd548e78f90069e973d2ca91926d11295b7e45296dea5131b1c94457b791c65edc85056df8e061f14b6f4fd99086237ac63c663206d55ee8f48e7b2af53886c1b88d4b0bf0a1cc2f4e199c32388419e519f91ba08846e451ddac0223729aec1c526b9577e46a811303025db2b09c13f26f55a2eaf1968aa77f4efcb0988d4b07738b449e983a9c0f381c47155b59e7256d4aef5631a67a23627aec40b1eba238abfad7f530a60cf2789cf13162e495c9fe8af115de24cc58c4f4791ba58047a3542b8c9250aaba3c2152e8d5f7e3e197deaf47177cbd14f739ee64102c3cce3b30f1607e10b981e9cd739ac46a57c38dfe5f0ab3bc6ff2ced5626ac488daaaaf17c4aab5863b0c6234aa07d40f11b962866d298a09ebf3d7cb1858339c7660cac02d3c3300958ce3249632aec75d8c46d51ef8f9647bac0bd81711c5602ec0588daaf235e4447157ed9c9e5fb2932c6e324c952ee78794baa9cb38f4a7258b58f2e62d2b26ce392c994d6e0cc935aaa271924a8951478c96451ac3ac84330e95c3eb8788dab037606c46d57e7afce236a78ccf1911a55ff6bfe88daab5f56bc46d54178432505a97fc70525fd400e80188e2ad4b5a944715779aef22382becc5dd2fb15adeb5b88dea2d7213c8b5579faf3e236aa8cd51911b55996b3288e2a8cf3934a3350c18e06430280bc8e3202e47728b0c8e322da26748b05007b136236ac6bc87311c5622ea4c988aa3e708548f952afa55e2352c2acf1f30a960b6902982ca96f52dc46d5323845e4c8ac13c659304d4e461189390a6eb0cb49ba56b58e0a5ad2946c70525194c2e9858c829e433c84aaf53a191ba0b9c9524de99bd20224a34551faa3e238aa57c43504425c626d6cdad1b5250427d1cdb31b5e50427bfc8db0bd219247bf5053807a4a4aa52c03d253957e620c888321fe23844aa95f8aa6b418cc38536d868a4db48c24dd59ba63754b7f4e0f822e383ac3dc6d10da661ec47195351fde236aa9ac77b2131633e46e803b319d61ee46c987b2a6a3c3c36888db0da65304a5286c911be23744708777059e1dec16982b92932065c82990091f4652bc46d82b91e1e4e840f498d729094e868a088d32742131c3329007238152bea578f112422194433388d3228252040f49321233e1d4cc639652aa6b236446e987b11c20b3c16982b925ea54d47ec8efd3185414e36888db0da6530446e88e10eee) (ReplayFast.packedGroup 6 0x441c40d882311ba526472d86c72126418c20595551fde674c902910b10ea1d24738992d1dca3d6486090bb1dca237446983ed24be385c0f581f11db23e4402598a89c2f459446c8119306542ee85d8fa107e6012c019925f1c2e3e44c54510da7b62372c54d3cb28bd3d6646e88e103ea0a1c845510b91ba1c7c381910b2115517e79b920528bd50c60cb94309f13139446984f32c1a23727e5c3252859670620c958532d223829fdc1192b1a2362ae3d5c727f551fe46e81f528fd40ae2c188452056200418b99c0aaab0b741f582d8b3a70fa41f782d69e5b08847d04fc19f820a4c79688e133a63c3c8ff8fcd2aaa3edc46f930305de2372aaacf0f240a43f446e4fc18ef23cb4470870311423c3c7e088df2aaa3f3414991fe9f83516c7e6829323fd555677185031f5a3cb4470870311b2511420c88a1288e616446a887d0be236946ce97072aaa3f5c7dc946311ae16147e098371f96475c312913331b7199c8794f2d9b3a368cce98f0f1e5a636c7c499d31eb2481427993d29f13234c27f8f8911b93d666ce8da31f063c3c7ac8fcd23fd3d6679698db33a6368c6ce8f0f1eb23f5c46b88a11e5a636c38a874928b61abcc544f599f122372796c7cb010636746d18f8333a63b8c4508f0f293242ecabe88df0e2a1dd4a9099af11ba17e479682f5081221d47e688d922a23ee42c298330e62475c7ac9468b1b7674c78798db0f9636746d18f8311423c3c46c85f1221a1c0ccb4873123fe3f347d3874d240a206c357987511b944360418d9d1b463e0c204910cb1b7234c27f90b731b6237ac2ccda51b3a5c1cc2c59d387da0fac1ef99d307d6139446984f3086a1f2c1ef88a11e1e44ccc52870323fe3f3446c85f12e065114ce8866710fa43ccbed9136b14b2384041910cb3a72354ce988e1314a07d446e59d3a1826162886c8e111ba0bd48865133905644cace8c8d90cba190c8b359cf8a4e14948e259cd8f9617c420c9585288a1c3c47059cb821a5db2ce4ce0520c9671ea5590a52271671642188010fea0dec1a359c3aa564982ce0c37b068966fea3192031dce4a14a168ed8a26f2374b0688de9e9f3d3c89b59bd9c360cfaa52d5290232167ca5259bbb06e2382aaed55d11ad5196469956b28c940f6380903cb373042408d833323555f1646a81ef07565f12cdbc8d308fe19a497c595b8bba1904cad5949b2924712cdac8db09ca4f02cd9d35311ad3c0eb988f032e1966c6784811f2cda2362909c71f11c5535e3648719050e535c3c04f3d9b4636747c38f3caecf5c34bb3962124255f4617797d0a55336b4ad996ecb157238417a98aab2732384c9c9706b0f73f4c1bc8f80adbf40a47ba59afb35e5264b6f83ed07e661ec0cb9636b0f761ec46956dfa9325b7ccd788db07da2374bcc97192552234ab6fc8e111b636841f683f32c225264b23945511aa2364b6f99ab11b94df61208243253961ee46d9611293a199446c59af91ba1b44369877f07da0fcc1f883e511b666bc0cb819911b261ecb8d88d730d6669c9be88d32f6a0b9cbd788e0b35f1dfcb089050b35b390471c8e3f11b6518ca634f219b4a3c82cd5c1992e0e3c860f5960aaebb5d74790516f914245ba825c8e1010a412acd4c2ab054e559acd3c8db29824452cd2c221086a0e82ca6d52b07866532cd1c3332ce1532646d84f329916686279944ca94b529446a54f1ab4625f4a78599f952a2a4ca5e854d1ef964ee322993b33016676a4c877b05b9666e31488d8aa3b238c381951cb3330a54381915ab1336264798599586ba6652a1acc1f11be4904923943527f1665e0f88edcb32b0d7c8b859938a5a14bc8305073a0e64622c9cc2f53271664607180370191642e470887f3215663e17782172bdd40463e290c2b297237c17f994aab3f0384acf590bb21641c2709c8df315208b417f80531c264042cc6c8dd007a0eac17782211c2d662e46b8b03227a65c2cc4d3472e495a8627996a0a3a33a4c74591d0b30f17b48c159858832103c8fb568bad16485acc1c7852af56606322865111dd65fe4228826b2fb1b8476855e98d5657a2c66d8cd26154f8646a846d27c1435e86b8c82a8b71ab4a2d52ab91c20a3c9555785865e5e12b93c18102225c9aaebc2eb2bad6376471915b0fa20c74c6e524588160c5c8ef5241a4824914b108c2ab2f74ce4c2f59798b026042aaec8512ab9488eaf19222b2ef573c9875975899a1e8c29e57ed8c9212ec44897eca49358ec924546180a60bfca30503f89e640facb9d28b2235528637f94a0b2e32c34b8b596f85fe5eb446f596da7a20bbcaeb4ebb866e343aa62c78509da5312767cecf1d763b34477596baa42411cc9453d5843e46d2c24c7bf30913f067e093d4b2d322843818874b2cf1fe44d287f6b2cb236c33291c09ca738f4469867327261e6c72950158ce6133480a596396c22ddacb0d7592dd94c763cb931cb2bf1ef442287fcb2bb15f441f85d30b89656e32e863eacd356ccb34595982363f82cabc78532ab12ec2905931960a235c46a8af13261654e2f8916ca2af0d748ab5335908a4cd2ca8d2c124c1653e4178822b29b20bc41157df91465f7a7efcf991fbe3b7ab63d6c711c5652e46f82012b2552e632894b8a23f192c88f58c991a6133433298c8b293398c8d84eab91a619942668eaab28f3b7c98284c50c31)) (q (ReplayFast.packedGroup 6 0x25dc27795651fde459c78f8f0f114213ac1f483df2b4e235cc5388d305fe014cbff842d08623eb410b83b12d025554a4f88e126e60b9443a979b2cce0d149428237308663fcbbc943b1d7a2364821952b2ca961ee46e82172d025554c3d805311ae618446c587bb0f63eb446e821711a60bfca4f88e126e62354c2593cb314e45747e68f45046e5e0ca7b4f459e8a54acca6958b07923894c8981f11d1e65f47db4e8fa2e61abc3a687ff1d1e5cd47cc83451dd238327a2c2ff3026410ccbe8748b0f7235cc3088d89e5f3cbca9588d7232224bcaa455a7b0c22362ab2c4f31f2a3c3c45084e509d625dc2778fad07d20f7cab288d711b261863319702aacb234c17f984b2aca234c17f98612aaa237417388e12b4e2362ab2c8d300a60bfc9e5941b2aca1c6c94294372932555446e937312760ec4bbc811730f5559646e83b12ac964f610b96809f2b13944698f952212014c46b993d0cc62362c9ed31511b161ee46e86ab32260d1411b952730f65cd4c9e578391c2569c46c4dbd9f321cbc2a9846f0a29644e46e94f732260d1c6de8f9b20f25cd476e8ebd2f0538964708eeb28ce5de425b854d10fe4a1428a88dd2c0253dc88c9913ab16549482154f79f0208f47cd4fbf91ae3efc2c191cf1cc253da7cacf951e3e23642f8949c9f2b23642f88f8909e63e54b23829307e60f8c78784e511a60bfcaaa93732c2e2384807991312ee13bc27588a11e6e4574a0d8e251f9a3d147eb809711ae3d5c8708f531e8643049ca88dd05da382c7eb88d711b217c47c484e511a613ac2798f0f1dca60cc92481192af1382e76d86ab0e9a3e643978ee90aa6145407f846f2c02382c94f4f95842e23728d3c1f31c32469ac89d913042e2372c89c8a13226102c27984e511a60bfc27584ef1f5a3c3caaa964707de3a3c7ca8eed11a60bfc7d680532796506c7468e430d5664b446e8f81300664f2746cfad1db63fbc77294d31f3e2354b1d88dc9f2b235c2be884510021aac76d8fef1f2a3a3486e58ff9f9a3eb476d8fef0af2460c74691d69d1f3bb47d688d31d1e3a2cc7f80532796506c8e88e430d5664b446e8f81300663a28e8cedb1fde460ac7fce8b1d1e20544048fad11ae64a4c7f88451f2a41fc46e906323a23b6c1a391092b2e3a92c74d8e92085565e11b8fd2b22713cc27288d305fe13ac2778fad12ee22847879913308208b418e88e12aaa591c97983e32b2e0a4c46b8f250afa2024888920f11aa20bc8bc4f259e4a20547478f951db658541d3811706895856355881511ae15f446a961520c6205c1a390c70fea2374942823722120ef4a1b86c720853c9618e822d25e6235c2be8e4f1c963eb4888920f11aa39e479288d7102e3ce433188d89e4b3c942af8edb0d5621144004f899f1217c446c4f899f1225e4a4e520f874e4b641d04f8989e63e2446f88d32c1a23727c4c8431f12483c1d288dca41f237490799c11e1e3e2421a86ad2516505485b831d1f822284177822129a263143a493331ce21f2c205882710623d64415987f250e673c8e288d31cae4a3c76d99bf1f42549ca16587f8eb2235cc3f95a2a9a348143bc9202a41f3c3c7c484350d5a4a2ca0a88a1241e237490192050e9239c483f59c19f1210d472d92bb216d505638f8715282a1c0c7398fe311c2395c17598b52389480e177822105b142de9458f89216e3e2446a83a7063a10d47e09203338248143d188d327a62384cb994d1081643049b698e32c7142de38a871b0e0655ac47088d3295e2372ce0d28b0d5a22843a48e7120fe1ab445087491ce23e2446a920310864a2c7e087cb29a2102cce088d5074e0c7421a8f0f216e2384a2396392676549c70d956b11a60bfccbb936cb383471472b8edb2a4e4b8acb9c1412b9e65ca9b6c8d5038a045c1d3831d27364db4c878f9f32e5480e7c4928b063a3f0445084ff0a02140c3cb9463241e480c4698fad1dce4a14ce096110bd24d74205811728822382ce0d9c1283e1fb4c4083a710864a1435684190fda4d44ce2914524bd6206c4088d729b63b6292fc57d263d4a2e7c484351dca3f04945925f1e1e40bc46e8fa1251e139446952f3a5e63882817d25f1dca3e247e0928b0bf238fc71d86ad086a228427f87150f2e1dfc469941f205e65ec421931fb2924c7acbdd28b063a65ec9798e2111c140be2fc85790faa0c7421a94d32306235474783a72c2640ba92fc8a10faa17e4ce08f891c8638fc18e88d710a261e42c181191e824de41bd87e5068a0e9446e55a391ae2144ad18f391dbd50c6045840f286153463df8f89086a210c72d882729a23e2421a8e5b10861efc450882724be23743568f89086a3c3c40c97c311c2443446984ff216e4ddaa68c8d71f1210d472d94d120c6624c46e978b11c24f8c71d97c2af173e247e08f0f09e65e2cabf4e5b9e1e396c85a93e311c15f0e41788d531263e2440c9063086a3c3c9f197c31dc23cb40a09292a21b13cca574f899e1e1f2c7c488df221a235c967992921265264aaa920533a6396c3638fef31fe418c35688a10816385c3e588d731fe418cc94949910861ab489991071062442c7ac8875318a4ccc43c875730fe56d4c7b92fc9c2f235494b88e12f36558c7388117205664b292fc5831f2a42ee3ef9378a21b3e2446f88430d5a139446987cb1f822284787910d313e) (q (ReplayFast.packedGroup 6 0x65f61d396389beb37d46f99186a2fb45f446e4e8f91a61e6c27f95738cca55cac89d2172de652f4890581d8792014c17f981c9c4b36c46d988df042e0bfcc01556f9db23e1cab75037a06e236abf0c2212fc14af646a813f07564af2ca6c3ab3349596eb2d88dd2256237aae6d5cd11b94696471871b2799588678b9621284162de27292bf11ae19a4788556791c2559cc5b82a923494ffe05a93feb317578ccc58af09b9b0bbc6e6598996066622a7bd6692de55e0e81a96572c435884613510f91ba09b4887511991ba4ef488c4f4591ba09b40f89118ad7f235c33496beb09743cc77b543b9c7e39042fd980ab297237c6d38da52672652ac7fc3151edd41d64708f0520e9610e83f881aab07085c46e565dac223c7c78857bf8fee5efcb2e508d8fa20c5cb7a55e3abc65c5c84695832445599e90291f112a20b62b51c4cd2d45417e82f9882b133626446b59a9b3524a6a941c5dd25055e6e3cb931e9b7f10d4ca754b59dbe4b04a5a4dcd80724b326e2d777285a5b7294cc2eb253145964698a7d278a4872ab2d71721be3d92aaacfe32d8d396ea9583c31045598e43f8703288939a60299060a06f192c81b537d86d645c2868d3f50c964342704cf992bd5535677b87670ec63b7ab51c7a32ac540ae21a93c32ba202e416a58a1a4465bca6dcc71728b550b65a996f2a23b2364331911c9b7b0d1449e83409bd3236c7ca85f11e2157feaff8f9b28153d967b29717211a560cbd95989aabe2c34846998b15e25ecacd9d2212dfa2bc489e99b315dd48de91b9988b13723847888f1531365844a948de8a40f557c90356579886595abc3cc432f0d50866219420a4833104bc3552daa5a4902a69d52d18594fe69fc9240ab972dd4ae556dd96ea5b72789cf131695434e7898b4ca4673c4c9195257a4ae2d2a7b9d2571699487e92b9232a77f4efc90f5217a77e485a910d3bf1691578eaf19220a45f578c9174f659eca48829dcd3b911bd5d1eba388dca8471874a115923b246238a882c21922094dee18a937aaf8f17bc2f697c6b1f35814c7c54c7a98e236a7afcf5f1ee561e67219878a893512446d54258faa5092a1bc7cd286d3cbe4228f2eb3730514cdc54f1a9e2235abe8c2172fa1668e0a099a2a8c35184469503fa07e236ac24d84911c5491692288e2aa932114aa458b1b162238ab89d71311b9646617f9918b06717d4c195149a292236aa72ce3b29c9519ea3388e2a3f304ec8fc56cbad96236aae2d5c511c53c866d08f20b21f367cc87564d9c765932be0c7012f814bfe2f092fea90f1e6ca438780ab534a14c905757981261eaa24c4ef2891662691c99892b9142e636690b8aabf3d949174eff91c23e1cc5550b9890242e2c3dcb7f1eda61ec9198eff11b248e45a58b3f2abe236c3329756aabf29fc7b2955f2b52434ac3dc8db24ae3c4c9fe922f160a2bc47b28a7f0cd213943258f14ab4723645a9912932c5489626688ab2449443e0f8910e9dff48cc5a69238a8cf1f2ca09548da91a4ed2aa2c5ed0bde65aaaa8c4792aa165a678582d89d7b236ca23c6652ead506647082873155631635698c4a7c7106420598d6b16760dcc5951f9823e47e2ae3cf0f28a9483690695c6ad97191cb6557df845a57ba7c4c37b26f14d6e6d1935aa84b160ca124f959f2a237c27584ef1f5a210c46e8f892932088440d4f899e1e22847c484f309d613bc4bb84e511a63e5446f97df27c6506446e944711aa238438186ad1f5a3af478788a11f1213cc27584ef12ee13944698f9511be5f7c9f1941911ba511c46a88e10e061ab47d69205318a65a42f888d8b2d365a439495449d7b5a3c16a83ef1d7a17e431888651fde64b483f94672a4e4d8477f95a29d7b0fbcb478fad2a4a1c0c20586ad11a63af47d699690e06102c35688d30e5a50dc76d987b1dca534c46b8f9f1b7a4f2c0258f369d7b1d347e68ebd1c86549cc96942d32423e7c6dc985529393af64698edb30f63b9446b8f9f00965ffa77fd5d1324150de3639436aa8b238438188df0d5a63144218fad32d21cbc396954529a63b6c83f9436a88f237c7d6952511c21c0c20586ad022e511c18e8eff04423c8c99d95271db63fbcc3d8ee511ae4924b1d9613240a3e7ccd58ed91d7a4cccc509734a88f238438194472e46045c46f95250816210c3568ed1325a526477285f920565aa4cb488d7249258ec90283031f3e66acc6282d72d461cbcaa294d529a66434c3e8e0926fa499aaa2c8df0d5a4ccc47095451cd246bc72e9662a8333c3c45084f309ca13ac27789771f2a237cbef88431f5a0a1c85a881b283223729f1cf0f114213cc27284eb09de25dc7ca88df2fbe210c46993e31cb6237447094af2e295f7e42186ad1f5a10d41f483df1da2430cc96949920c617e446e91672fbe3c7c7d68843086a2374c9685f92186418c76886c7293210b421883df07d20fac1f686ad11a61c0ca2393e332d261ec46b95551dca0114025956522ca0d140f58ed93142569aaaad45f2aaa03b46e280ef1b9a5354a698dbf321a23540a6929e9b9b3ba46e68dc51f324b343a682b330a95556ab283452956569abefc8e105ce3d64bef88d8ab4f41e49398ebcaacb0464c1988d8b0f761e408c902a9f2b3e2427584ef09ca234c279897711423c3c17f8f95086a0fa41ef987b11ba045c27284f31f2a) (ReplayFast.packedGroup 6 0x23749dd88d90cca234c841813b2d1e1f4419183172cda4504305898124921ab4bf5568fa066420c46c813d11ba04ec7cf968f21a1420e46c96b52c8a420c3e8908d3085420e46a88d90cca199c32e96452212420c14a9954a107235446c964521055126b5a944929d554d6b7e953524415aa68df980b09d61f34c21526b98225e0a819d03311ba49ac46f912b183e236433288d322525aa41d89353224e12ec67496451a42302463785b7160a48ccb0a955f161a559486992390c9244248608d4f2af23264cc7963b05fe0a1c7cf910318b2568c0868cfd247e491cb0b8e5f1c622bc494a97b321965bf47995033a4d640cc46c55798cca234c25d85b71e3e1924884957905fe5aeccab96a101623cdab38c8d30976192410b97d12c8e5a84c1cd8390a2d49ae46c866511a65ad4b5488dd0b6e4424b1d86ad24d60a541498f9f302a539cb38810d1e3e44048fc8f3107c20d446de5671821a1ab442188ab3356102cb388dbd1e1266c4b2f96b92d5a411a935c6ad11b222ac9dd866511a6237493587d106460c9418b97732cd949ae46c90c12d52199446988dd2c764346cd58e06ad1f1924a2b87d90fae601a907d285216d5aa6b2288dd0b6e2354b5487d106460c9446c866511a622ac7de96b50cce12ec32491092af23f648a0984311be483c17f998f052a5a3cc2a90d129d258d43558fbb24d61d3475c87ad24e1610e4219842aaf34eec37f957911bd5aa646a88d91c625aa414a88d511b2197433386652c8a4424caa5927adfa649c9104e31a0660a5446e88df2256307c33288d3224e59146908c0918de16dc58292332c2a557c586956521a648e488490c11a9e55e417f910319fa568c91f92472c2e4142881c8df0cca234c881836f30e555e67de866511a65ad425d8f1f0c92442427987852af254847188e5d05fe3cdcc38879130aa655c41585a128463a34300503391be199446988dd0c9256bc9075955ad6a210c3568fbd115641fccaa9871103620c43e690f327ea571c819874d240a565ab54c8d511b25914841d3bb2d6a199c32e88dd0c92210c3568fbd20fe6554c38881b10621f3487993f52b8e43f4902903330466472907c21705fe483a98bd3172105585e46e88df042e44ac60f8c9919d2302478f8f0f09ca585c46998a716fe3164b5482ff2e4a406c79b82d92bc2492c176903529be31ec648950f28da4c446878d11217e5c14c8083852ded591621a88dd2c8a04fc0a3839d305e62dc88988d52892234cae894af11c213ac46a88d929d653a47739816ac8b2374324964511c256bca5788d312f246fab22c8dd2c8a505494497a30c9246fab22d10511bd5e8e25d864927ea5e8c46c5415a516505446a88dd220a237c18e864922120884c909285216e59149b891beac8b237488288df282a4eec11085b72c8a236433288d32d7653d4bf0944ca5170c7446e83a5251551369b9944cac8b441446f88d50442591418e9921250a42dc27784eb27ea411cb7a88d8a82b237488288df063a0e948849415044266947ac96cf250a42dcae08ff926e241427fcc8dd063a441446f8221074a6694b6795c105260a5494290b703d654ac82888df0d5a08842db86491e1e139427784eb27ea234ca748ee51ff21594c028e612c02090c7a491cd22ee0b649378e971032481433c91eb1daa4c7a9b8cf0f27ea4dc475755c1a0a207ac8608f0f09ca0b5c46982432b82605a85bc701286d505618e88dd074a4eec945c2211eb166a647081f508123d1c6f399a8b383413c3a54f25adfa5ddabcad3332f293cce5bf8f329cbf397c792561594fe14ac53e5179908610d47de97550f9a1b1c40d520fb0d246fa888c8910f7a15cc41786010c3e52d2b5dce512d755e0ea699782b2b30604cac50c99f5a450a730ce6121922352caac83b1056207acd0d4bd1db9528e42194a2b2af1e14279864932ae668272ece5f1cba6552b5dce5d2d754d4619293509e4b397428f58b191c61efcc584f4791c207d420491a2ad775aec7a3574fae9e4a728e5c8e103ea10248e54ea586d20dbcc4c559791a6615491551d19a9e3e546a64fd9a932085c7ec881aa1bb4f449d051a7a34e2382746c6670cba3c9aabccf0f237d382ea738346a0e31c0483854d78f2e535a9cac7d1071a418c8614f4391aa3b6496c939a9ea70e94831881ca1c31054c3252aba0f263fa868ce3b1c7a4342b31c7bf2cc536ee0888dbaacaf0a1c17397b4ac3f238462c912718c6587acabc0e932ad4ec681a93b12cad623659f8dc49f6f3c0c46e586f908661bace2c2cf19316736ad18b3f268d655632499549cd34424734568391c65c1c8015105863a44129e0d58d1db54a6694c88e09c1b38349e088d89eb32374470840905ce3d629b3c7a326cd383646e88db11b23834b41831d1f2a237c354843511a61c6ca9388430d8e0e943e988a30be2673495f99c51f6e15fcbcd4fd58afe205440052b7a6e60b9c8385683ad0623627f1cc1321cd5a0eb418e431c7a3f8a9e0c8db1f2a4f02b41c8db11be5a0c7ca88dd256e52bc9e088d2ad0723843639682a56f237c95b88e111ba0b9c7218e3d1faa4b947068ee7311a4aac9e1588d91be1e5cc4686a911ba08843628e0d0fa610d4421994925824decb274f57844e051c9bd4e0d91b6235c46c86631bd15e6ebcd88de9f6f52bc110992111c1)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x529cbcf4e9b8f7a441ab54c6470bba3ef4b54565990965c529d2c5e52b5d5a0eb0891e4b10720c4c3851d7843a475a716c40b1c5a620a9c0d3812d05475e01e83b103d640829afd35f11b93cbea4c9296a4d34fcc934599da1266672934c7d91e5641fca3c563582224a72781cc13184e3c0a8e8c40b307538b62058e2cac3b1904b0e50d39c8e4662ccdcb6b33362da26d8cdb31b625732723ce451c8e596a727ce4d1c9e596a838cda91b5657328b7c8e30f7e45ba9fdcc0924d563be47185e931dd3c0647188a331615686ad09410b27323840cb8f8332715dfebbf98551e014c26a878d4f261158569f78824aae755cc469578daf1a237ab11c8dd007a0bd40fa92971286588a919c3bf064e6532b7ed6fd16b9594642196509b7322ac2658db89de3190432e861b1de1395e72b863eb29b04fcca659a5862e57441df83a533495d56b1d8f9eab7b4b0499a55bf91c62284adf5649a40a5922b80ce771dbd5d9ebb38c62aacb2c34ab2577f91b222ac9704ebb9a1e3aecb8283351bcd3a1e743977ea29733f48a590252e013f6646c8649264a17748b34e8b8d5a210c3ff8e8b1e7d467e9e1919eadfb488486f96fca33f0c74c904dcd91ba085c1398dcca20b62cc882599fb33e5c32a4ad49511c162e6116843531714c9699285dd11b166a6cd488e09f5f13bc2759096b3530b9ccd44f9b91c210241d881f505ce3d1cb3882171f363e04aff803b04a558661b6836731314e066d38da527a24e02bc3d70d2f0d564e7529592aa073c3c8df53258c924c94471950311c2220c8b093f3237d540e99288d92a06586447188a511ba0b9cc7781f50c9252dc9f991612a4a61147d781a32bf1586646e88e305ce63bc0fa8843213222843e590c12c32593c38f9525324a3ebc6f3919f24e6068c19e519f91ba467c7ec8dc89ca308847ec5503a64a237432488d92a062384728932511c6236445286492b7a1f643eb98069ca30b9c46f866511a60bfc10b88e3114a4fdca4f82dd22d258ac3eb9806ac8b0bfcc9e5325a64a2364b2288431ca253ecbaa5179a9026002baad7150d8e5d52728ce51264a23648bc88d52c8a23742db8f1f0c9244249198e51264a23648bc88d511ba0ec435688ab2c8a1924b0a523391c248cc46e8f092d6a210c45594b709de411c40d8f3f20fe0d841ad93fb20e148cec4c96b50d5a210c45594b709de411c40d86c720fe4f04b29908d02320d44838cf5d1b79585642194b709de13ac823881b0d8e4f04b2993a982324ea2992c8dd11b2237c99294fb0cca234c17f82170c92585425d889120e213cc9195071a7ee5d54b409070ac2b236433288d311ba394446f864905fe085c4a888e105ce62548df5071af421a4483852338c9246fa992c8d911564c946748c1f11ba237c8958c090b6e2c1491996152abe2c34ab290d3247239445bf8f6d248e199446982ff042e2544b228d2118de3c7c324910927ee56bca5b98a730aa326416e968109de13ac8e8937311c23164b1a90470976449c80d926924961b64a6f8f2f19d2237446f912b183e302478495a323ae5c9430f95e12b0240d463d8c912a1e51b492d93a51a32341c67e811d30053cbe79798991046206c1e496591d36595475192b723763b143ab8e8ca64b33a460f88dd11be44ac60485b7160a48ccb0a955f161a559486992391ca22dfc7b6924711b2199410b96451a4231bc78f864911aa2bbc99294c92f664fdc17382ef1932629c4708c5914d2449ca24901b2a6a353c925947d29be5c94af0903518f63244a87946d1d9233c4a668c8d18ee318ca488fdaac933f34b24549591ba0b9c0fa96711e8e3724a4a92aca64b25448289769264a6252728c8d91ca22384b5a90332c8a53ecaa1884320fe5c52aa1d03311b2394447095432182353cbf68891097644a4ad796451a42192446f96bb0cca234c17f88ab0f7a224425d86670cba23743249109105e15ccb179133304e670472d8601311643cc38386070e995aee33288d311ba237ccc78a69042e58ec64c96150b6e2c1457896bb2c8e0a4c1488f9f241243a4a41520998de23848938c59183e237446f912b2466557c586956521a648e460493532f665bf4a3e923f248e406c92587072a8e435490493892bc240d463d8c912a1e3c1cb0f8fdb16a63de2b23d64730713de67bc979caa875fb425d864911aa550c8884e5191ba56bc46c866511a65c6481996450f7a3f62ce0c2170c92591c8df50ef883a0c0c877500b9156402c35587ff32cf659c7848f2eace307d42048de6a067237481988e111b2199446996712e320b9c1439499042e08747a399c111ba40cc4709671050e0b9c8e588d90cca234cb8c8223043a52647288f53317d670646f82870fa20c9418b966d228215fc305898105b6210c3569205329267027a9d3f31ea6068c78e4e518c9252dab38c64909e646faabcc37b1b79420e47082f50106472a819c5b72066420c46c86652af2234cb5a88df11ba04ec09e95af042e3e7cc1596711dce3944a7496baaaf3236433288d311ba420c46f912b183e449c67496451a42302463785b7160a48ccb0a955f161a5594869923911aa2bbcbd990c12af2353c64c998f042e29a4b8c8c5916fe3db4923901b2496537cc93947d2e4a578481a8c7b1922543ca36912f19e253346468c7718c652447ed5083a066) (ReplayFast.packedGroup 6 0x38a692794df18ee4d84a87960724ba5b4cc3c8d111fe6205472998f51c5157c6af89756a8bb1f4418b93cca107420cbab85e928ba5b2c38a85011f2a648a9b1cc6f2d914d9e3569366a58b4b149b192271ca6515c7f95971a1be65c29d9ce532b024eca6f7ce531ee95b4e9278c7729be4d84b694dcb98ee391c7f352079eca437c90356d3a4b2543cb695083aeae420c6e588d8a107238c780928b2eae234c05888e1050e0bac780840911ba07d47a39671210637bc8ef88df05fe014cc2f8431085a641cc38917f20c63e041388e2728fe382c1c196b0b20f1dfcc8351df91ba210c36498d92e2250e26f7d49905a239449e898711bde5422a5accf129694c26925932729be4c229e9d8791a324f4c7ba59359f1e4ca29e9d2271ca54c4e7f993131ca55826b049348a96b33a49629363244e394c7ba9457a05238f692e946d1fee33f2714d4cf244e33c49b1548999e24b1292dcc0927f15b269278c7729be48ec92c950f2452581c7f98d19244e4d2280cd219191e40627b0cc8d1ec148c691896c8a4fb49f468b552faa5e496a797d52f1a1151b6a36925aa58b51b4684536198fa324a927cc7b249d48ee63d8c92a43f487c91d5239a43e48e2914cd4d24514d266a69348b0f3353c914522d9a9e48b2729cd4f2691402e3e3900ab2771ef4c9d589bb136236aaf4d5e91db5434686888e2a783411c9e0575b9b3a5d6aa6bc4f329ad432686488e2a7ff368c9ff5555aaaa238ab0ec5dd2c39631ec6388daace359c447050ef886243baaead5d511b550eea1d88dab03b085cc0e4e399c7238ec72955f9910257e271fce3f30f151e62779478a5074a0c46d59b9832e66e2c30d86111b54efe91093beb347065ccd158339c7e60caa72c6cd29c94886af19220aeaf5d5c47187cb0bd24304450958731562372824d3d12add4a3646c88ab0bba3dc4332928d11be59343d188430d5a41fc8238f8f209265249b092c4aeaf23642ee9757099a199479794891e1e38a2a44c8d929b2237c45585dd1ee21334a4489511c7a3e3c82488dd1f760bbca2b548991b2536446f85dd11ba23644558f71099a19941778217260663f416c87070d5655aca445457842e481416e56b389f61b34b5959758cca1394cba56a9aa4a63643669046a91b234c071804528bd5a5e46f884310365a5c8e2575791a62374b0688df05de02c478088d92eae00f4b1d81c527b6567ca468da3052602048ff96a90192033c924548d9e42582c874948caeaf236446988dd2c1a307446f975705de302453f955f01623cbc8938c991e0233a446a8aef1eca3dccad196b528ae353c42186ad11563ef4a5a96a927a63f6462c950d238a31bc20592050f421e4cc9a90fd2406088c10e870705263484c4197071f3e4f24a7391df021e2dfc6de972506ae4fe4af08cfd2cbe406cb2d924b206a537c63d914b24a239b47378ef12cc15aa621a96a8a8af5ad432385dd28ae53ac93493251cad4e061119380aeff2364455977e9e5f506446e53d391be0a1c17593d31fb23eaca7a55afb33663d28c1d18327e93c0678088d90bba56ba780c8dd1e023cbc32488d90bba52ec9f598ef042e5da29f5c8d92d6a53ec46f907f27d53cbe79795832c462382797c8e12b063cbc46f884331a23f64c2358d19e02237cc77958311a61ef488388e131a210c421699a8aed35834bb488d2a40f481cb8b570f908a208abb4c2ef29f663bcbb4895105ba38f490290490d56513abb4c6651fb263f4cb486ab2ad53956a719520a96b5264356909320fe64d4adb53eb91be210cb8a51b18f7a20a441c8824b1a3237c356884331de3f649e991c4b397406c9265135a26a4a72cd4c8dd11c20a1c94b83b1210666a410e93d121d2672aac1cf0111aa20bc3de958330e254cc3bf86d131a1560eac191b10f7a235441798ef0c8e15cc73388910ae6191c46c85dd11564faca5a8e8911ba583446955839e0246c446a956d226a20bc32385731cce63bc470828730e2560c72a95ed11a65da4b8796112bb21aac75188e105d645f446e82871b9a07d4b388f471dba40847769655209e22b481d51b191aa3c0474d88dea7a748143cb93d2b26b1e5cb33586fb0de237a7d8cfb1326a46c2780cf01086a63ba780cf0126d260dcc5788d4a6d32364780936911be511c7d0536991c62294a8e54479e022364a238fd911be1ab445588dd05de088491987bd007a0eac9b4917b10861bfc3cb8f8d0dfa5e52a23c8d911aa237c78088dd1ed24da2befce9d1db53c0646c88e11e025f7ca2388d2afbf08b417597df30be6242780c8e105d6236446f8f011fb20a1cc5a8e8d11a63c64c698f0f30ce2372746c8dd11b2238446f8f01050e3f64c3797e09f435364469536991be1ab42ee93691fb202c41778221251e3e84b338ee52b6e210c83f91c4a7d739349f551bba2123c6646984ff1e3162c621a98b0b15f62e4c774efb8cce3beabafc2172ebd57c646f8fd930dd3d1646e88d507623d14af8597588f61504cba586785ce0a1cbcc9867315d64ce46e82e732654e9694693a52ced568611b826a9f1b237c8d789931f1939d690b979cabe357c476e54f7a9ee3dda822c8d3208a39d29aad3552b66568295bc2ed085a0b7ab2ac33b06724792ba9d3bd25993d8e4228f629c7b38ec71e9752af3f2a542a98a92b2b304eccac54a7b252)) (q (ReplayFast.packedGroup 6 0x43dc99e979f2fc55e36bc688daad335a6476f50f791ae2cfc57888d5160629a491190f733162d1c5ae979d27ae4482a46d81525815e3646b88df11b25e34a46884b25125f1a995d6590d9a5c729ced6f3273a43dabe3c8d70cc61ef4be398f2ad172cfc534998b168e2d749179257268e4e24ae599612d155c069a19700af1b5e3446e59999156238cc0a99992c2239daaaed03526115e3646f948d2f1a238caae88d92d6a0c7420598ffad3a235c42583a50b0e22ac3568e2b208e4cd41bd98ff1b7a4a1408c90b72f8e4caaaaec8dd11be523446b978d11c6102c46c96b52d3a0c5caae89512dd23f2446b85871c560d5c8238dbd21f20464cc3555daf1a237ca4693bb11ae23647f496b52d3a4e0462c8b3f14d2662c5a38b5316ba238c2058317307631bc3318c99109634848938ce9183a48bc92b934724722c0c2c388ab0d5a55749968e2b1e7629fc823933506f63a4c6de93d9022e2354577913d24463024b79984b247e490caf0901b206a492c99394df2a1e52d4a678c7718c65c346138f5f18213a1660e88df2e4a57849fd90352ac2666c9ec569d91ae5a7471590469ceb38acac4584ba85a572a781cf0318c55e3646b986111b1392620583172af16586bcf9960a5570e94a5e9759332e4aaa716d4bd2eb238b2906d759241956e6adc8e492f19415682a984aa91b523446f88d71cea596436686c72e3a2362c89c5ef20fd4e0647193812e3139d6a4688df11ae39d4bd688d89ceb235cb7488e11cea238c21a90029ceb235cc3088d8a1ef29a487b96f2a8271efca095121967e29a4cc58b4716ba44847258e4d2c6239d2890cb3f33162d1c5ae8b032446235c89099131ebd39d686a8e749ebf3d7ccb0979ca1ef4cdc90b99131c9a4352bf1cb3f1606235cbce97e31ebd63766798f2eb1075d64bcf98cca16b20bc41152a598123cd2ba5d0d5242d5236470948d11c65d2c46e81f507623f2c173904b2c164f44952574b91b65234ba5961111c2105446f88d711aa23740fa90b511c25d2cb08948d2c1d42d642590b52d4e1b243e8881f3106637285ac8e111ae237cb0888d511ba07d447182e7209642d487b94e71dc2562446c50f791c2237c46a88dd03ea238c14382e71096105487b8e8523da41fc2f788d8a16b238446b88df11ba07d4173904b11c60a1c425864b082a456c85a9791064a0c8c78791411c2236d446982df259a121433492052d6e411485751ed91c207d4173904b050e10548f696f92eae642608793d0a91b5d2c46d85f111b140862419478a1a7434cc6650b591c6238485a841531bb238c14398dcaf330884bcc588391c20b9c16682d12ead5d2e46b88db11b2198ca4e520ba99e621ca5f920b24e9412e470828920954b8646c96e711ad577e6e29561243a398ebac967aaf1b2cfc7bb996124195f965a98b5d11b25584bf28dc4b31748bccc5551591c622943819162a6730c6c1e492d52672545287bd0c321ee5d5ab04c4f129415b2660e8c6f2d913c0e78188dcad8f238c38a87cb2d8d5b2660893fb184e493cb6494df18c64964b86922920e2391c7f998cd2c11649647090c3324a5d5ac60d3491fe54f4e69093d29e031f3cb7a528d9e3e454ac91c11d06f20dc290dd7a924ee543c90d56df88fe166c2e24f4fa1da3d3cb6f5971b2e2578a9d2cd21244d3d3684188daa6070bbc9814e7f8e2639fabc7c4092f1d48b6876922c9bdf2c1490e522da45a37ba8c5c27d231553be3c1865529dd486e90d92c4aeaf20bc831908aa1a7434c93a54b599d252d2841d0832eae1bfc7a693a5086a23749d2992321064414946531398c661e4bd49312a58b33a4962592391ba4e94bab9923086a0c7478088d5318262e4bc6986f1cc6442446f8797074e04fcaef88d30162236445585dd21061bfcca6959d28b65e949708fcd03e23c7cba54f0191a602c446c88ab0bba4e94780975732460c7484186ff306e620c7de902111be5e34c3787970d5a210c8848e6311ba5234c8498d928be0bbc07091b9232a38b499952df8cce4b7a9d2d0832eae4e94a5188d31caa5d5c05898a71e3e40fc46c50218c8e588aa51d75711be4eec84158658812619272ad75721061bfc7a688d31caa528cbab88d90bba23746e683b1007a085c8878edd022640843bf99072e9d408672a88d3294623747808dcd0762085c8878edd05de00f48bd827104de408494288d91156420cbab94a729c6470c3bc8649296d470e08988d305fe4c8c05891c300a6518479b99591f9a0394c0f8431235a570cab18dbd0d5e4ca2a71d0832eae538c2ee9523208e57a4ac6881d294a588a994d8752e21528e46c88ab2eae420c37f88df30de1e5c36486ad1086528c884978d3212652446e91b9232b5d5c84188dd007a0ec437f88d911561e5c35699090162177417792cd232a0b04942977f216e4ca4a319855200d548e2819522a0bf0ec482f56239e3e459ac41c6d30da2538ca744e5591b22354bab90831f7a3954c38882b3106191c2ee950311a6588c02982ff2ffe3f349638779296d4b1e7de88ab0dfe3eec3a79463258e656cc6d562391aa5d5c46f989d2c462362999d75711be1e5c46a864721061bfca4693332f3646e4776856d1d0e3b740f88f28ac47191ca5b4e2998c65b4eb698d0f1a220e24714508391c2420c46a96232be1648e47185e93099) (ReplayFast.packedGroup 6 0x237410b895105fe0b9cc4a8f14a58b31646318b7f299232646378a7f11a633a49278c7729be4d84a8792c519e2533cad798869ceb236c73a88d6ac07236446e90f7323a238c46d88ab11ae3fc446a960311c25ad41d881170cc6161c20596e72dd22114aa685ed239e4fa4ba69089292642ac21a96f92e2207c4ac78344ac07045c46d840b11ae383cb0187d132525b9c42293e89fe3236c331864b293a3c542f68ff0af3b29fc4698a692f3a6584820507b91c207d41738e0f209644eac8ec8d730c22362b5ed6bd11b93fb646c85f111ae23643318feca473495c91c4e2999fa33a49fd8e28a30b54a43259184a773238420a983b307e07d46f393b8a1cb29fc87288d2a89733a49fd8c11264e309ca8792c52c0e33c492e94cf30f231dc7f98c631ca65c3491390712895620e173904ab10f29a4a6798873106485287bd0f7323a41ecb07961125c141eebc690f7323a41ec46b904d322a2352a89c2ff22824072c8ac22d074e045c46d841511ba64549d081f51c1e0b9c89d833d0512021487090312a26613c6ea93651e7941ee46b978d21ee647483d88db3082192c8f1866311b141ee87b991d11aa234cbc688dd1c1e0c8410c907b05ce58f414497c8ac7b41ec96c8e0f2c7a44eac8ed91d1cf2235c91688d90ce643dcbc688db09ca4aac1d388e3063a08b49cf81432b9e434446e52ab91aa192c78a5453ac22514a73cc8d7108a48b446d88d92f96161caa688ab3021646e46a8117323548b646e88d9245a5324bc688d305fe3264470991d1cf2236446b88db2d6a198c5bf912721ee238c205831d30764aac916821916a63fdc1de913d14fe33a42c38845115663fc734959522e20dac1ac90092bea0a5457797829cf339e491694c911b139e646e88d92f1a647446b922d11b6198c91a88e1224e31bc2c38b531cf22bbc46982ff19322dfc67e913d14fe238c2058c5919d22114997969d1cd26664604927c9cf343dc91688db11ae6474470884511b2198c2c391cf0b3a23642c3866311c62114afa864b11565ae4aa68e79098a39dc8e985ed1cfa4fd48f4522da1ee6474bc688d711aa48b41d388e3063a08b49cf96e92b9e6172916d91d11c643dc18e88d532fa4a14470922d0f0a1bfcbbc88db11ae57d442288d90cc6161c455932d239e5ae4b7797bf1dbe3a8474893452e9253049f487472c1148b65bf88dd11ae2354c8e88e32f1a211446982ff19323164534922f167e495ccc593472e4a48dc5a38b0315e2488cbf2952d203633f446d840b11c233a446c86630b0e4cbc7348c6f224e5ad4925969d29be66649fd9259264e543cb038d19245a34546818cf1299e31dc7ed8c62af0731bc62c8a69245e2cfc92b998b268e5c9491b8b471606488c6e2952d20365e9c6099783249a537cb988c632f52543ca368c1f2f1a44ac4708c092e7249dca678cf11e5e346493a927b24fe345487690291eea48c4ccd93d72cf6426c77494cab21b64341a280ef20f149f6534922f167e495ccc5934724722c0c9118b472eee612c91e93f92036492ca6f9259183e5784bc68dc5276256e47ed8f35264e318c93b92752a1e533c93d960719e249fc93e8d191e9d4396adc8f35967e29a48cc8f351c9e3bb4a9c90e4b23b235cc3088d8a1ef43dc46d54bf9fb652fa87bc8d921ee6474761991d2f1a237446b90f72f1d3b0e471828711a61334471840b11ae161c4559235223a3b0cb0897b6a75f198cb7481f5108a4ebc88f85ef2a8a6414770949b20c63f2cbc0578f91c60a1cb2b80bb01725ba4bc7591db23a235c87b88d90cc66604b7488e127765e3417f88dd042e21142c38e69203e4df4922501f91b2235c33188452f1a161c73491cf265e22ac62c8a69245e2cfc92b998b268e48e4604923f11ba44ac47099812776307c923901b0dfe13cc17f8b532d6a449c87b88e3081634846748cfd18de407cccc968b2496578481a932724aa4964c3c8f751ca6489c68c96072fa631dc6318fdb273a192c76599051ffa1734ace88310b363e947ce9982b23b236447088d70cc6234c27293ed099a235c33188450b0e22acbe591cf23a660447488f9920794df61b3937cb3032dfc46c88d70cc62114bc685871cd24cbc98a88ab05fe237410b88e12d6a3164534922f167e495ccc593472472302491f90f711c6102c690972527f2406ccc08317323a5ba446b591da48a64741ab836706d636f48b881170dd2522c46a568b967e29a4cc58b4716ba48bc92b934727125a2cccd933d23ea29facc0c8d70cc621142c38e69265e326417f88dd224e44ac60488e3081633a467e969d183e578481a8c6f33324c22761c8d7108a198c2c391cf1156553446984cd2a7a1394b4491592982411c91296ef1d8618accc093e4a03f1bfc45588d7108a5ad4331953d2cee407c8238fbeb333085c2c39025219609cc7e886af2c7e1f44ccc4f35967e46646d890712b9a59ec79a53b1a06a4ec46d890712cf65582bf1c0ef11d943de46c986111ad3cd6a5e8f34a2cb29a48b253af91aa07d475388db09e64ecea6e9928a56b105495a54bf99d2238462c93fb18c6493c63b94df26c2543ca5a9607299e49746418c85297e61e43b893b31ee9588678b962122564ebaadccb3f14d2488cb7995b8a73b235c59f8a7f11aa2d4c5818a6915e2488c9ce88d333162d1c5ae88d92f3a))) (q (q (ReplayFast.packedGroup 6 0x5584b189354acd317c43328f109f6f5c347db8db11c9e59a4bd356d594fa307c46f96d51e693bbeb08996511b1398e9178b3f24ae4d1ccb18e63240d5f8e32594b6ae0b00ec844929ea17f343c68890bf2e0a0e1407697e2ae972cfc53f8f65168e2d744698a692e965584b6e8eef2cf65d6490b54bf91c602e405d97072f21647646f88dd042e647447194bf086a34845bf895111b6234c17f840b2c062364b76811726a658eccd5960b1f36449c8ee84f309de3264b408c591812671c9d8960311be234c17f991d11c652fc46e82172dda58eccd583b1022e10c4216840b30fa29a4b018cfd11a629fcc8e88e3297e2dfc21a8d2111ba5bb446f89512c763e6c893821705fe236c8ee84f319322364b05968118b230247f88b0516a62cfc9179565168e2d74674912b183e48e47b692472036495c9a397252bc240d492694df26a607c4aef8c6f289561f6b6b973d1c2a38141be838330fa53ca9d8caf127622c14aa6971ca3bb237c46982ff11c6085cb0188d92c162544b1d8f9b2f4266ac1d88117086210b42058053296e42243258ddf267e57dc94f8efd26b2477401d851d208638541dd9633036e5b440b48f369f3723847cd81f505ce412ca73560b91c6234cb1d99ab1e420ec408b88df042e10c421682ff0816014c05c82b72282582ca7390e92d1a07c48f2811b1c5e633c76e90a503aa05b4c5656ed96a6236446f88dd042e44acc8e88e3297e10d46908b7f11b6234c17f8a7f19fa307c6748a69245e2cfc92b88d515de192ca648ff11eca52dc64c8b05168e4d1c91b8f0f16ba5c94923968111c23164893901b181257849d890351b5a56cc92696ed2196537cab092591fb64c4a9d8cce914d248bc59f92391eda495c53f8f65268e5c94a1a901b11be2d1c5a98b5d183e57849d8924d29be236446992232b7243946e293ad18ca486aa5fc8df11a664744719603297e235457898b91a42646c46e965711c2449ca0188df11a60bfcc8e88e311ba085cc8d965711c2449cb0194bf11aa58ec46c8c5933560ec45bf98b91a424d4c08b8af111b6102c02984f31812422494f8ddf007638549138fe5160a1f44a4d95452ae1500e64c94029c8f5534a63522794d248bc59f925714fe3d9491b93472e4a50d480d88df183e57845a38b5316ba4ec492688d9323a234c67e8ce924464394adc8dc5275a319493b97a92fa64954b0394b524ba3d84c3c8ff31ca6489c68c9705219652f49eb8e472431646ec8e88e311a6580ca5f88d508163c3c05c80bb29ce236446e83b11e42582ccd590e903e24224c8d54bf91b6237c46982ff323a238cb0180530c96237410b94bf2cae23848828aef0762236445594c92d6a52dc16c924909de3b94192813b2d1a3f2c8238edb1e1208dc35598e8a20b580c46f991d11c6237446d88d3297e595c47091051a42449c98494c911b14c2664c8c6f16a6237cc8e88e311a6595c8958b3f14fe2dfc984540398de647447188df11a6595c8958a7f167e2d4c5bf9308a97f236c3258f0f296e2362aaec8e31e1e02e405d98231f3e5e42984cc59183e3024534922f2472495c7b29347247e491c80d8cfd19d25c9498495e11a1e5572984cc59183e3024534922f2472495c7b29347247e491c80d8cfd19d25c94af090352612344440994bf2e973d945a38a6916ba5584b6e999b2e956476c8e88d89c2b3b7470a9402ab17237cc18958b2e25385646f8f811dba38548b94e199c322382c8ec8d311be228c46d85f111ba1f2cc8e84f309de13ac7878f952192561c17f92c4b23b580c469991d11b623743e583b111be44ac2f89353022e228c60f8a69245e2cfc92b98bb2c5a519cac388e118b6383c17f984d027e24bcacd8b7f20a234848449189160a2bc4bb5803b24462d1c9a392372eee612c6e292472f9e58849fd8fdb18c61c549b1584dac06647446d88dd317658b446f88e103ea0ec4c26536391c233f46748c9905ce3aec9b1584da3ee1064b1688e10be21f2c4519587309a5d7cae3821705ce42249568de7274562ee46f811711a6014c2058f2105fe62ec09e90e933564f2c8448dd1034d62ee20583b111be17c408b88d300a662ec78f91c125b646148a38161006a66aca49905d285646040f88e152e7962ee2f888df20a26184c5d87cb11464ebc381811707624a5420588df11a6014c10b963b335644f29d7d8bb08160ec42f8811711a6014c47081f51c1e5cf41f483ef07e25dc49d790a520a2380c94a8f811dba5d148d380852c1537466e88dd322b944f685288df227a3d1487b913f03e208ec94d8fd125d23f82c5dc2193175468e17f975e9bbf50046ef90389c3338640f991a2a14b4294a55915e9bbf377c6ed81a4b32f3f94ccb591d9146234c46f88d5323a237446d85f12b5e236c2f8991d309956be17f979d0f9658b4ac392c5aebe2382bcec5f11e1e414289ed52b108a43da7f2c115225a36f287bc8df219e3e04821591d91aa236c2f88f9520a1580e46c9603323a238c87b84351ce9580e46b991d11c6580cb748fe511ba0ec418b840b022e0d141ab91e49fcb235c46a8fe516a65e3446e912b183e302459f8a69245e495ccc5934711ae235489e8b0315de488c5a3977730965784b79979d1fb6490446d88d3247248fc9238f1721ee64744719603086a3484205831730764b14325866311c6) (ReplayFast.packedGroup 6 0x652475b507ba0f62364c5188daa7c709141218f6ea1eb07ac18f9920b213238417381f5082a620c845990921e941ee46c907b27c644ec46e88db256a238418b87d10be22294854507b91b2580c79a88dd11a6236c89d93e320f61c0c45086ad0fa217c4b5a88431d164eecb1696f5325e0fa41f7832520fe4504c1590fd240a4c7a83dd63b0fa241ecc4194e711b2228cb7a999b32594f8e46c913b11ba383c46d88e12c5a580c46e88db22764f8c46993cd022e17c44528f5d07620cfc0f5963b2f0a5c1c7cf8ed922825b6482f8f952e094f36b0188dd11b644ec79a93e311b2383c47087030be222949e697e31df65c0c91993f30cba430ca2c88311056168c43c88ef21e61e4cbed53e3a276237470788e10e06580c4698f3511b658ec1d881170d5a22843e58f3f27c63c2419f81eb03e2549cc4792d122823b6446c8ee30f9617c48a196f51f2a3e7cc969807257e429ca15513b91b244ec46d980b11a95f6ebed87530c161a9c8c1513bac063cd446e88db11aa44ec32588d311c210540fa988305ce4f2cb71831b12aa4b549ca93d1067a012ca80919b023247346db9156adc7235446d960311ba44ec79a96e311b22384173988303ea17c445297e327e65494c2290f532126492b71c8e105ce07d420a88d3074a0c54b7182212d7a422c08793cb050a3e1c8a08f570096603289dc8db11aa44ec8d487d11e6a50ecc2190571f2a3b4436388d30bf2571c36688dd1ca25494c4f8c991a4233f46048a69245e2cfc91c925715de578c9a3923f16fe5c949fc8ce911425bd47f790992c562d544708c5b293e5d2c1738dc920360bfc75d96c8a277235446d913b3016236289dc8a123520c7446d87d133363cd4356832111a60c7c8a088dd04420e94b0188e1310610540fa82e72bfa44ec9e18ee1009664dc1c8839b1e7e3a2c9e598351f0a4eaca898f09219a58ac83f8fb0b26f2284ccd84f30e2a1e5c84399372c0a63e4a8f8ecd1d621e043c48f4aa353235446d88dd1e6a46a43e5943b1ca23b44a9298430d9a1b1c2fc90571f2a22847f78f5d21322384173910aa3532374b0188db11aa3cd48d488d930172284c058f952fc5602e2f890a90fa61f54c0551a984420e9446988e1082a07d417390f52d7a422c885810f01120a147c391a92282012c6f582b11bc240e4c62d20531895fde42198431f1316147c497f2a2af455c1b0835d2fed667e57788d514fe667c7db588391c207d4c4156e3862a501accdc5fb0e3a45a2731c2e71f0e0b72c06d41b0576379a8aac4e522a945362a0914ca2ab19948aa4fef9fde6032cb1ca7f11a629a49178b3f24ae4d1ccb18e63240e666cb714f35ac06237c79a88dd2772238c20583172ad2236c27288d921e2045cb918dbd06e60dd477784312df65f8cb82905f214652aca4981c1260e4ef4aa091a09ddf238c2058317022e36f4bc28f210762237c777985d248a0a4c7cf835321d20144bad82bd267143c6ab488db11b21394bf188d4aad33cd446e93b911c6102c18b983b11be580c4699569022e0ec4790978521e258ec17f914121f666acce355699e6a4ee447183172c06237446f88db11a6102cc1d83c911aa192c10b983f05fe2364ab497e31e1e603c1b596832c454ee6b018f3511ba4ee4bfe935511b14ce646f8217079245c499c805125d60cfa9aad8a311b55ff646f821711b60ec408b83c911a6014cc1f963b32960bfc82197fd293e4d5476c88d9114a51742f88f5d20be0cfc6ef99c7046e54a46ec82dd09e646fa9dcd3b9336a23629dcd3b90e06236c46a960311ba3cd49e5904b11be234c17f983f08160c5cc1d980f2f3a2362825c8d9279b236cbf193f3279936a66d48dab30055ff68a09355a7964d529dccf352772237447092b511aa60fc46997fd11b6199446c58a38cca5c0a9dcc8e11e6a580c46e81f52772238c18b82e73146412c0449048a7733cd447088dd2772236c95a88d52ab22362824c8df042e07d420a83c930764fc476e8f5b021e01448244f5b91be3d6c76e53b991c2105479a88df2c06234c02993b911c623740fa92b511aa236c17382ff1c3202248d48deb1bc240e4bce88d89c33580c79a88e111ba237c4698217079255a4c0e84151dba0d7cc1d5355823e6264c3088d8a773234c470960311be3cd41e4831711ba085c17382ff050e4ee2c07c8df11a6014cc39941b301d647646d85f10cca3c4279acf35323a236c27288d911b659a44714f67967e2bbcaf18b4711aa4efc7b39354aaa3161c33995509e6b2364c8e84cd1156580c46e8f3511be5bec46d84e51c325c1433282170762045c2058b531f362c147238587211211fcba495f729263c2c0dc8e149f37580cc8e88dd1e6a3e6c46f82171c324844b3a8c9918de44ac60f8a69245e2cfc92b8af12bc62dfc91b9247268e5c9460495e11e2e62e46908b471e420ec49a98cfd19d2488c6e28fdb248238a4b698c5918ca07d414382e72daa3f2cc00521191b619946f4567591b613943c296750da61b4490856fb91b6199427296111e213866c8e88db09ca5f8c46c4f9b91be580c46e8f351f36647446d84e52fc623627cdc8e10762045c205828705ce3e6cb388e19027a00d4b7d4f3591b6647427288d50c9652dc46c582b842e58ecc154eefb35600d41d884e533563bbc09e9146a6ab55849eb8b3f1b8a)) (q (ReplayFast.packedGroup 6 0x5876b0e88daa3af475c46e50ef878e43bacacd95911ad66ce90399b2aeef481c582921d33665ddc46b525bae4a48dc92d5777aeee437c9df548791b6139ca5b91150a2217b4a43556da7a25c62b8fd2d931e15b5e0fa83b12dae5c7aa04c1f507625c7a883d359311204440d64faf91b65f8c7d79106abcf1bfcaf357ed91aa2384bf694092ada11bc3809546acfb2384448967cac6b0c9c94352d391be085c17f805325a6652cb1d8fd31db260049de970b047e08f40e096353005389646f88d700a60bfc10b8fd3329638941e497852c764504c008ed92e0e5b6411b823f047a5994c01929b223204740ea9190a0eb1b4c47087852a4212cc83a5699ad32238275bceb71db555b62ee88e10976192c44885730c025fb441796b52ada53f49c790971db64c147cc902d0d2a42c430285092455541617f821730565414a7a50b98c96139485c94c132c95966b2c86c7265554161e480532a0a0804ad054598e061f1443f9458a703235446b963b2f0a4e0479083170816045c8f291411db236f4b6c834b06aa41e402296233131551e4708f991122551cca291bca51b197c3228f14a03331bc80c509591aa11bc84a50e391ae0f24871928d21b54e8611193a0a5e311b497855078d8e1b34331950724ca5e32903d2073315451e95e8edca5bf1e8496f59ab915659aa79ac57f1156202442187bd26f154267bb98a191ae2c14c5050d398de434a7b3c6af22e56236c4693531ecd62869a998a09d6f1604816520d91c648348b45967b2ce4982a09d41311c541ee47188a10f7e21fc38198d6a41b268c8b14dad94fe234c6d6920ca36717fcbc9514da29a234a793c8e121e63c9a756c8d7108a3ab2793cf27236540fe46d8663207d4d863de970eae435c8446d5691a4ee5a42732ce6526c1434ebe990d32f995f963559810acd72024b35522195e2488459f97e5326160ce2b39832ac07580c46e907b11c63adc46a83b11e42542446d84e51e6a58440cc99ab11b243a401a914732c93cd646c96031e6a237483d8eb72d725422c89c5ed32255ae647188db0cca139446a87a3099a65d4b5c91552d663a2c3e88325062e59b44c090dc9d17238c46a88db09ca5c148449996a1bb437426687a3211a3a2cc9a50dd91c2620c86e9822ad73238c46d88d51e42045c205963b2d7210d44a897051fca0c5cc1d97852d9a4fc2b5cc8e32d725e42b66d70b1db1542683d88e311ba3adc46a960311a64e04a845997822e102ca4999972d995426b0188dd20f6238c75b88d311aa3c841d8811708165c8cb1d950912a210c4bf483172f0a50146de8ed922825b6482f929b0076011494f81c1260e64348c557e9ac06237483d88e31d6e234c79a9509086a23647f2c84311aa236cb1d98232d6a3f943e8908d20fe206a7f2c8ab10861ab446a811708165b3494281f1216e64fc277970521123f94bf4582387622384c4181f52ef5542646e907b11c63adc46a960311a65ae4b0188dd20f63adc79a88d511a6236cbc888d8ad735d54c2e5791822e210c35688e32c76102c4559791050e0a541498f9f11c26054a7392d12d6a36f478499b12cbe5ae482394e51dbd5e46bc8950931053ade75b88db0c962364b08996320f6238c75b88db11ba3cd432588d92c22608c21a83e7237e13bc27597e7208e238c205952511565fdabf3d0472dea610ac11ceb711b6192cb0898232fce13bc2759047233d658e2729964a70358eccd5519f99d2326483d88dd11a6467c9c088e1224e580c79a88e31d6e0c5c6378c5916fe2d4ccb1972514d248bc59f9239247a4f8cbaa8aef2e9654b480d924b29be065c7cf8ee1334a348446c88db2d6a102cc1d8a7f2c221ab445588431812304493593272a1e52d4a678c7718c6667c716884311561b1c83f93c10b0a0464abc93789c5b20848318e2d242e3f5494290b71f124fd27eac33f1ede066c7ea8b6927b25cbaccfd07b11c63adc5bf8b532c062374469975515de5d2c608829114fe236c32588d90332065cb088f3514d2631c8e08b051e3e667c61390e7183a56e4c0e986328214f8e83d88e31d6e236446d88dd11a6467c9c088e12d6a580c79a83170332065c9e894f520120c5c46c8199032e5844205835706d636f49f190c502326014b83958d281a3b848318edb241e0d1a8cfc8d320f6238c75b88db2c06237479a8199032e4f4432588d92c221ab4455884330465f9c27784eb2e32411cb2988e12dea3b9c85b9843250a467ac84c8db09ca5f8a75bc8d91d6e236cbf184ef09d6411a75bd07b11c63adc18b840b11ba3cd48f288ad3212557421a88db2d6a5494bfb555d9e6a237483d8eb73212580c471840b062e4794456985d334a236cb5a95252fef610c2f697f6aeab5e14baa590991c60c5c47082872a4a642275bc8d920f6238c46d8f351d6e10d4bf184ef09d6411cb7a98429d6f3adc83d960311ba236c79a94d90c96234caae87cd0f9e4fd4a5b555d91c65424b5a88ab0d5a0a4414994d7052a192c4218e512cda5bd47458f09308641fc18e95d1263e5b14c90955d300a090c16c55099086238c205915b2a1252fc18e96a6a63f481417f931ea97f238c205915b064652fcb5a88ab0d5a210c471915b2a124c3487e4eb7a0f63cd446d88d911c2583cbf184ef09d6411cb7a9842a61b1ffc8468e8b240a0bfc83f9897261a) (q (ReplayFast.packedGroup 6 0x3eac89588d3224e316453493c514fa3a4c59f8af1277e48bc92b9207268e48e464c9931193223744708fab2256234c8938c5914d24f1453e8e93167e2bc49df88d9099a22ac9179257240e4d1cb019239108a19ccbbe88db09ca4d848ac882d10523024892923f2712491caf09829206a4c9ca878f072aca533c63b8fe716fe4582c98d9312e66572c91e952d27f660a4993950f1e0e5594a678c771fce5bc45bf973ab087238446c8e932c06516446d4fab91a62364a6c88dea4c7498c99a55a791ae2114a9e516194d22bc4af28e9314fa234c9e2922122c14546c4492aca2c330249ab53d3b21e3b72ba0d50f2e824f4a80cd3271cca449c80c4f51ae1a399463b8f509f07543c7c158ef9d26580c53495e531de4592ac2ce932c0629a4af1997131df2bc485a8b04a2d71e648b5527b89ca19a478a52a5a54a49ea749c8db1d2623642798649296d525647081f5255a59c47c058dfb1be5252749c8db0c92237474988e3218217a43e588a111c26114a8198ef23463dfc46958ef91b63a4c47185e90f962284ccd88dd2182238417398ef2b0a61140fa8e5122c245446f388df2d523724ad381a306793a4e46d88dd1d26236475e88d31f5613bc2758f0f208e591446f98431d26236475e88d311ba236c7d58f0f2c8a237c73a8fd911b23a4c75e88d311ba236c7d58f0f2c8a237c73a84eb09de411c45588430d5a0ec4173828703ea53ec9d48e432c7610249a88ee71db25434ab6935f256a498470783e7233a49cc08b833c9c1f383c46e584391aa3ef4c2152b5a56a23729d4c8dd2ca64ea49e054fb9086236c27594fb20fe5c527d5c8d911b61924a5b556d91ba5c64ab68fab240a4922ba8c27300765d42749c8db0c92236474984ef296d49266d180b924913a4e46d88d91d263af446988e12d6a411cbf68f0f245623547de94e91f1e1aacbe082ff00a6236c75e88d311561774324961d22ce44cc33398550e9a1d6c3ab931721e55f0646d88e111b25ad491588d51f7a411cc2188dea457236cbf68f0f11c22374915821711b23af446982ff2f423a4c02997c107625ad482388ab0bba12ec32491291f7a563408c91672a32588cc2a941b227e014c17f88dd042e5bd484683c9303a3a94b0c99232ff144feac9913f132e5e4c30f85ff21624a14b9e97a52e6a604ccb3513f91a6014cac9941b0232238446e97a1227e46cc9c1513f87625cf489f9043313237e47c0512991b65fb478788e111ba48ac10b88d91d7a234c17f97a11d26014c89593532f8233a453f96b50bba44a48609127097631645bf8c990c9229a49178f8f1db63024bcb8b532efe487c86a8f6d240e3dccad1972527f260ac46d88e111b25ad4823884320fe206ac15cc1f2bc240d4ce594df305610c421695192c465d945829593283642fc90e8cfd24b25b6cc3c956128dd60ae46d88d91d265f046748c9918b223848938b7f14d248bc8948ebd11a648ac46e963b1dce2d4c90f8f6d14fe481c7b995a32e4a4fe489595e1206a672ca6f90c1305631bc993950f1eea533c63b8fe726ae5c1cab091f92dfa55346f7522b91b6236446f884311ba3a4c75e88d32c765f0447096b5208e177486086492456198cb3e881b20fe3ef49c096f4a457236c46c85dd0c92459ab3ec8df05260a447cf94e721d266c4b4657ed91b61924a5b88d8af833af446988e12d6a12ec46e94fb2f825fb47c78edb293241fcb3e8ee711be1e2c3c682ff00a65e8478780b9228248ac8748f1f0cc61974333994120153a4e2ee96e711ad3cfe47096b5208e22ac2ee88dd1e7e4de418b837b1d26651c75990b7278204642058dbcaf2f23843ac9796a00b4a2480293f4acfb53ecb3e8edaaf8353ecbe08eda9c7b645c71e4f839e0e55927e3d4e71f8e3e0c95152f189e24bc271ec6af32cd650e39f99429b4b0dac6d2525da4ba522467e8e3d1fee630285ac8450f7a42d2ab2d56520354976ba0925d24523fcc9a4924f295a4e927f1cfe32ecd406e674934ca9a741aca69903520364c9ca878f0724b248a47f99349249e5d04a678c771fce30247f156ab8f0a13b4b5594c49e0731647818c772476543c9a68e951c96482a9a6d4891c7a61e49a68ff29e0730747814f7599d23dd2c60d229249e630274acc5911c2533c74a920aa4f749d493d520b983a482c46f4f399046207c36990469eeb522471e98791eea4d36729924f274a3fdc67e934ca18f431c4b38f38a4f749ecc6e924ea7a73c1c9e9501998b63f9a90cd21920325f32a07d40f1db95bf690396fca90f31bca10511591a6400cb0891149d6f530475b53d3a4ba4f4acd3d4d3206a4c9ca878f072de23f9c63b94cf2e824974c3c99a71ee95f36be695649c73236c46984e51c72640ca6e9486ae77235c582973aaacb5d0492e98791fe6669e729906b249d59de46d96b52cee38ec72199a6ae774d4cbd3546fa6ae3fcc7f38e532f5251bc927566991b659a44714da59b423694b9d53ff9b3a4ffacb8d22f32e2662acc4d9892abe55929d2cd1b2749493e68c93a4a9a7304ca6958799a4261e2914cd2124515086a10924ea037406c9274f179e2e492ab86d70d18c96236a9491beae0b5c1446a59b3b3666232910d22111a94f06a6093c0afc75f8c46d50df8cc6236accdd99b11c5628ec5188daa7434e8446e5155a2aa234aa77c83129dd) (ReplayFast.packedGroup 6 0x389467e9565299e31dc7f38c0926ad3bae8938a69245e3a4c59f92572bc64d1c4718b7f2e4a236cc1f8c1f27f64c9c91b943530523264a878f0711ba44aca828cfd2aca533c63b8fe718124d5ac3bce9311b2580c3de88dd2c7e1abcc09917330ee05acb4d94f5052a5ec411d823923cd389646e88e32e46665471256cdac765e14ca596cd30055416baa97852a0960fe46c96b51d26580c94490baa0cf413cb8282ff11b23a4cb0187bd11ba235c42285872a0e236c3318e6920ce31bc62c88e1224e2374b82912b209e38d4a838c1f14d22bc4af1922f1d262cfc92b8b7f246e491cc1488d911ae236c331932f108a161c73496b51606488c17f88ab2c061ef48358fd3307e09d41368f812cf63baca5e91c725823a7499b93351e4a50b435596f11db65f2c53f5067ac7e419c9a7550791b2235c2c3884511c222ac74996030f7a4a249bc88db2d6a38aca8393c10fbe2092830c8d911b6235c331932f108a161c83088ab1d26580c3de88dd10365b9c72c93e92e3a43ec3559262ae0b238474988d92c06237c94488db2d6a42ee42188ab0f7a208c40d86cd20fe42ec9e0574b9d262cfc5348af12bc64c049179257268e5c9446c88dd2bc240d4993950f1e0e5594a678c771fce4d5cba5956109ca5c14b3d50678d5e3bac83356dd96fe50b6a1696dc9c6b236474996030f7a38d4c1988db0c9617c48df98071f2a469271ac8d9114632648278e932c061ef4534922f167e495c91c88dd11aa2bc4af193471c6a238462d88db16fe61842f897252b92235c582984524465c0c82788dd1c6a238417388db1d26580c3de88d9114617c4c2294f530c2235ccc288d52e4610c41f683e91bda4fdc029964505fe6224ba388dd05ce3a4cb0187bd255a07a48a099b125a15d1ec01904322e654ac35795ab1e124b44ba39800a7ef3a4cb0188df11ba1ef471a952511a95c0ec2891f7333621ec43b93cb2e06628c3338a7f27ee17c43de9011325a1f9cbf853f791be50d4895805305fe468cac993f719fa650cc9d8ed720b666ccb9d8c6f29a542ee2c290baaa4b5494c6f4e3591b23a4cb01870310fe38d446d504f91a6413c46d84e511b219943258f14ade348bc59f9257240e4d1cb928c992a5e5e9cb78504fa09e555c46d4fab91be59349448edaa09f23748278fab19fa4fb4470840f11a664f427388d92ab60a1cc98911511b60b14332927b3136600a9f6c8d3327a59dc46c593da09e235446988d9099a22ac7d58cfd1d262374aad993d209e234c46c84cd11563eac67e8e932c061ef446d866509ca5a24b5a915927da4814c8c8f0b25ee55cca27854325821a9435587f1211e3a7476d8e59104a46c441693ef319641529f6c8d5209e556c7498b3f14d2234c9e28a7d15e24efcaf2922f24ae481c9a388db27da4d4cc259239247a50d47d58cfd0792592c8938c6f183e326446e912b2c0641acc018da91dd64f5c5bf92212f9e3c5c76f8b052e765bc4a978c59081e520414382e7011207d49d09865022e4ab4b8394a8a7db2364b5a88d309ca19944558fab19fa3a4cb0187bd11ba235c42293ed2f964c5488494ed1fa609d47c08eeb2582471cbef9334b27b2384207828711b61994272927b079264f4902991922a6151cba88f5b2dfe02243f9946905621d2ac9ecfab19fa0f2446e88e105ce0a1ca408e93081e556cb9188d311b213344559803327a5dc4b7f80891bda3794a0e8dd508623c242c397072ace43a40289196adff022420794532dfe06f4ba4552fa7f64c9ca878f071fce31dca67952f30f23fcc5a992a51ca53b7e46c88d30cca133427291592d1222ac74996030f7a4fb496093350d5e1a948b88edf2212454ccae92f92a961d04c658ef7270d53b646c88d7108a5f2cb5a84e50cca3a4cb01920525ee513ca7697df8d565f7ab25c8d91d26580ca2c88da9def189c77b555b91a6236426688ab1d26580c3de88431e6a1ab43d1874b11b61994272968931a6556cb2591590dca150c3b19614a09f234c46f87a30d5a236474996031e6a133445588dd29b24d9c3a588e10516236c1739975209e3d1a85cce932c0620bc46c87bd11b63dec85c8e41281941c66d890712cf53eae46c88d332123eaa765c66511561ef446b8ecb262a3e6423f903d1d6d650e4558c85328663d27d5cfab11b6555e47188d311b2133474996030cca1394b4491f722b221dcc9d95569f57610c46a88dd05ce0a1c7d588df292a610c46e8fab11be44ac7498b3f14d2234c9e28a7d15e24efcaf2922f24ae481c9a388d53262236c93d93533096307c9c58b7f24425f3c8b0978718de406491c923d286a521c46c91272cee3264a878f072aca533c0fa8c772e1a4544b9d9738a6175e1c80c94872a1e3c1cab294cf2e0a4c2a8a8c43111ba3a4cb9182e7081e5ba48a8538b91aa610cc9888db1f56237446f828705ce525493d88d309ca2364332828711ba3a4cb9182e7081e133445596030f7a59dc16f920505fa4bdc9c591532ac61a9476f857f28a65edcc4495bb26fd49ee46c88d30cca133427291592d1222ac74996030f7a235c42297cb24f65c746f186ab266964c646998a311b13eaec218e9311a6236426688ab2c063cd435687a31f56236ccba828711ba0b9c3a5904f1e8d3eae46c94d911a5610e46988e111b2610c63794d9183e59dc46e88d511c2))))) (q (q (q (ReplayFast.packedGroup 6 0x50b49fd93272a1e3c1cab294cf18ee3f9c6049356aeab31bc749998b11ba38d45bf8a69245e2cfc92b8af12bc64d1cb9292371d96235447091272c06236446d966321720bfc62c912b193254e47d1975519fa42f460f943530ee60a45829223285a669c7bb8b53314142f674988d92d6a580c3de96f52ca21f84a0659139036644ca4e598b9d26580c46c88e111b61ef446b88450cc64cb498a88ab2d6a662c7bd90bd1cb23adc7c78e9f22a1662e46c88ab11c238d477688d7108a236c331932d20d242e42c38ecb1cd229a49178e93167e495ccc593471606580cb3182ff18b2237489595391f461ef4835923915e2488c792984b247a31bca838c1f286a60a45bf942d1b863a4c59f8a69331638d47d18b0315e2488c765950716fe50b462c88e11dda235c42288d911b6198c996906918de48bc92b93471e4a612c91c923d286a60a460f8f99115642e42c38e692c06598c17f88dd225654e48358fd304ea471c72690d52de229fca9e903d2e41370e6e195992ba658fcaa690d50d5e5bc47e88a7f04ea664ca9e96891de653046f199629d97236446988db09ca1994765864b1e293b2e46c8e351dda42e447088d311b6646463791271d963a4cb019663236a307c534922f167e495c9e28a7d240e4d1c62c88dd225654e47d1906b11aa2bc4c2195e5277e2dfc67e99b3309648dcbc48e35023a0f2446c88d30cca139476f938521224424b93835922e15e26a968b0530525bc2c8cd20532325e24a274ecb91b2234c46d866511c23a4cb0188d7108a4cb4b5a8ecb1c6a42e44698a7d11c246d460f88db11ae2c0c8b288d90cca21149968a69245e3a4c59f9257278a481c9a392391f463c94c25923d286a3bb483496032cc6316446e912b2a7241ac578904127f6672c6378b7f2de146d646994d911b142e671a88d91d26580c3de88dd11be5e3442188db217246d4b8c8dbf11aa58ecc1f94092ca2202c0fa98832ee9502646e8daf1b5650228dac8db11c260fc46f575591ba5d54a7a82e52f0a047487797232c7604446d78db325360b5492491412542402420d835706ce0dac8c991b50362090411b8ef4a173237c46990b91c6a3bb446c88db11be4554b2d8c1d1d26580c6048a69245e2cfc91c925711a64f1453e9207268e48fc92384e5193254e47d18dab20d62bc4af293bf16fe50b4c2597cf26ae5e1ca43991d18de53647f4997518b62c14c66952e9c6b236471a94c91c6a2364749960311b66244827953130da2374749906711aa236446d998526a658ec17382871bda3e04c998edd076251ca6f6c0891bda3ed4b83535398de2374a98912b1c6a236cc1f8c1f14d248bc7498b3f24ae2bc4af193472472580c46c8c09247e491cbd7904f09e60bfc893986d00a623549a990670f7a652c1738b7f2cee4ecc67e958b2e4a29fc6d68b052bc25ce49118f17285a4d5cbc3970d264e3d4463b8f072aca3d840fa83b11b924e9c5a9967b242954c67498e352c061ef4c9588deb0db236c46c88d71c6a13cc74996030f7a4eca833ce3520ce532446c542d9e4a50b2833c8dd209e38d4833912b11b623849dd8c1f14d248bc7498b3f24ae2bc4af193472472580c46c8c09247e491c27982ff0dfe449c46a986d26a6014cbd7953118b21ef45bf967727665c9458295e1244640d4792942d33964d5c7f397a9329633f46378c772fa63c1cab28f6124ea46646d6983103e25ec26d6cb0514fe2bc446a8b3f2e7636b4cd0594bac76652cbaa97072d9961b671a88db11c21e1446c8e932c061ef446b986d3252198ca4d86d1265e5ad437f952127823a743f3967ea0cf238446f93bb11b538d682788d91d26580c46e8e3511c6419ca9282e7050e236c7d797e311be0bfcc4a552598de2dfc74996030f7a419c41788d9209e38d447195252e0a236c7bd88e12d6a503460f864b224e014c17f88dd2256316464c8a69245e2cfc92b9585216a653cbf199092e124d1c91b98751e1e29fc821983118125c9492382731f025784c14967b297a629c81a97772c464c9cab096112a1e4d5c7838fe718ee533cab28cfd304a665420591e4ae0b238483388d7108a3a4cb0187bd217a236445588db1ef65ad4331932f262a396475b8f8f0d564546c0a95bcaa4b2384749960320ce20bc46c87bd11be236c7bd96b52819419e6048c6f209e38d447188dd20ce236c46c8a69245e3a4c59f925715e2578c9a38b7f2e4a549460f88d522a24d4cb91971908625c1417f917931122c149118f252dba5f3c91b943519fa0b9c1439895225632649ab930b18ee5c348cc88dd076207d417388e32e462cfc53492ad2e262d4c86c9508b1133a4c20788d92c061ef446e96e92c7e62247b3552591ba3a4c71a88e311aa236cb0187bd307e54928bcc28705ce5e148bc5151ae0a413c71a88e311ba419cb8c88d511b2235c73a915103de4182b82ce931c6a238c46e88db11aa580c3de88df307e5492833ca69245e3a4c59f925715e2578c9a3904f11aa38d4471906716fe5c9491b88e111b64d4cb82805318de0bfc46e912b224e316464c983f183e50d4c148eeb11c23a4c82788d51c6a238c83388db307e5c1417f88dd11b222acb0185872dd24d8496089512d9a1f84caf52c191b2161c4718e932c062374a8287e132bd3bae58292231e4a5b749fd93272a1e3c1c77589510862) (ReplayFast.packedGroup 6 0xa2c43d88772b0a29fc85d9347246e52749e588df2e4a1974333912b05fe014c8d194352b8e540c46a8af13276564c9118ed719fa50b486b905b2e7631bca6957afa172238c46c986111ad555e85c955711b53bb685c88d911c258b446d50b99d2638d446c96030f7a237485c8eed11b613cca6493b311aa235c08897af2cee06640cb992b115661ac09e90e92cba52041d88fc729ce38f2c35ce932c061ef446c84f32766532446e8daf1b66235c46a929b022261ac8c7592b9d26580c3de992b11bd59de85c88db1d2638d477696030f7a236427993b32992235408888d7081e2374b3b813d211237f4a9d80851c0a43a40f49774acef237474988d91c6a42e446d84f32c061ef49d994c911aa235c6d78db325360444844918eaf5f236446d90b909e6234c33297af2c223c42bd7ce3521723bb446d88d929923a4cb0187bd09e64ecc46a88d711a65ebc20788dd0f361334b3b8cfd290254cc871567794d248bc7498b3f24ae56149a38b7f2e4a3e8cb0187bd11b213cc9d98b0529922bc4911942d11a63024b3b8c5b24d64f1453e97a71fc639947478dab319a48dca9699cb2cc65ebcc898c1f2e7249dc8698f0711ba44aca9c8b53243154ce8748085211237f2bd7ce932c061ef4c9588de9ddb42e471a8fa31dda236474996030f7a29a49178b3f24ae23744708c5911b613ccbd79585268e54cc5788b7f276648dcb928b05244650b4a968f0511be307c89593fb2cee449cce58c0926ae3f9cbd48c6f18ee5f4c78395651d26580c46d90b911b238d4776953311aa04446d78db31d96481c94d8f0511be13cc17f80530f7a23749d9811d2b2661cc7e981d703aa0d641389193036e4d64aa083b5085a4722ab2ccfd2aca3d8493a8b5321c93c1674996030f7a64aaa99c4f311c21e1446c8e932c061ef4417864b1ef661c4ca791332a663c14a9090750da22104a6284b32d56530c75f8f8b0cba632a903c4f311b23a4cb0187bd2766235a765c8e121722364b3b88d2a1733a4c71a88d92c061ef446e90b91d960a1c90391a305fe5c6478780bb01724adc21897e311aa044473a805322f24ab40fa83b129ce3d54c8b83832cb207549de8fd120861abcce156599d96237414390b9240e468cb2c88d91e1e5f8c46a8e351cea014ccac914103d23a4c8bc88ab022202e405d96030f7a0ec4a7399172642659a956c8dd21723b2c74992072e3238d446c828723463c3cbf188d51cea45e46d78db32536044421882ff256e0b9cb0187bd2cda5944784880b23264d640fa92acacb3237474990b91d962364143920723463c3cb8c97e311aa39d48bc843105fe4adc20796030f7a5964b74963f21121abc88391729ceb236445588dd21723b2c46d8287240e468c78797192fc6235421882ff256e3a4c20796030f7a235c73a88450b0e198cb7499292dce39a484493e9220e3f4a903c8dd21723b2c46d8b7f1d2644ac64c8e351f462364534922f167e495c4698a7d278a13943329207268e48dcb9288ab099a5a248ac966318de63bcc84942d11aa2bc4a969913183e5f3c8b0978728424064a878f07251a2c14b9d969111b2237485c8ecb11a6642446a8e351b5e5b5ab48ccfd2aca5a4446c990915e2598c9e291272e195a4662d8fe72e725a42946ce9302222364b0187bd0b0e5ba4b87928d21124fbca9d862f23a55c3660f88dd22563a4ca9c8fa3167e29a460497392e1a39947c194cf16a649e2c89c8d911a6199474996030f7a210cc89566389ca647446c4ecb91ba42e48958c991d2638d4a9c8eed11b2580c3de8a69245e2cfc92b88e118b23b2c17f88db2cc6662c02991272d6a578c4178f7b281a307c6049585216a58bcb848b7f2fc664249a39043246e5c9478793f51ce629fc13a92472bc25e8434890352ef2672c8e3979f2eee55849ab8fe72f5254147498e352a7248e45bf88d92bc6236cc848a7f2c0642d45348b3f11c23bb485c88dd1d960bfccc580530f7a20bcb5a8f7b281a5c2482182752c5e5f8c7398f0f2f424fd43489779238e5e7cbbb9561224e44ac60f9585245e495c91b924718b230249a397252bc240d4ce58b0508622544b318fa320d638946378aef2de1541667e8f83299e31bc63b5239a172238446d88d92d6a578c74996031ef630243de882f281a307c893966318b223748958c991c6a41ac534922f167e495c91c8c6f2a0a33f48778b0532e24d1c91f9247305266549178b3f24ae65c49a38b7f2e496656af09035264e5d04a678c771fce4d5c5bf8a6932e254e459f956116a64c02877ce932c0620bc3de970eaa0b3a4cb0187bd2bc620bc46d88e111b25ad47bd940d0c9622ac76590b93316014cb3182ff1c6a3bb446e83c92a0a61cc877811d1fa66654c09835906d609c413a9009052a4f248e393df1cd6425473391911e1e04640ea82d9232606dcaa055e391b6238446c91271d9642e4cc580531d26580cb3182ff18b223748958c991c6a3e8c534922f167e495c46a8af12bc62dfc9a392372e4a31bcbaa8951086260fc60f9435305242f462c88e1224e31bc749998b11ba38d45bf8a69245e2cfc92b8af12bc64d1cb92923711b65d54c1f94353052307c218895111aa5c8c46c8ecb2172014cb01966305fe44ac64c8db32dd23024ba588d511ba6654b3292d2ae9733f45a9974aa17b2c14712922319fa)) (q (ReplayFast.packedGroup 6 0x59c446b88db2c822364331932eac835ef4b0187bd2ce2235cb2088db108a538414388e105220a54bc697d505fe453474988dd04422364455963f0b0e3d8c331959d0d5e5a64b368e69305a5e847e8966f07220e2c1cb96cf1e1e450411d810923565f8c6fa54e1af7a59c4bc697d505fe453446b8e9311ba088446d960329c223843de884511b222acb1f85870cc61abcb77932f1cd239348b88fd129ea08dcb674e4d91c21bfc3c297bd2c06392c7269698a9c35ef4b38978d1d26237411097d511ae580c17394e1017602e483b91db317e22b40f4932111b2161c42295aaafab59c446b88db11a6211446c92ef2a9a5f52b36d7bd2c065844c7958b3863a381a8a6d7bd2ce2580c46b97ad11b159c646d97bd2c0659c48a698b32cda516446c58b39d26237411088df1c260bfcc1b92873166514446a8331066658ecb8391411db23e7cbda970b25365a6ab36d67111b62364b5a88ab2f7a580c3de8e9311ba08843568843251259b4b7a965125be594c78493f51dc25394ca884b720de235409f99a31f3e0c7487a9816a0df5ef4b01864b105e11b4a5c906f0a3d4536b3888db1d2623748a688df063a4a1a8a6d67111b6236446987a309ca5ef4b0188ab2d6a4534c69915509024b24b3596730dba471ab38ce9311ba088446d88e105ce0a1cbcc9671295e628c46e8e9311c252bcbde9603050e0b9c1108f6911aa58ec84288d8b147237ca7080bb017241dca0b88d529922362b38d67111a6628c46c567191c2103c14388dd05ce3a4cb3888db11c25e6414388dd05ce3a4c11094af11b2532446a963b210959c61d281f5063a583cb3891cb1e8e23640d0819f201a0d2495792bd2815421646e88d52f7a23842078ded1d260eac95e9089210a503a806d90911a55e6674988dd1e1e13ccbcc57bdaf7a238480688db1d7a547486088df2f7a238446b90051e7e2362a8ecebd1f2a3a4ca8e8fd9064e2374cd28f5720123694c0b551daf7a2384749843511b6238c450951c9fb35ef4470900d1d7a430446f88db09d63f64b4e88d89fb33af446d84ef09d6430446f86ad1fb2411c421986f240a471483f96f511b161be749831d30de237479d97bd11c23af478782212182237cc3482d92ba20a441499921250a090c85b985b30093cee75e88d309ca236abdecebd1e1e61bc74988dd05ce5ef447188a11e7656fc469916f074a0c540fa91bf086610bc46d84eb09de17a4a8e8fad2aaa61148b698e11bce63acafc91fb1f8a04641ad8351260e38fc46b804503aa063c8c851bfab7e234cbde91bf11b556fe75e84e511b53cee46e8f3b1d265ef447188a11d7a3c3c11090c111be236c27584ef0bd23eb4adf8f8531c25714ac39555293e509490288d71fb246bc860884311bd46be46e916f03ea0b9c6f38e93074a088486088df0d5a46bc84595fd07320e3cbfa90ac9f0b3af4bde88e30bd22374c378e931e1e3e141459098a2df236cbde88e311423af4787986f1d2623748b798b12aa53cee75e88d309ca236abdecebd1e1e61bc74988dd086a5e6275ecebd11b546fec3788dd05ce238c2f48e93044253d414590989d7b3af447185e90c9246fa75ec8d91d7a235c32497bc9d7b236475e90c111be210c46e8e9330de3cec91988d52e7e238421a82210d5a4bfc2ee8fbd20fe4dec99291c528f24814a748ee720553af64698ebd11b13cee79d90c111be3a4c46e986f044210d442183a5063a3f64b9f88e10d5a04fcca6992121ea4a1485b964d2c762364455993f0d9a3c34a9b846d238a48149248ed9021a461c0af968cac9b3f64b2688d29e77430446f8e9311ba61bc110843510860c747ec973f11c21ab446a88d925fe3cec7de907f238a51e490294e91dce42dc81595a8ac9b430446f88432c9a611ab9fce9311ba61bca5788d31d7a2362b26c6492182237cb2686c72e7d61bec37903f11b14c9646d8649264a4702c37c8d711b643047ec986ea183236c860951911b1430674990c1086a237446b97d92d5e237474990c1295e234cb1488d8afb3238418e9286ad5f5abc86084351d255abeb5788dd1d26430418e941711ae5f6446c56af91aa13cc74996af11c212ec3c286ff25e260dca7788d7108a45acaea91492b62197ca5087cd0f225fec79356af89e6235432496af2d96583c74950c191b6238c8608f7f11a5430686088e30bd2192445088dd0f965b1cac395032345430647190c111c156f63de95bca073236c84188d72a322362b4bc8df20fe5a5abe8c4352fa137866f09038ac4b2374177803d042e5892901d2050f2e480a740ce811f8550e6204943928fe539ab49c7972d255eae071803904e65eaa898d4f12b393e5e7cb91309b97173c8e7523b98b249ac9ab8c5911c24c9c91d8dcb20d15f5e469879f2fad393e6dc90a11f593cee7ec98d2a01b238c3e5900d2b7d3cfe46b8587108a38ac331932d1e7e3cea95dd07f257536c66d88e4f20e253da87ace9321ea2372978c78525e15eee74988dd11aa04fca0b97bb32214aa6ab092a9285959be46b858711ba3a4c46f82192cde5bba930d2610ff23c24aa44e939d26580c46e90b90f7a394285cc8d91d26580c85c8e353122236a71ac8d92172238c4518e351f463a4cb0187bd14d248bc59f925711ba326477695572f5e236c5bf98612c5a519c8fb85f12cc64694ccd8b0518b6) (ReplayFast.packedGroup 6 0x66f41d39639022e57d421a98bf26963b64b8381fb334650f48968ff5236d3c8e21a83a7063a0e84a9581170816071446b8f23276a589c2e791e1239e442478496bf33463b62801d4db11b210d4a2188d72c22400c8dd997f11b217b421a944311ae5374a31954d31e22372a6ed1bb263a49b447088d92886235ca6e94a0a007237cbd6900327762382cbfc77711ba414e98e9391086a510c46b981f20a61ef4cbf4dbb9b76668a8ddc8d92886235c469879b213a46ec73f94c0a377234ca2191fd11ad536e46c944311ae198c6f456bf828602dc9c6582191ae6084b5f514784422372a21d31d2106071409f944311c6451c08b83a708160c74c5c948f337a237c3cb94db23763e7ccdc93d2a377510c47198b911be1e5ca6d831d263a10d48eb9816a9b7236498e823529b646ec958514791b24c748a3877d3206510c4719083228e1bfc470840f263a0bac38c88d9038a04fca6d88dd04420eac01e8ded29924b72c81d9030a2652da8a3d44311c6451c91988dca28f23648a388d30f363c6488484f32886238c21a931d2106071446e92e304420eac177803d0f7a4ae478d88d911a61e6c78c84cd0cca22ac97288432d0e66ac24094c13192475278dc8df1e360cc419998e720ee5c1c973808123fe53240648ddd1f01451e46c931d038a02c446e82ef007a567ca649146b10b6214c09544391b217c4452944311a63a3c3cd86651d01510e46e931d05de00f446c85f1038a02c4acf914709e641428a3c1c5027e23748a381112885451e46e998d228d4c7646d96032676624446c533b886a52e2cdec3a7022e66f499d5893905e624ac42c3c3310956ae38a88e29d03236438a84cd1d0165e646c8e4332f1553e3ab87951f715cde17787a32e6e553ac08c8d311b2133484e9810afcb236446b85871156236c42297cb2fca56aa979c31d045a4bcc46d597f905e65faa78c8d731565f8442594f12d2537fe6ff81151b794dae46b884b26d653c498e4e459c8a5542a58c8e3114a6142ca9d95311c5496e9a3925ab2a72294ca9505391aa0eac8294db39b66235c33185f1293954a6a9494b09b6717c445290831b663a4c04584152bda54ac3e58dfd2b0e42a4c5588dcabdb17c4af690831b666474c468f951e556476c8e88d300a657b48418db31fba17c420a8e93011637ec6f991911e3e36bc6fb4dfd8f96420c7ca988d1bfa66bc40d4f2b8a02140c79588dd1d2617c445294b29bef237474985f1114a37a4a594df39be637daa59d587215262aa7eec1150be23a4c84186631fba022c45294b3250266b479593dd034a06e48ec85810b6a5d8440d4daf8fae1f64a318f109bef420c6fb84150349420e84197bc9b670f0caf6991d11a6014c2f88db31b5e60bcc8e88d300a6022c8b4840f1f2a5d7a8b4c08b2bda647446985f1114a45a482c84190e2a458ac17c8dd2c0660bc20a9849086a4bb446a97bb07560664a159364a5db13cc9769427219d416602985f1284e41643318f10aebf17c4a1390590cc63c4282cd88d20b145a6af68715114a17c4af685010a063cac8b455edb23a234c17f95ed1e1e5d7c116901d086a527c2f8991d11a65d7c17f95ed1e1e08b480e8435317a1c7c84c549f91ba580ca4f9412aebf647474995ed1e1e234c46e82ff2c1a5d7c38f9466abdb647446982ff2bda3a4c05888dd2c1a5d7c38f9466abdb2374c8e88d3295e0bfc11683c300a617c445295ed0be24afcb019413293e5d8ca2a9853219e2354b0d818107564612af6d4af045a0bfc058928f2bda527c7319845241a04243e89406b23b1394c8e4dfb9bf63802c3dc8dd181244acc3d92469fbb54a47ee54b391b6198c7884e85ae4a3074af08e85206a52cc79256799b6636bcb3c8e36a53323840f692989c0338040d2589391aa071483198932539479e058959ea73323541d393989f2f23540e288dd007a0eac829918d1f2e479ac2cc40b30b13e0646e88d522f63e04088918d20e606ba6ffcdff33913d367a6928311ad580ebde96029c3757d470d997ca107420c46d54b9a972590446b986111b15906a5c88db1f2a590474988dd24662354bf188d8a9733a4cb2088dd0442236cbde960329722114bcc88e127ea0a54148829328f65e341de971f11aa4f7c32596c311b222ac2c386632b3a4dbc884982d302a56f29fad79911c252e442288dd11b63a4c1109641064e5ef4804836706da0dac46c85870cc64fd491999a32f1a4c548e791091fd2236c71c93bb05fe45c27f4cfe905fe53d4b1b951104d53fa646c85871d26237411088d31fd240548b88e9132314fd6bde8e9311b2198c42288dd2c061ef446a93f511be58d4b36985ca8f72374cd28e92aa2308dca8853f5af7a580c46c8f7b246a4a2483f8eb727ea51eabccce932c820c9c46e8221050e400cbcc9009033223541b3836b256663b2bccc8db0c9652e4b20979920065844c6388d8a9733a4cb2088dd11ae6694bde96031d26590419388dd0442235c91988d5105e236c32587bd201222b446c94c91ef652e474988dd0c965e64a57900311a619948a754b991c258d4a5c96b511be3eac356907f10864a2496f8f3511a64fd476d94f508da4f84a3c93731cf647a4abd92d71d32200476397bd2c06471c76086f90db63ad4c6588ef0c125352b20d7bd2c0659043df88db2ce2235c4228fecac83))) (q (q (ReplayFast.packedGroup 6 0x40c41b9990f295606cc0e593e6a4b34964c3c924f26934d247f94f9785963e5c14894b9032e4b9a7cbd01728ce236ab96d72d11b557be0cb8f9ea02f0a549094fbb91563eea6cecd9d0fa2236c80b87071b3a088417794432bde234c3328f9731ce5afc991910926293e5e3e88f9730a1405e470828705163e5cc284d9d9b3a0eac80b87071b3a505c46b90df007a0eac11081c5022e3dac1488f9f0526573cc1e946b2a56668a7b5c22105de510caf788d31156505c46b88db1f9e3dac88b501791c24d7480b960f05163e1c898810d21fe458a6ced44305de08846ce8da12d7e02dcc1e825d05b13dae7b598509e272c1446b9083167e3c4a81cd0392f794d269a48dcb1ca562ce6e588e3086a62ca945cdcb25153cd66e598b29c1b383447158c5b18a238a6d9cdb311c564e66e59938abaf229447157419b965d02c3ccdcb30f13c0e6e58f02a69b372c9a64f759b963dd2c30d86111c549166e59244a7974f2c47158bf9b9662fa7b4c70311c547be8f788e2b02f372cc0b56a59b965a92b27d64f11c559966e59664abb7372caed560f9b96583a7b5cf6b11c5545e6e59516a3b7372c8ed50ffa1fe238a804cdcb2011409e6e59026a3cb372c8f24f97914a238a898c5e311c5567e2fd88e2a5eb1efc471515b9b96456a6f4c5f911c54a2e46c88e3086a236c9458de91b46071401e88df05de4bd446980b1295e5f84acf88e12b9e44c47cb52f591c610d4a6c936711c20a5497a8d9f20ed4a2e46c88d511be238c21a82212262238494592f5050e3da419883332bad44c635688e3086a41f446d822105de41b4a6c95b71b46234c05897e105b20a5489882951156210c356928f20ee3e7c772907f263e3cd420583a5334a043cb2f8344a2633fec89858b3b166238a898c8d710a222ac898575da7fa495c46c934726ce5d7283ec7a320fa480aae6d5cd22473f9cb7058c58e6263148914e0d9b9658b446c507ba0f6580a6e5c8dd11b6372c2f888d89b97372c74988db1c1a4f6c7ca90509c1b235cc3088d8adc331bc89396e09db36164bc28ed8aaef234cabb88d89b97372c70688d311b2236c33285f11e21372e7ca88da9c1b4cec7068dcb11b651c4470983731722352a38d26d1c1b383446e59c7a106102cce3810f28e1383699d8e0d0162372c21a928f1b465f8483b8f2d07e65744cd288df10861f2c7a08f092d89383646f87970e2a236446d85f1114a3e547068e4f0d5a42847d98db9288a421c76d85852886235478893310cba1b243c0979b107a3b3a6e5cdcb11b53aae46984ff1d55372e46b88d90cc617c47ca8f10a6b702d49ad4d9f9b3e368411a95d6a8eb40e4bde4da3a67636746d180b51e5950fea1f88d2b347235ccd194751e12372ac9cc8e311c264e497a506d91b2510ca6488d49d5723644698e891d5556762e585c72b3950fe071943eaec713cc46d544391b637a66f488e32886235cbb188d30cd241b42f888d89bd3510c46b976311a619a427f8de9263a237cbeb84c91096235c46f84850f3e19a427f90b32a1658147418f10a63b4c7481c81c52886235cbb188d30cd2451cafa840b022e41b4b089493225a58928a3d31d2072071421a976311a6451ca2183a708160c747549611267e4e7c98e961126ba3bf29cfd15b2b9e4e7cbf24efd9dfa23849e3931d0f0a642a754d44311ae5d8c8fe88d2aec737a47e69147263a02c4bb188e3086a071475498d511b13aa647082eb050e3aa4207808b26b65ca4a8b993911b95ca60a180312e524e32c6ad76311c663546f48973098a510c46b8663263a0a4470d998d0832451c2c396ef22124c52b77d6bf1f3e639cb8399a3108a47941b687bd2ddd6356bb188e3063a5d8c471998d086a6354a2188d711b2198c2798f109c376634bb188e3086a510c46b831d1c36573cc6a88d90cc6527270dd31d2ec6238c81c831d1c36451c21a9443074e045cafa998d083207149e38de90742381c15f82911b8e4514ac8598da63a5d8c4719039038a10d49e38de9228e510ccc695f5074e0c7408b8f43263a5d8c471903930b2475c96c4f438742381c15f82911b8e4514ccb88dca28b40e4c2c88d7032e23648a28f430cc625cc9b588de9c0f235c8048e07115a0d2c46c96110cc666b494090471d59663698e976311c6071421a80b1278e510c46b88dd331a0eac177803d25c63e44bd6931d2ec6238c27993b711be1b24a5057adaf5a4e44be8981f2b9e36eabd6c8df2f5a2362a50c8df0f2e52829dbc4352fa2573cc7852e3a63a2374971803d276d371e0e280b1006e371c0ae8dc130a9371e0e295d51b8d5d8ea2188d711b217c4bb153c78e2a4f1cb08871911c610d437f901311c14f1ea2188d711b2198c9e34de99bd2238ca218fd711ad4ede9db80c89bd3510c46b88d90cc637a4a6d931d2072616496c8ee7063a573ca2188d711b2198c21a8e07201258444568f112fba4472a6dd44311ae2364331931d2072071421a914729b63c8c46c944311ae46ec80188dd20a64c7481c81c501620bbc01e959f0756510c46b8663086a451c143808b28623aa42799991019240dccb780d1019e4634be283272d7e47fcab78f90a0a72384829843531e24eec46f5053af5a237cb8d90529e470e9cc2c831d07423c8cb1c8291337a53249cd5639863a102c21a915b2c223faacdec31d0816) (ReplayFast.packedGroup 6 0x237c46c98ab2e2a20bcc4987bd2a4244ccca785010e1a17bc42094852e2a2364a9085013035521646980531156132ca428fb90e561d5c3ad872f2b4a45d4c0c863e9f733ee4c1695eab1275d0c10b88deae2b4f6c749552baa565d0c46f88d923ae3a4c17782172e2a235c3de994f11aa208c749803d20c6624cb75917aaa4320bc7bd952130e15d0e4219742a3af475c46a88d92992456c7068e9311a6420446f960d11b942068eb88d511b2420481088d6a1033a4c8ad88d3016238348eb88d511b2102c04380e13156210c74d86ad11562374604960d05de4204a5b9283062e3d34b4b82ef11a602c4902966704460874ce35697ab6e5a5cb5487cf0b0a43ac400837b2fe54a0e74982ef11a6583405886ad27fa235494198ab1e025a5c90296672932088c10e975d338f5c1cce35697b15656dcb4b596d862e02dc7cb91f3302d372e45696a2a2b723648eb990911a947fe20591ff22b6372c191996ca3af475c46991e711b9475ec5591d708322364a8d840b23ad546ea7f951aa3af3a4c46e82ef1d2640e40e2808711ba00f48eb8117285e500446c961101921994a5d864b1be1479e749803d038a0bbc8f34e0d9c1a62aa9fec8d931564ff4b1688daa5df0bfc97788d2a7fb237446d884527fa237c91a8e431e72234cc55947521123a4cb8a971b10365c4482392812c225824bd5999729922352b04d6093155390e9fe88df1d26583446988db1c86198c27d8f150a2666da785cf0b32d23e5c88d4e43a7fa237c749960d11a60bbc46d8663246a2114c5590471036390c76d8e9f31fa3c3c78a92351c863b6c7738e9331564ff446f82ef2c1a234c46d8845208e206c74f98fd25ce3a8cb878ed30cc6161c42298ab302a513cc8f88ab2d1255343ca903d10021d6c76297b92b4a5e1446a58fd842e63f44a898fb05b9390e721971ca1134224a9485032a893ce646d88451e72198c2c38e9323fa4eccaa285ed0f9a569cb6f93daa767236c27f93b2adbf3b6cb6f9392a46b48d446d53fd9d264ff499793db11b94cbe46d8663265e38ac45598ab27fa23542c38845246a411cb4e937911ba63cca6092890e0250dc9429266b1e763ccb808813062e102c08b8dbca7fb4ff446e86c71d26424c3669499335a236c2c388453156536445586ad11a602c4b3395b7208e4f0475b965326f2046472453fda7fa236acd6c6c9335a236c3318fff259e62743e68f15298e1694b4a59ad9d2623540e286c911b666b47ff92cf313a411ccb590632d2a045c89a596b8d92211440d87cf11b666b4715996aae2b5c6cb8a57ab8f2e1e6c90280472f5609cc0718ee9042e02c47e8904311b23cdca1f93410d5e54ac4558f1f1f9a4e5c70458ab91b63a4cc5588d92832484ca3358abb1562372941d0832506235aa0cd41911b9387646e88e103de3874c9954f9a9f256aca5888d8a7ff10d499d93ff2a2d47fe8ff933aaa2f10d499d8287081e367ca8b51ff816a47faaf7d33b20da10d446e822105de368caf788d326ce0b5c05b90773272536446c57b3af664aa29b3d06d2bde234c80b936711b157be21a933b251e5f84b0695ef25153b66b0190832c763c8476c52f3886a4bca9a4d34930f248a2a1cd4392c054d369a6925c9bff37fcb014e3b9c7665e2af3d5e7201e238a863d0c711ad534678794d09d4f3a9ca7c528ba5164cea9add35b267549b6936933aa833506499d4dcb864a372c953533ba6763a4a810d3fd0d8e1b34b8e53fda7fa4084b8e53fd90961f3440d575da9b229fc5778b052f66235c637828718b2449c5bf9017167e5d74b9293fd24ae3d9491b93f93052210cb0188d30d5a605445588db12a233a47cb8cfd11aa2d4c98092a924d64c9c92a8f752a1e535c64c4f759eea581c92c8d0f204a5604b2f95b301c24f5c98f96f322723ddc7e68fe328b63264b704f4d91aa580c7a68b53062e235446d8b7f202e2bbc59f975d2e4a4ff49b38a7f1eca3dcc91b88d3224e0a1c62c8c6f12a2580c67488dd181247449fc9829331e192c46d598fa96e627464c998f29be3a14bd98b0509de5622742cc1d2602449c62c8c6f19d24aa47429357264e3c0ca878db122463dd27cbcf970522236c7e792912e5a580a948cf970522236c7e7828511c2405c9484f979f2e0a1c80b946711b53e5e7cb901728ce236a7cbc8e11f2e0b2c78799c5056a0b246eb82bd202e236ca5c80b1016e4b9c4698ee526ce647c46f88dd254241dc6ce928711aa553c91252a191ba52e405888d326ce237c470991f1156236c33292e71dca02dc5bf8f0f2542234c9b388df2abe43a481c81c511ba00f4a7383b12c864ed4966990f221e373aaafca7d2abe40e459f925718de3164470912711a64d9c60f88df30f660a446e912b1812647c46a8aef1eca4d1cb9295e1206a4c9c92996e11fce4d5c5a993012ac24aa4a3b97b31c8a2c12950c8d7244a161c422954d0f9a1aac400932f254252348185253aa1e494c46e8f7520d65d0467e92a12d4a4912912c8d7244a161c422976f2981553e46d936711be4a1c266954f323e22ac3558fbb207a60543d3875b304252da912c66511ae48942c388452f96473c9978edb1d224802922d039021e102c9229065083a5d4c0d380bd259a4d641d695acaea702fc0e181cb2ea540c681c96a52972043c20592451b9a36f4832841d20f2)) (q (ReplayFast.packedGroup 6 0x23649e5839f2c064bd47d4995311ba0884c4292611c1a3a4ca7c966911a60e7c46d88d91f9e580c97a8fa907265b9446e822120f6238417395871c3a50cc04498c2a4c31f8c93051a591b6580c97a91a51f9e3decc0454f9a9f22374749966911a6383446b907b11c20b9c11088d50756510cb1d94f51f0e54fc1959612aa7f235474988dd0442510ca9f88df108659a446988db2c064bd47d4907b11c20b9ca7a921331ae593c3ee91ef213153e6749966911a62374110907b11c20b9ca7c94f524264264c4888df11b637a4acf960310864aeaa7cd4f911b56246c4888d8aa7f2364c48d66911a60bfc74988db20f6238446e82212c066244a9f4e0db0c22362b34d66911b14a2e9458e0c9f534a2c7d454f9a51653e27cbd28b29f141ee945907ab18b4a2cc624db3a51636caca9d28b32a5575e94595d6a5774a2c95d88e2a1334a2c84c520da5164832b16d28b2c5954569459514a34b4a2c8d25467a516519ac30d28b30c162469459890a7974a2c9e558d7a516635a7b4d28b1ed147be94591eea3ef4a2c8fb564fa516593aac3d28b2b0d484e94592129f9f4a2c7e7559fa516567aa7fd28b29fd4bd694592f49bd34a2c6f4566991b613949459668aa7f54fc7cb901ca5172374945933b1d364f6c9fe88d69d374a2c99d8e9b11ba236cba1960d11a6642446c4e9ba6764a2c74d93fd11ae4f6c46e4e9b91be4a2c74d88df0d5a4a2cc55912711b64cec81c88dd05de30249fe8f13160a210c2058ce916a623648d18c59167e3074ba18c9923ae2dfc63794d911a629fc0589989339a496c98097253052537caf08e4b2c62625cc0a9561240a599c80b923b26ae667410e82232a1e5c44b83934d1bfe5732af0cce911b64a2cba18c9911be468c62c8c6f27fa3c4c81c8b3f16fe2c1446c98ab29b229fccc4925b3052537c60e8c09339a5c94af08b532602234c99d88d711ba4f6c8eb95811efa40d4993950f28da4d249279607291233f4b708ed91fce2bbcbd99356a5174a2c46b92f32bde237a979d28b11ae4bcc94588d711b210d499d88e1050e52bc46f926d2646367ca6488d4a4db2384143933b24da4a64b83526d91b2236c47094af11be49b44698665045a4ffca2195d511a94a2e46c88ab2516476c46a944331e2234c99d960d11b963c646d98f1213e55328edd8f1213e236caa688d92516427c8ed88db11a608b421a933b01620bfcaf385870cc6567421a933b11ba236c46c86630c965342aced59d108a473aaa6c8d9099a55347f558f1a51610d499d88dd31e2237446d843523b6427c46c866326764edc71d90171f2e647cb9b8f93289e1fc486353b791ba4a2c46c88d3267658349db94c911a963c646a944331e2368cae792ef32e55346a688f149c77236c71d88d9099a4a2c116843523b6198c99d96c1213a10d4b088f34a13b4274945933b23fa4c3a84ed09d1f1e3aacabb8f0f260623728edc43511c20a1c8ed88ad204d476e470928b045a0a1c99d843524da234cb6088d911b6161c8ed8e7f3021427e945822d11b210d446d933b213e4bcc945509f91c20a1c93688d3099a5b0484f85b323b622ac73f9810a3b70a1c21a88db2676367c9ff91db115a514a84fc8db0cc64cec84f8f0b2af94a2e46f91a311c2236c46c8663086a4cecaf7885111ba4a2cb0886ad11b222ac83e956329b2234c996934326365a4c80b97e09e173c3c48c8f0a9fd7235c33488d91fd6569ca6052efa5de5844c594f939f263f7a8d1d4af11b623748d1821d04465c1cbb1974331560a1c99d94992bba576cb2491fea3472364a5788db11ba5d0c143933b2ec602c48d193fd11ae210c8eb98ab05d65c648709681240a1ab44558f01312e56dcab1907f1f9a65249ad995123e250e2ca8c7bd32a15d8ea5788d33156536446c54af91b6237421a828726760884a57828711b257bc46b944311aa4cecbb184351ff622aca7892faa95f52bc9ff8da31b3e446cb089077327248147b850e1850e4cec870906d086a0c9c6cf9939250e369cc5f50e1a1c25d0c143933b20f24a5c98c4da783d6237c198821f1b4e3684177843520da3e7ca7a93d52012234c35788ad2d462362870d74323ae62ac99d808b081e0a1c17781f5062e41e4870931905ba388c218842d23e23dbcaff9497260e00e4bf75297886a4ceca4c92971d3623528f8c8d9050e4cec17a949923e25a7cb545499886a52649ae906330e14d76a4c843511b24cec81c821d04465c1c9ae88d5081207d44218e9b1ca25be47e587cd02324f44771864b278213bca5b4f7191a623642668665289e3dc445592c30d561a94744956b28ca4b2a83cd1d720f23a4c6e68e93016202dc05a92d53156634c7064dcd9b9a237a83cd0791d2602c446998ab2a56536446c552baa56237cc018115023a59e48f281eb26ea38328f2c11511be085c74980b111a602dc05a92d51e1e0bbc8418e0d2e0e23648f2966532da199420e842d1e2a4ef4a1480bd2599600e46f82171d2602dc05a92d523ae600c16182bd23e6605c70658d391a63c3c20588d931a61994b9596110bde17b48f295751b9554ae2058e0cae873834ba1952b23ae3a4ca3a9859038a045c20593fd11ae237401e8f21076243a4c72948f1dba07c4bbd8ea7067a408c70f974511bd5d0e46a94c911b154ae46e952b27fa235aa95d52b2e86) (q (ReplayFast.packedGroup 3 0x3e5c77c8fcf0cca234ca33962d23ee484c20c95f32002069471998569f9f236446d8fcf29396186c3088d8abaf236caeb88e12c5a2362aebc8db2516237474988db11b23f3caeb91c1241a484c175808b29fe630a8e0ce9311b2470446988db1f2e02c47e788dd044266ec9478e13280e3bfc7b498c52a29384e74981f504420bac46980b111be384c6d982ff257a60dc0298f911dba37849e759bb91b2236c7e788d70cc652728e0c8d911b619947e784e50c96470295ece93074a4af4c1b8273337657ec4705407821e0c84a0359bb9d2607d4cdd93da9d273a4c46a91a511b13a4e749966911a6383446b88db29f2) (ReplayFast.packedGroup 1 0xe9330c2575c46a88d72106071446c88db251604fc9cc80c7018a0e9c08b976d2d0a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400088000801000000004002000000000000020084000000460000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400088000801000000004002000000000000020084000000460000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400088000801000000004002000000000000020084000000460000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 54, 58, 86, 91, 101, 157, 170, 204, 215, 231, 235, 250] 0x400088000801000000004002000000000000020084000000460000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 27 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 29 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j0.mp hpred)
  · change Q7.OrbitH7.ext p d 45 ≠ false
    have hv : Q7.OrbitH7.ext p d 45 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 85 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 20) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 20 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 117 ≠ false
    have hv : Q7.OrbitH7.ext p d 117 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 125 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j6.mp hpred)

import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1e635469893)) (.fork (leaf 0xd619431823) (leaf 0x10e615428))) (.fork (.fork (leaf 0x16a0e41a833) (leaf 0x2023f44087d)) (.fork (leaf 0x15629451883) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1de3ac678af)) (.fork (leaf 0x15623445883) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x12681c)) (leaf 0x17e2ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x108115) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1de1bc3382f) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x11e80c)) (leaf 0x3b85f0af1542984702e))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x5b036)) (.fork (leaf 0x1b22644a889) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xee15c29847) (leaf 0xf75e725a)) (leaf 0x1d232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1b235c4c859)) (.fork (leaf 0x1ce19c23827) (leaf 0x1378be))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xb0d5a2b2)) (leaf 0x1d22c454889))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1f23dc798e7)) (.fork (leaf 0x13625c49883) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xae15429843) (leaf 0xe7dc838e)) (leaf 0x1fe2fc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1e23a473869)) (.fork (leaf 0x1021e43b839) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xc614c21803) (leaf 0xd0d9a244)) (leaf 0x1ea2e45a8a5))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x13e25c0f817)) (.fork (leaf 0x13e26c4b88f) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x1035ff3fc)) (leaf 0x19e32c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 90] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 3 (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(inc h 20 3 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(prev h 0 2 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(prev h 15 7 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(inc h 9 3 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(prev h 23 6 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1b235c69857)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x11462126a))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x1ee39c5b8a7)) (leaf 0x10f1a5))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1f23d4798e5)) (.fork (leaf 0x15e27c4788b) (leaf 0x144858))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xe35bf24e)) (leaf 0x1fa2f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1de39c53867)) (.fork (leaf 0xfa1d432855) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x120810)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x18620c21803)) (.fork (leaf 0x1ba2744d81d) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xfe5f525e)) (leaf 0x1ba334658c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1be35c6789f)) (.fork (leaf 0x1d61b43582b) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0xb8d6a236)) (leaf 0x15a2ac5282d))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x110a1f)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0x148860))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x12b826)) (leaf 0x1ca354668c5)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1021fc3b83f) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xd7da8248)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1622bc1882f)) (.fork (leaf 0x1822844f899) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x109e0c264)) (leaf 0x1c2344678c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 107 [108, 105, 43] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(bitC h 17 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 14 5 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 22 3 (by decide))⟩,(up h 102 [101, 98, 110] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(inc h 2 4 (by decide))⟩,(up h 86 [85, 82, 22] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(conC h 7 (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(inc h 11 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(inc h 25 5 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ea3746a855)) (.fork (leaf 0xca18c22825) (leaf 0x11161b268))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1ba3544e895)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x19a2744688b) (leaf 0x144e82286))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0xe05b9370)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1de3a473867)) (.fork (leaf 0x10a16f) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x11f80e)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x610a212422843084)) (.fork (leaf 0x13e2744d81b) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xfb5ef3dc)) (leaf 0x19e3346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1d21c434865) (leaf 0x11de34270))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0xb4d62234)) (leaf 0x1d62ec578ab))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x16a2744a893) (leaf 0x15069928c))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x12a824)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0xf61ac2d83b) (leaf 0x140850))) (.fork (.fork (leaf 0x107145) (leaf 0xd45a1246)) (leaf 0x17e2e45b8b3))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x7a0d416825)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x151872))) (.fork (.fork (leaf 0x2b83703e0600ba1502601c) (leaf 0x106605262)) (leaf 0x378680cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(prev h 13 6 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(prev h 21 4 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(inc h 1 3 (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(pinD h 17 0 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(inc h 10 3 (by decide))⟩,(up h 91 [92, 89, 95] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(low h 46 [48, 42, 38, 62, 14, 110] (by decide)),(inc h 24 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10210d) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1ce1bc33863) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1da394668c5)) (leaf 0x1ce2bc538a3))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1ea3cc72875)) (.fork (leaf 0x12223c46889) (leaf 0x14968b514))) (.fork (.fork (leaf 0xe214427849) (leaf 0xe5dc4250)) (leaf 0x17e2ec5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0xfe1dc33857) (leaf 0x133e604be))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x121892)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0xbe13c0f80f)) (.fork (leaf 0x14227c4d897) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x130830)) (leaf 0x3b06e0d019a3284604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x116a2b)) (.fork (leaf 0xfa1b43282d) (leaf 0x125643484))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0xbdd742e6)) (leaf 0x17e2bc558a7))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x20238460881)) (.fork (leaf 0x1ae27c4b893) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x12c8a8)) (leaf 0x1ce35c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1e23bc758e7)) (.fork (leaf 0x13224444809) (leaf 0x13e675282))) (.fork (.fork (leaf 0xb214424809) (leaf 0xdbdb024a)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0xbe16c2784b)) (.fork (leaf 0x1822844e899) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x1021842e821) (leaf 0x10c611266)) (leaf 0x1c234466851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 5 0 0 (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 83 [81, 87, 115] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 15 3 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(pinD h 23 0 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(prev h 3 7 (by decide))⟩,(up h 87 [85, 83, 95] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 12 4 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(inc h 26 3 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x10d1d3)) (.fork (leaf 0xea1a432863) (leaf 0x110619268))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1da3345688d)) (.fork (leaf 0x1662ac51883) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x2023c4768e9)) (.fork (leaf 0x15626c45883) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xdf5b736c)) (leaf 0x1762ac4d83b)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x10116f) (leaf 0x13c848))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0xc357f2fc)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x6d05a)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x14b866))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xf95eb25a)) (leaf 0x1d236464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x1b23544c859)) (.fork (leaf 0xd219c32849) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0xb2d5e2ba)) (leaf 0x1d62b4558a3))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1a626c49883) (leaf 0x14685c))) (.fork (.fork (leaf 0xb615429813) (leaf 0xe9dcc252)) (leaf 0x1a631461883)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1d239c64869)) (.fork (leaf 0xfa1ec3585b) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xca15424845) (leaf 0xd259d338)) (leaf 0x1ea2d452895))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x1508f0))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x1318b2)) (leaf 0x3b86f0cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(bitC h 40 1 0 (by decide))⟩,⟨(up h 50 [49, 52, 58] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(prev h 13 4 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(bitC h 54 0 0 (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(prev h 5 4 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(filled h 44 (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 20 7 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(prev h 0 6 (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 16 4 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(prev h 9 6 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(pinD h 24 1 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1ae34c63857)) (.fork (leaf 0xde1a433827) (leaf 0x11562326a))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1ea3cc5a8b3)) (leaf 0x1ce2a4538a3))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x19e27c4780f) (leaf 0x148689510))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xe45c124e)) (leaf 0x1822fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1ea1d432855) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xcad8e240)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x19222424809)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x14d86a))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xff5f73ec)) (leaf 0x1da3446688d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x3bc3f8700df1b43586705e)) (.fork (leaf 0x1d61ac3182b) (leaf 0x13a844))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0xbbd702de)) (leaf 0x3b05e0b015a2a85208c))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x16e27c4c897) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0xf15db256)) (leaf 0x1ce324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x18622c41803) (leaf 0x1418d2))) (.fork (.fork (leaf 0xb212423809) (leaf 0xd9dac248)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x20230440841)) (.fork (leaf 0x1c22844f891) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0x10ae0e264)) (leaf 0x1c2344668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 83 [84, 81, 115] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 14 7 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(inc h 7 5 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(prev h 22 5 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(low h 111 [112, 109, 107, 103, 127, 47] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(prev h 3 3 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(inc h 18 5 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 11 7 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(inc h 25 7 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x1358ba))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x13e2444788b) (leaf 0x145e84286))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x12789e)) (leaf 0x1822f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ee3bc738c7)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0xc758723e)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x17627c4d88b) (leaf 0x14c868))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xfcdf225c)) (leaf 0x1d633c658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1d21a432849) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0xb6d66234)) (leaf 0x1d62ec5588b))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x112a23)) (.fork (leaf 0x1aa2744c895) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xba1642a845) (leaf 0xeddd4254)) (leaf 0x19a31461845)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1021f43d85d) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xd5da4346)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x7e0dc17827)) (.fork (leaf 0x14227c4e891) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x1328b4)) (leaf 0x1c2344678cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(inc h 6 5 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 21 7 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(inc h 1 7 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(inc h 17 5 (by decide))⟩,(up h 98 [97, 102, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(prev h 10 6 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1b235c6a899)) (.fork (leaf 0x1ce1dc37867) (leaf 0x117e2844e))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1da3ac668cb)) (leaf 0x1ce2dc53827))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1a22c448889) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xe214427811) (leaf 0xe6dc638a)) (leaf 0x17e2dc5789f)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1d239c728a9)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x9611421803) (leaf 0xced96242)) (leaf 0x17a2d459835))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x13a2540e815)) (.fork (leaf 0x17e2844f88f) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xf61742d84b) (leaf 0x1025fd3f8)) (leaf 0x1a233c6384f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1ea3a4728a5)) (.fork (leaf 0xde1ac2782f) (leaf 0x126e46274))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0xbfd782ee)) (leaf 0x17e2bc5382f))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x87)) (.fork (leaf 0x1422644b889) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xb215c29817) (leaf 0xf55e3258)) (leaf 0x1101c7)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1de3ac738af)) (.fork (leaf 0x19226444809) (leaf 0x1428d4))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xdcdb224a)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x20238440861)) (.fork (leaf 0x1c22844e891) (leaf 0x185703604))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x10d613424)) (leaf 0x1ae354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(prev h 29 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(prev h 15 5 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(inc h 8 6 (by decide))⟩,(up h 90 [89, 94, 26] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 61] (by decide)),(prev h 23 4 (by decide))⟩,(up h 103 [104, 99, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(prev h 4 4 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(inc h 19 6 (by decide))⟩,(bitC h 34 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 12 6 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(prev h 26 5 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1e635c69893)) (.fork (leaf 0x105163) (leaf 0x1348b8))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x17a2b44e88d)) (.fork (leaf 0x15629c51883) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1de39c678af)) (.fork (leaf 0x15623c45883) (leaf 0x14267d284))) (.fork (.fork (leaf 0x10114b) (leaf 0xdedb624c)) (leaf 0x17e2ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1de1bc2782f) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0xc2d7e23c)) (leaf 0x3b85f0b015e2a84702e))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x6704e)) (.fork (leaf 0x1b22844c889) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0xf85e925a)) (leaf 0x1d232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1c23646a899)) (.fork (leaf 0xe21a433865) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0xb1d5c2b6)) (leaf 0x3a05c0b015229852028))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1a625c49883) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x1298a2)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1021e42c839) (leaf 0x13766727e))) (.fork (.fork (leaf 0xca12422843) (leaf 0xd1d9c244)) (leaf 0x1ea2e45a835))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x4207c0e81b)) (.fork (leaf 0x17e27c4b81f) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x103e003fe)) (leaf 0x1de37c6784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(bitC h 48 0 2 (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(bitC h 36 0 0 (by decide)),(inc h 13 3 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(inc h 5 3 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(inc h 20 5 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(prev h 0 4 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(pinD h 16 1 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(inc h 9 5 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(prev h 23 7 (by decide))⟩,(up h 103 [111, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ee3646b8c7)) (.fork (leaf 0xde1a433863) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1de3ac578ab)) (leaf 0x1161a5))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1f23d4798b5)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x147e88288))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xe3dc024e)) (leaf 0x1fa2f45689d)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ee39c63867)) (.fork (leaf 0xfa1d42a835) (leaf 0x13e84c))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xc9d8c240)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1322240c809)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xfedf63ea)) (leaf 0x1da344668c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1d61ec35863) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xf60f41d833) (leaf 0xb9d6c236)) (leaf 0x17a2b45582d))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x10f195) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0xf05d9256)) (leaf 0x1ca33462845)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1da3ac668ad)) (.fork (leaf 0x12622c41803) (leaf 0x13be704de))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xd8daa248)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1722d41c835)) (.fork (leaf 0x14227c4c821) (leaf 0x1538f6))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0x10a60d264)) (leaf 0x1c234467891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,(bitC h 17 1 4 (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 14 6 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(inc h 7 3 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(prev h 22 4 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 61] (by decide)),(inc h 2 6 (by decide))⟩,(up h 86 [85, 94, 22] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(inc h 18 3 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 11 5 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(inc h 25 6 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1ca1d436865) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1be35c4f897)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x19a2b44e88d) (leaf 0x145683286))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0xe0dba372)) (leaf 0x17a2ec5689d)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1021c437869) (leaf 0x12de54278))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xc658523e)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x640a813024043084)) (.fork (leaf 0x1762744d88b) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xfbdf03de)) (leaf 0x1d6334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1ba3546685d)) (.fork (leaf 0xf21a432829) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x820e41a829) (leaf 0xb5d64234)) (leaf 0x1d62bc5582b))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1aa25449815) (leaf 0x14785e))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0xecdd2254)) (leaf 0x1aa334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1021f43d875) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xae12423843) (leaf 0xd55a3246)) (leaf 0x1ee2fc5c8b7))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x15a29416825)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x107607262)) (leaf 0x3b86f0d019e3286308e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(prev h 13 7 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(inc h 6 3 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(prev h 21 5 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(inc h 1 5 (by decide))⟩,(up h 85 [87, 117, 21] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(inc h 17 3 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(inc h 10 5 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(inc h 24 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1ce19c31847) (leaf 0x11762744c))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1ee39c6b8c7)) (leaf 0x1ce2dc578a7))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1a224447889) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xc214427811) (leaf 0xe65c5388)) (leaf 0x17e2ec5789f)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1f23a4738e5)) (.fork (leaf 0xee19c2b837) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xcdd94242)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x7a0d40e815)) (.fork (leaf 0x1be2844f897) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x101dfc260)) (leaf 0x370680cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x2023846e8d1)) (.fork (leaf 0xe21bc2782f) (leaf 0x125e44486))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x11d88a)) (leaf 0x17e2bc5582f))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x85)) (.fork (leaf 0x16e27c4b817) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xf45e1258)) (leaf 0x1ce33c63847)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x19224444809) (leaf 0x13f677282))) (.fork (.fork (leaf 0xd216424809) (leaf 0xdc5b124a)) (leaf 0x1f22e45b839))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0xb215c2a853)) (.fork (leaf 0x1422744c821) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x1021842c821) (leaf 0x10ce12422)) (leaf 0x1e234466851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 83 [87, 91, 115] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(prev h 15 4 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 8 4 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 23 3 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(prev h 33 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 87 [85, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 19 4 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 12 5 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(prev h 26 4 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1151d3)) (.fork (leaf 0xd219431825) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1be33c4f88f)) (.fork (leaf 0x15a2a4528a3) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x1438d6))) (.fork (.fork (leaf 0xde14427847) (leaf 0xdfdb836e)) (leaf 0x1822f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1de3a4738c7)) (.fork (leaf 0x10716f) (leaf 0x12be50278))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xc4581300)) (leaf 0x1822c457831))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x79072)) (.fork (leaf 0x13e2744d88b) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xfadee25c)) (leaf 0x19e334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1c23746a89d)) (.fork (leaf 0x1d21a433865) (leaf 0x138840))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x11a804)) (leaf 0x1d62b45588b))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xeadce252)) (leaf 0x1a631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1de3ac658ab)) (.fork (leaf 0xfe1ec3585b) (leaf 0x13866927e))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x123816)) (leaf 0x1ea2d44a835))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1422741081d)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x105e04262)) (leaf 0x3b86f0d019e3284704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(bitC h 40 1 4 (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(prev h 13 5 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(bitC h 54 0 3 (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(prev h 5 6 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 21 3 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(inc h 16 6 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 117 [119, 101, 85] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 24 4 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1be35c63857)) (.fork (leaf 0x1ce1a433827) (leaf 0x13683c))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1ee3cc5b8b3)) (leaf 0x1ce2dc548a7))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x31c3385709e11e2284300e) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x128820)) (leaf 0x1822fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0xf21dc33857) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x1021041f839) (leaf 0xcbd9031e)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x13a2340e80d)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xffdf83ee)) (leaf 0x3b06e0d019a3104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1101df)) (.fork (leaf 0xda1ac3282d) (leaf 0x124e42274))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0xbcd722e2)) (leaf 0x17e2c4578ab))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x2023e470881)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1498e2))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xf25dd256)) (leaf 0x1ae33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x18624c41803) (leaf 0x13de74282))) (.fork (.fork (leaf 0xb212422809) (leaf 0x12589a)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x102131) (leaf 0xbe15c27847)) (.fork (leaf 0x1822844f821) (leaf 0x1548f8))) (.fork (.fork (leaf 0x1021842e859) (leaf 0x133836)) (leaf 0x1a233464851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(low h 71 [69, 67, 79, 87, 103, 7] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(prev h 7 7 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(prev h 22 6 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(bitC h 46 1 1 (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(prev h 3 5 (by decide))⟩,(up h 87 [88, 85, 95] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 18 7 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(bitC h 23 0 0 (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x17e2dc578a7)) (leaf 0x3482d0560a814a28842024))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x19e27c4888f) (leaf 0x146685286))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0xe2dbe24e)) (leaf 0x1822f45689d)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ee3bc73867)) (.fork (leaf 0xf21d432835) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xc7d8830e)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x12620c09803)) (.fork (leaf 0x1422744d895) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x12f82e)) (leaf 0x1ba344668cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1c237c6789f)) (.fork (leaf 0x1d61bc3686b) (leaf 0x1398c2))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0xb7d68236)) (leaf 0x1121ab))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1aa2d44e895) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xba1642a815) (leaf 0xee5d53a8)) (leaf 0x1aa334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1021fc3d86f) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x124818)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x620bc1682b)) (.fork (leaf 0x1c22844f89d) (leaf 0x1528f4))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0x10960b264)) (leaf 0x1a233c66891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(low h 82 [81, 84, 86, 90, 66, 18] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(inc h 14 4 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(prev h 6 6 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 102 [101, 104, 110] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(inc h 2 2 (by decide))⟩,(bitC h 20 1 2 (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(prev h 17 6 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(pinD h 11 0 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(inc h 25 4 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1ce1bc33827) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1ea3cc6a8d3)) (leaf 0x1d22a453889))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x3e83f07c0f51c83505a074)) (.fork (leaf 0x16625449883) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xe75c738c)) (leaf 0x1fe2fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1e23a4738c9)) (.fork (leaf 0x106a0b) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x122814)) (leaf 0x16a2cc4a835))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x7e0dc0f817)) (.fork (leaf 0x14227c4781f) (leaf 0x14f86e))) (.fork (.fork (leaf 0xf616c2984b) (leaf 0x102dfe3fa)) (leaf 0x19e32c6384f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1ea39462865)) (.fork (leaf 0xde19c2782f) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xc0d7a2f2)) (leaf 0x17e2bc4782f))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x4f01e)) (.fork (leaf 0x1422644a889) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xb215c23817) (leaf 0x12d82a)) (leaf 0x1a232463889)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x11e23445883) (leaf 0x14167b284))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xdd5b324a)) (leaf 0x1101b9))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x2023c440871)) (.fork (leaf 0x1822844e821) (leaf 0x1568fc))) (.fork (.fork (leaf 0xce19431823) (leaf 0x10de14426)) (leaf 0x1ae35469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(low h 122 [124, 126, 114, 106, 90, 58] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(prev h 15 6 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(conC h 2 (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(prev h 23 5 (by decide))⟩,(up h 103 [101, 99, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(prev h 4 6 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 12 7 (by decide))⟩,(bitC h 27 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(prev h 26 6 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1e635c698c3)) (.fork (leaf 0x2c43883906a0cc18c21022) (leaf 0x134838))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x2023fc4087f)) (.fork (leaf 0x16629451883) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x13623c45883) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x2943283504e09812c2100a) (leaf 0x12689c)) (leaf 0x17e2ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0x109115) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0xfe1bc2782f) (leaf 0x12964b276))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x11e88c)) (leaf 0x3b85f0b015e2984702e))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x6604c)) (.fork (leaf 0x1722844c889) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0xf7de825a)) (leaf 0x1a232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1c23646a8c9)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x820e41b835) (leaf 0xb155b2b4)) (leaf 0x1d22e454889))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1f23dc798d7)) (.fork (leaf 0x16625c49883) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xae15429813) (leaf 0x129822)) (leaf 0x202304588a1)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1021e43a869) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xd159b244)) (leaf 0x1ea2e45a895))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0xee15c1b817)) (.fork (leaf 0x17e27c4d81f) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x103e00260)) (leaf 0x19e31c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(low h 49 [51, 53, 57, 33, 17, 113] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 53, 5, 101] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 4 (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(inc h 20 4 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(prev h 0 3 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 9 4 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 23 7 (by decide))⟩,(up h 103 [99, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1be3646b857)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x114621440))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1da3ac568ab)) (leaf 0x1111a5))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1f23d4798d5)) (.fork (leaf 0x19e27c4788b) (leaf 0x1448d8))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xe35bf37c)) (leaf 0x1fa2f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ee39c638a7)) (.fork (leaf 0xfa1d432835) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x120890)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x12222408809)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xfedf625e)) (leaf 0x19a32c6288d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1d61ec3786b) (leaf 0x12263d272))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0xb956b236)) (leaf 0x17a2b45588d))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x2023f47a8dd)) (.fork (leaf 0x10e195) (leaf 0x1488e0))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x12b8a6)) (leaf 0x1aa33462845)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1021fc3783f) (leaf 0x13be70280))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0xd85a9248)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x720dc1a833)) (.fork (leaf 0x1c22844f899) (leaf 0x153876))) (.fork (.fork (leaf 0x1be17c2b84f) (leaf 0x109e0c416)) (leaf 0x1e2344678c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(bitC h 17 1 2 (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(prev h 14 5 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 22 4 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(inc h 2 5 (by decide))⟩,(up h 86 [85, 94, 70] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(inc h 11 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 111] (by decide)),(prev h 25 5 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xea1b432845) (leaf 0x11161b434))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x17e2dc4f897)) (.fork (leaf 0x16a2b4528a3) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x19a2744888d) (leaf 0x144e82502))) (.fork (.fork (leaf 0xde13c25847) (leaf 0xe0dba24c)) (leaf 0x1fa2f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1021c43786d) (leaf 0x12d653278))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x11f88e)) (leaf 0x1e22c457831))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x2402803004003004)) (.fork (leaf 0x1762744d893) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xfbdf025c)) (leaf 0x19e3346584b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1ba3546689d)) (.fork (leaf 0xf21a432849) (leaf 0x11e635270))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0xb5563234)) (leaf 0x1d62bc5588b))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1aa2744a893) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xea1742a853) (leaf 0x12a8a4)) (leaf 0x19a324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x102a03) (leaf 0x1408d0))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xd4da2246)) (leaf 0x17e2e45b8a7))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0xda19416825)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x10915d) (leaf 0x106e06262)) (leaf 0x3b86f0d019e3286304e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 50 [54, 58, 34] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(inc h 13 7 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 21 5 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(inc h 1 4 (by decide))⟩,(up h 85 [87, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(inc h 10 4 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(bitC h 45 0 4 (by decide)),(inc h 24 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10910d) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1ce1dc33863) (leaf 0x11762726c))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1de39c678c7)) (leaf 0x1ce2dc538a3))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x14224447889) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xe65c5250)) (leaf 0x17e2ec5b89f)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1e23a4738e5)) (.fork (leaf 0xfe1dc2b837) (leaf 0x13466127c))) (.fork (.fork (leaf 0x1021041c821) (leaf 0xcd593242)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0xde13c1780f)) (.fork (leaf 0x14227c4b88f) (leaf 0x14e86c))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x1308b0)) (leaf 0x3b0680cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x2023846f8a1)) (.fork (leaf 0xe21bc3382f) (leaf 0x125e44274))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x11d80a)) (leaf 0x15e2ac5388f))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x5)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xf3de0258)) (leaf 0x1ce35c678c7)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1e23bc758cf)) (.fork (leaf 0x15224444809) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xd214424809) (leaf 0xdbdb035e)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1a233c2884f)) (.fork (leaf 0x1c22844e899) (leaf 0x1558fa))) (.fork (.fork (leaf 0x1021842c851) (leaf 0x10ce12266)) (leaf 0x1e234466891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 5 0 4 (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 15 4 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(inc h 8 3 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(pinD h 23 1 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 19 3 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(prev h 12 4 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(inc h 26 4 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1111d3)) (.fork (leaf 0xd219431845) (leaf 0x110619430))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1ee3d4798d3)) (.fork (leaf 0x19626c45883) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0xdfdb824c)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x10616f) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x820f41681d) (leaf 0xc3d802fe)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x72064)) (.fork (leaf 0x13e2744d893) (leaf 0x160eba296))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x12e8ac)) (leaf 0x3a06c0d019231862048))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x1c23746a8cd)) (.fork (leaf 0xd219c32829) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0xb355f2bc)) (leaf 0x1d62ec568ab))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1a62cc49883) (leaf 0x1468dc))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xea5cd252)) (leaf 0x19631c61883)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1d239c54869)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xd2d9e33a)) (leaf 0x1ea2d452835))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0xf616c1d81b)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x105603262)) (leaf 0x3b86f0d019e3184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(bitC h 40 1 2 (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(inc h 13 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(prev h 5 5 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(pinD h 21 1 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(prev h 0 7 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 16 5 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(prev h 9 7 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 24 3 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1ae34c4b857)) (.fork (leaf 0x1ce1dc34867) (leaf 0x115623444))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x17e2ec5b8b3)) (leaf 0x1ce2bc548a7))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x19e2bc4780f) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xe45c1380)) (leaf 0x1822fc5b8af)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1ea1d432835) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xcb58f240)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x7a0b40e80d)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x1686c929a))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xffdf825e)) (leaf 0x1da3346288d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x10d1df)) (.fork (leaf 0x1d61ec3584b) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0xbc5712e0)) (leaf 0x1622bc558a7))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x2023fc70881)) (.fork (leaf 0x1ae27c4c897) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xf1ddc256)) (leaf 0x1ce33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1da394668ad)) (.fork (leaf 0x14624c41803) (leaf 0x13d673282))) (.fork (.fork (leaf 0xa212422809) (leaf 0x12581a)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0xea1942a845)) (.fork (leaf 0x14227c48821) (leaf 0x154878))) (.fork (.fork (leaf 0x1021842f821) (leaf 0x10ae0e41a)) (leaf 0x1e2344668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 83 [84, 87, 115] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(prev h 14 7 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(inc h 7 6 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(inc h 22 6 (by decide))⟩,(up h 102 [98, 118, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(bitC h 46 1 0 (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(prev h 3 4 (by decide))⟩,(up h 87 [88, 85, 83] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(inc h 18 6 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(prev h 25 7 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x15e27c4888f) (leaf 0x145e84506))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0xe25bd24e)) (leaf 0x1822f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ee3bc738a7)) (.fork (leaf 0xf21d432855) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xc758730c)) (leaf 0x1e22c456831))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x11620c05803)) (.fork (leaf 0x17627c4d81b) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xfcdf23e2)) (leaf 0x1d633c6588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1d21a432829) (leaf 0x139842))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x11b806)) (leaf 0x3542e8570ac1562884502a))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1aa2d44c895) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xea1742c855) (leaf 0xee5d5254)) (leaf 0x1ca354628c3)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1021f43683d) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xd65a5348)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0xde19c17827)) (.fork (leaf 0x1822844f89d) (leaf 0x152874))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x108e0a264)) (leaf 0x1e2344678cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(inc h 14 3 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(prev h 6 5 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(prev h 21 7 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 85 [86, 87, 81, 93, 69, 21] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(inc h 17 6 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 62 [64, 54, 30] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(prev h 10 7 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(inc h 25 3 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1b235c6a859)) (.fork (leaf 0x1ce1bc33847) (leaf 0x11862926c))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1de3ac678cb)) (leaf 0x1622a453889))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x340580a012223846010) (leaf 0x14be9051e))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xe75c7250)) (leaf 0x1fe2fc5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1d239c72869)) (.fork (leaf 0x2ec3d83f0780ee1c833036) (leaf 0x13f84e))) (.fork (.fork (leaf 0xc611c21803) (leaf 0xcf597242)) (leaf 0x16a2cc52835))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0xea1541a815)) (.fork (leaf 0x1be2844f88f) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0x102dfe260)) (leaf 0x1a233c4784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1ea3a472865)) (.fork (leaf 0xfe1bc3382f) (leaf 0x13b846))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0xc05792f0)) (leaf 0x15e29c4782f))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x4e01c)) (.fork (leaf 0x1722644b889) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xf5de4258)) (leaf 0x19231c62889)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1de3ac7386f)) (.fork (leaf 0x1922a444809) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xdcdb2362)) (leaf 0x3703e0600b91682a04c038))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0xd219c32863)) (.fork (leaf 0x14227448821) (leaf 0x15687c))) (.fork (.fork (leaf 0xce19431843) (leaf 0x10de14266)) (leaf 0x1e635c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(inc h 15 6 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(low h 59 [60, 57, 63, 51, 27, 123] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(inc h 8 7 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(inc h 23 5 (by decide))⟩,(up h 103 [104, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(prev h 4 5 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(inc h 19 7 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(prev h 12 6 (by decide))⟩,(low h 92 [90, 96, 84, 76, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 26 6 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x3a43686b0d41a630849052)) (.fork (leaf 0xda1a432863) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1ba3344e88d)) (.fork (leaf 0x16629c51883) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1fe3bc678af)) (.fork (leaf 0x19623c45883) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xa213c25847) (leaf 0xdf5b724c)) (leaf 0x1762cc5583b)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xc357f23c)) (leaf 0x3b85f0b015e2a85308e))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x6a054)) (.fork (leaf 0x1b22e44c889) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xf8dea25a)) (leaf 0x1d234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1b235464859)) (.fork (leaf 0xf21a433865) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0xb255d2b8)) (leaf 0x1d62bc568ab))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x16626c49883) (leaf 0x14d693524))) (.fork (.fork (leaf 0xb615429843) (leaf 0xe95cb252)) (leaf 0x18e31461883)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1f23a473869)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xca15422843) (leaf 0xd1d9c336)) (leaf 0x1ea2f45a835))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1be27c4b81f) (leaf 0x150870))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x131832)) (leaf 0x1de33c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(low h 105 [106, 107, 109, 97, 73, 41] (by decide))⟩,⟨(up h 50 [49, 52, 54] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 35] (by decide)),(inc h 13 4 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(inc h 5 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 20 6 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(prev h 0 5 (by decide))⟩,(up h 85 [86, 87, 117] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 16 3 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(prev h 9 5 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1be35c69857)) (.fork (leaf 0xde1a433847) (leaf 0x114e22442))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1722dc5a8b3)) (leaf 0x16e2a4538a3))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x15e27c4780f) (leaf 0x148689288))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xe3dc037e)) (leaf 0x17a2b44e83d)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0xea1942a835) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0xca58d240)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x15222414809)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xff5f725e)) (leaf 0x1da374688cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1d61ac3184b) (leaf 0x12363f272))) (.fork (.fork (leaf 0xf60f41d82b) (leaf 0xba56d236)) (leaf 0x15a2ac4682d))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x2023fc778df)) (.fork (leaf 0x13e2644b893) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xea1742a845) (leaf 0xf0dda256)) (leaf 0x19e324638c3)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1da3ac6686d)) (.fork (leaf 0x14622c41803) (leaf 0x141852))) (.fork (.fork (leaf 0xa212423809) (leaf 0xd95ab248)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1722dc1c837)) (.fork (leaf 0x1822844f891) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x10aa13) (leaf 0x10a60d418)) (leaf 0x1e234467891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 107 [105, 111, 43] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(prev h 14 6 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(inc h 7 4 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 22 5 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 61] (by decide)),(inc h 2 7 (by decide))⟩,(up h 86 [85, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 58] (by decide)),(inc h 18 4 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 11 6 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(prev h 25 6 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xda19422825) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x14227c4e89b)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x19a2744680d) (leaf 0x145683504))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x12781e)) (leaf 0x1fa2f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1ee3a473867)) (.fork (leaf 0x1021c437831) (leaf 0x13d84a))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xc6d8623e)) (leaf 0x1822c456831))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x17627c4d893) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xfc5f13e0)) (leaf 0x1d63346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1fa3746689d)) (.fork (leaf 0x1d21e434865) (leaf 0x11f637270))) (.fork (.fork (leaf 0x1721041c835) (leaf 0xb6565234)) (leaf 0x1d62ec558a3))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ee39c5b877)) (.fork (leaf 0x16a2744c895) (leaf 0x1478de))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0xed5d3254)) (leaf 0x1ca334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1021f43d86d) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xd5da4246)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0xea1941a825)) (.fork (leaf 0x14227c4e899) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x10760740c)) (leaf 0x1a233c668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(inc h 6 4 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(prev h 21 6 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(inc h 1 6 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(inc h 17 4 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(inc h 10 6 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(prev h 24 7 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1ce19c31827) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1a233c668cb)) (leaf 0x1ce2bc53827))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1a228448889) (leaf 0x1458da))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xe6dc6250)) (leaf 0x1fe2fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1d239c728c9)) (.fork (leaf 0x1ee1dc33857) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xce595242)) (leaf 0x1722d459835))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0xba1540e815)) (.fork (leaf 0x14227c4b81f) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x1025fd260)) (leaf 0x3b06e0d019a3286204c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xde1ac3382f) (leaf 0x126645274))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0xbf57723a)) (leaf 0x15e2ac4782f))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x7)) (.fork (leaf 0x13225c4a889) (leaf 0x14a864))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xf4de2258)) (leaf 0x38c358670c818e30843046)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1de3ac738cf)) (.fork (leaf 0x15226444809) (leaf 0x142854))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xdc5b1360)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1b23542c855)) (.fork (leaf 0x1822844e891) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x10d613266)) (leaf 0x1a233448851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 83 [87, 115, 19] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(inc h 15 5 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(inc h 8 5 (by decide))⟩,(up h 90 [89, 92, 26] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 23 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(inc h 4 3 (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 19 5 (by decide))⟩,(low h 99 [100, 97, 103, 107, 67, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(prev h 12 5 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 26 5 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1aa34c62855)) (.fork (leaf 0xea19431825) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x17a2d44e895)) (.fork (leaf 0x16a2a4528a3) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1ea3cc698b3)) (.fork (leaf 0x19a2444688b) (leaf 0x144681286))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xe05b924c)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1de3a4738a7)) (.fork (leaf 0x108a0f) (leaf 0x12c651278))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0xc4d82302)) (leaf 0x1e22c457891))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x2102202402803004)) (.fork (leaf 0x17627c4e89b) (leaf 0x1616bb574))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xfb5ef25c)) (leaf 0x1d633c668cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1c23746689d)) (.fork (leaf 0xe21a432829) (leaf 0x1388c0))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0xb4561234)) (leaf 0x1d62bc558a3))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1aa2644a893) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xeb5cf252)) (leaf 0x1a632c61883)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x123896)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x14227c1081f)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x105e04406)) (leaf 0x3b8680cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 121 [122, 105, 89] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(inc h 13 6 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(prev h 5 7 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 21 4 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(inc h 1 2 (by decide))⟩,(up h 85 [87, 81, 117] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(inc h 16 7 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(pinD h 10 1 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(prev h 24 4 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302601c02003405004) (leaf 0x1ae31c4b857)) (.fork (leaf 0xde19c31847) (leaf 0x1368bc))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1ba354668c5)) (leaf 0x16e2bc538a3))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x11218f) (leaf 0x14968b288))) (.fork (.fork (leaf 0xc214427849) (leaf 0x1288a0)) (leaf 0x1822fc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0xf21dc2b837) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x121812)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x1005f93f0)) (leaf 0x3b06e0cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1121df)) (.fork (leaf 0xe21b43282d) (leaf 0x125643274))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0xbd5732e4)) (leaf 0x1622bc5588f))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x2023c470881)) (.fork (leaf 0x16e27c4b893) (leaf 0x159eac292))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x12c828)) (leaf 0x1ce33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x10f1ed)) (.fork (leaf 0x18628c41803) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xd212422809) (leaf 0xdb5af24a)) (leaf 0x1822e45b839))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0xee19c2b847)) (.fork (leaf 0x1c22844f821) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x1021842e851) (leaf 0x1338b6)) (leaf 0x1c234466891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 38, 70] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(prev h 22 7 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(bitC h 46 1 2 (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(prev h 3 6 (by decide))⟩,(up h 87 [88, 85, 71] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(bitC h 53 1 1 (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 12 3 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x390360680ca18822024) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1de39c578a7)) (leaf 0x10e1a5))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x19e2bc4888f) (leaf 0x146685508))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0xe2dbe37a)) (leaf 0x17a2d45689d)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1de39c63867)) (.fork (leaf 0xf21d42a835) (leaf 0x13065927a))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xc8589310)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x14620c11803)) (.fork (leaf 0x13a26c4681d) (leaf 0x164ec2582))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x12f8ae)) (leaf 0x1a23346588d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1d61b43584b) (leaf 0x12163b272))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0xb8569236)) (leaf 0x1622b4558a5))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x10ea1b)) (.fork (leaf 0x1aa2744a815) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xeedd63aa)) (leaf 0x1ca334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1021fc3d83f) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x124898)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1622b41882d)) (.fork (leaf 0x14227c4e821) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x10960b414)) (leaf 0x1a233c66851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(bitC h 17 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(prev h 14 4 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(prev h 6 7 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 102 [101, 104, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(inc h 2 3 (by decide))⟩,(up h 86 [85, 88, 82] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(prev h 17 7 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(pinD h 11 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(prev h 25 4 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1b235c64859)) (.fork (leaf 0x1ce1dc33827) (leaf 0x13783e))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1ee3cc6b8d3)) (leaf 0x1d22a452889))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x10e1f5)) (.fork (leaf 0x1a625449883) (leaf 0x14c691520))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xe7dc8250)) (leaf 0x17e2dc4f83f)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1e23a4738a9)) (.fork (leaf 0x108177) (leaf 0x13666527e))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x122894)) (leaf 0x1ea2f45c8b5))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0xbe15c0f817)) (.fork (leaf 0x17e2844f81f) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x1035ff260)) (leaf 0x1be33c6584f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1de1bc3384f) (leaf 0x128649276))) (.fork (.fork (leaf 0x820f41d835) (leaf 0xc157b2f4)) (leaf 0x1de2bc4782f))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x5702e)) (.fork (leaf 0x1722644a889) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0x12d8aa)) (leaf 0x1b232463889)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1fe3bc758af)) (.fork (leaf 0x13623445883) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0xdd5b3364)) (leaf 0x17a2ec5583b))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x2023e440879)) (.fork (leaf 0x1c22844e821) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xd619431843) (leaf 0x10e615266)) (leaf 0x1e6354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(bitC h 57 1 0 (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(inc h 15 7 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(bitC h 58 0 3 (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(inc h 23 6 (by decide))⟩,(up h 103 [101, 111, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(prev h 4 7 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(prev h 12 7 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 26 7 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3e5c5444fe19f5a2a127efc9790eed3f764ba861c9fb725d42b04fd992e60b327ebc97300fd3f564bb80489fa7252c7e8c773114d3f3e4be809307c2040a7e6c34f1ed13f2e17083209f93179c2f489989f8f262c3af88b711053f16083897c9f8731ec63e8fc18eea0b8c4c24fbf98b63ddc62e4fbd8dca1b9c37486eb1ede3eee3f787f313313ee60dd897e9f6f25f40818e3702113ed647c88f712fe01044c24ee9957a2afc7c9c55f00fa261a7c6c575012e26027c7cb431eea2d127cecb6116c63e6631b897f02ca18e44c04f9596a227545a94f9196fa06345bf4f9f96de3df45b84fb1965e2cb458089cd16053eae58b80f916313ece7d98b29162e2c647d28fb31f523e6c5948fab15ae2b9c57c8fb31f363e9c5948fab16562c3c5888b0116062bd45728fb115a93e9657589c915d93eae58c8b17159a27045674fb39f663eac7cd8ae91f522b6c7d28acb1f422aec7cf8f911f2a3e647ce8f8f1f1a386470b8a4a9f1b3e3452c4f8f9f1e299a7cecf9d14e13e667cc8a7e9f2b3e545474f919f222a7a7cfcf9f15593eae7cd8fa91f4e3e847d18afd15fe2bac5768ae715ae2b645668acf158e2ad45538fab1f2e3e4c5438a89150629dc7748a749f572a5c5488a9301fe3eaa7d9cf9b1f523e9c5898b1516022c0c7d78af915ce2b647d8cac5157a26e455f4faf96062c0457589c715d93eb67d68a731ee229d27d6cf9314ed3eae2e0897c9f372b747bd8ade9f533e9c7d28ac89f4f3e9c7d48f9b1f2e3e4c54c8a9b15262a1c5448a8314ee3b9c53a4fa99f462aa27d3cfa1156d3e967d28fa31f3e2aaa7d2cfa115713e8e5508f7915453e865578f7315613e7e7c88f9b15393e467ca8f9115193e567cc8f9514f93e667ce8f9914dd3e767ce8f9f1c2e38545244f9f9f1a295a7cecf8f14c93e6e7c88f9715153e467ca8f9114f53e567cc8f9514d93e667cc8f9b1c2a384c5234f9b9f1a29527cccf8f14c53e5e7c88f9314f13e467ca8f9114d53e567ca8f971c2638445224f979f1a294a7cacf8f14c13e4e7c88a691f263e547078e0d14813e567c68a4e9f273e3c52e4f919f223e4c7088e0f14853e4e7c68a509f23297c7c7c97714b53e364b98a4c9f170024501800a9f130024500800a9f0f00244ff800a9f0b00244fe800a9f0700244fc800a9f0300244f4800a9eff00144d480069efb00144d380069ef700144d280069ef300144d180069eef00044d080029eeb00044cf80029ee700044ce80029ee300044cd80029edf25e44ba89949edb25dc4b989929ed725d44bc89909ed325cc4bb898e9ecf002c4b880089ecb002c4b780089ec7002c4b680089ec3002c4b580089ebf259c0054f5d92c6002a7adc95d00153d664ad800a9eaf24240054f5590ea002a7a9c87300153d463c480069e9f1e1c0034f4d8f0a001a7a5c783000d3d263c080069e8f1dfc0034f458efa001a7a1c77b000d3d063a780029e7f1d340014f3d8e96000a79dc74900053ce63a380029e6f1d0c0054f358c86001a799c641000d3cc631f80069e5f18f40034f2d8c76001a795c60900053ca630380029e4f18140014f258c06000a791c60100053c862c380069e3f16140034f1d8b06001a78dc581000d3c662bf80069e2f15f40034f158af6001a789c579000d3c462bb80069e1f152c0014f0d8a92000a785c54700053c262a280029e0f150c0014f058a82000a781c53f00053c0629e80029dff14e40034efd8a6e001a77dc535000d3be629980069def14c40034ef58a16000a779c50900053bc628380029ddf14140014eed8a06000a775c50100053ba627f80029dcf13f40014ee5800e13ec0024ee3800e13e40024ee1800e13dc0024edf800e13d40024edd800e13cc0024edb800e13c40024ed9800613bc0004ed7800613b40004ed5800613ac0004ed3800613a40004ed18006139c0004ecf800613940004ecd89c60022765c4e100113b2626f80089d8f13740044ec589b60022761c4d900113b0626b80089d7f13540044ebd898a002275dc4c300113ae626080089d6f125c0044eb5892a0022759c49300113ac61fa80089d5f0fcc0044ead87e20022755c3ef00113aa61f680089d4f0fac0044ea587d20022751c2f500093a8617980049d3f0bc40024e9d85de001274dc2ed00093a6617580049d2f0ba40024e9585ce0012749c2e500093a4616080009d1f0afc0004e8d857a0002745c2bb00013a2615c80009d0f0adc0004e8585660022741c2b100113a0615780089cff0ab40044e7d82f2001273dc177000939e60ba80049cef05cc0024e7582e20012739c16f000939c60b680049cdf05ac0024e6d82d20012735c167000939a609d80009ccf04e40004e65826e0002731c1350001398609980009cbf02ac0024e5d8152001272dc0a70009396605280049caf028c0024e5581420012729c09f0009394604e80049c9f026c0024e4d81320012725c0650001392603180009c8f017c0024e4580ba0012721c05b0009390602c80049c7f015c0024e3d80aa001271dc053000938e602880049c6f013c0024e35809a0012719c023000138c60028021000d38be002801f000d38b6002801d000d38ae002801b000d38a60028019000d389e0028017000d389600080150005388e00080130005388600080110005387e000800f00053876000800d0005) (ReplayFast.packedGroup 6 0x25f454985271521466e4bf8a93008e2a428ccca9121f62a4a8cbcc4d1f02313a8cacc891efe322a8c9cc971306464c64b898905fe32628c9c9850f2632628c8d19112fa355c1f28d54a323355484d8d56a31f36cc8808db4a107420c6ee913d1bb5420e4c5908313193f966fd8f891bf946367018f8b1c093fb67f58afb1fda460c7d48ad69fd73fac8c68ee91fc946368c18ad49dd32af4774897b00f62afa8c5c235130139de4c583f91ced46260ac81c90385461e4bf81cd006e40b28c2cc0304c230128c1cacd1f1a2b3a8c0cb2d165e17ec2fa8f6ea2ff332c66f8ce119a2334c66289f3197545f64bd851712e600ba8bdc9810c6a1cc4828517980e2019a8bbc97f037639b40df51759ef63db28b9c98d125e1a8448d51718eba1eda8b7c851109626628b6c6e90dce40928b5c7e7133145a64c287c90fa614748b08f6f0fc626628b0c7e122c1459e46b8a3b11a1459646488aea2c736642288d9aa2c31f947b7515f9002154c2a6515d92fa44ec8adc58b0b1a3daa8acc7df130540de81b8f6aa2af162c8944eff92fe1a148a78eff1edd45564c39153147a206a8a9c813130d45460f48996a29f25fc87e8f2d0d09452e4c084b5229644564c09115229b022c7b6514b9302056c88b5149931a244c51e891a9f9b0d347e65147847e26028a2ce4d1ca2082a8a1c8d1144a23628a0d13d131544fe4c6894b12253a5e1c38e97071944f6498898ca27725f42e7911d227317647b7513783e207cc7b45135925a2472899c5ab12f544c64dd820ea25f05240e481a6a25b09140a48210a25707cc03351298f321e6c7b550fba1f6010c4bf5127931611b41ff841aa24b262c1fd841d224711242258f6ca24302dc05d8f68a23f1fb43fb8f6ea23b25f42e78f130b95446e40a8986a23321fc4c55117848a08f288ac235047639bc889c2471ed9444603c80eca21f17dc2fc8998a21b22e445a88b3116e3dbc2f885f31331442e6cc88bb1b35442642388491edd441e46f879511a1441610589b5041d440e25482cb10fa1072880c8e7130543fe0a5905ca1fb1a044bf50fb808a14ac4c250f98bfa17fc4cc50f78d2e1a6c4cc509f92fe261484f8479210e0c840dd8e9521eb39b47b650f3918a22fc4cc50f19bc612e46f250ef8c623daa841cddb1bba420c49a8986a1db2f6435d86cb122943ae420883f1edd43a63ca88d0a1cf1d5c3ac898b094e0db2872c9d9038141de47b9076a1c71dac45590e1917a230c4cc50dfa0d6244a86ec7950f5d436e1928984a1b32edc5e650d79806092c60250d58bb6177484c504f930218b482750d38ad21b72868ca0d0ba9433e085897ca19b20744c350cb9e023c947b550c993063cec7a087aea18f260439c856f0d6241ca78ec97b1e3a3c642d150c5893a083a861c457132d42fe4c0894d0c5a1b7c79a90bea18325fc83489db205942fe4a690bd915228cc45650bb92fa0a8c08650b98c2a182a857c7e9215d42de4a588a8a16b371c7c28dc8a16734841ce8d22a16336646cd88c911963dba857c5dd10ed42b6086897ca15725f44de81069f1b02547c6897ca15333d468450a78c8e24043c788d4a14b35847c18d62a13b379c84e50a392fa0a8c08350a18dc2260284fc98508f20c9283fd07f1be1427683f8deea11342244c3509b90ce0f8c4c25099928a25044cc5095a12a174284bc97b0e2a163c2d350959416174a847c2cb211d424e4a6862d114d42464a2873712d1423e3b2898aa11b192c46b5073a0e62602845c58b0a993f664c189eb13161d947ec508986e227ac1b9508792fe11e481650859b3211346cd50839bb612a46ee508193061ebc51b87aca0ff37ac7c38deca0fb18d4453507b8e7241ca838d07112f941e62688988a0ef23943c788d8a0eb1ad43598f6aa0e7253431a86d6a0d7201483550718b96285c2e6506f8d621abc7b55063a0c625ea82cd059131141b67868f6aa0d7200c7b55069838a25fa833c9810dc228b436c50658fb21f6c4cc50638b4a285c2d150618e4e40c282fc943128e266282ec41f13d6108282dc9850f9628dc3e4505990a621644c39057867e0f0a82ac761125a21fa829cf411ed541464c086ad209f253436b504d89a2239432389010f1e234a825c4d111f2235a824c3291309411e356898ca08b3e1c2635043854609f2820c7550f5d39de4c5841b084639dc2248f6ca07f25fc0b184771f7140f64c0894f0dad40ee7ba86a70c26182a81cc98d0d4e24cc48a503792fe18c43405035829640ba819cf750c261924305503183de09f2817c39b072e3db2816c1bf12fd40ae3e68a330fa140a64bd8079050a03c2813c98d14522472812c7dd0fae3dba811c94b131940862d4897aa03f20d441c8f6ea03b16b44bd501b8222044c7b6501993ca1b3a80bc7f90ffa3daa80ac7cf1309404e1a483471ed140467058e1a9f7f3efc633500f9f7e3192806cfbf18c5402e7df8c60a0133efc62f4f9f9f3e2dea803cf9f16f140167cf8b76a0073e7c5ba50019f3e2dca7cecf9d16d93ffe7ce8b6a9ffb3e745b44ffb9f3a2d9a7fccf9d16c93e3e7c78b4e9fef3e3c5a64ff59f1e2d2a7f9cf8f16913fc67c78b469fdf3ecc59f4fed9f362b9a7f5cf9b15c93fa67cd8ae29fcf3e6c5704fe59f4e2b127d0cfa115693f8e7d08ab29f473e8c5534f979f462a927d6ca971f5a)) (q (ReplayFast.packedGroup 6 0x465c62a500ba01640148da8c44a00b465c6295003a00640147fa8b591ff9400e7c88b84a307460c8018ffb1fe62d5a8c1cf9117053f9e7f391831dd23f8c7cb8fe12335458630b86a72465426e84d83e512f945a637289850dd21bac37391690ed63dbc28e87cd22c245aa81ac985130640947b787b51e8640527e4cf790d223f2428d853a9d1b3a344c589871d123a3c1ba903508353eb625584a71f594b1e4be897f0e5e173c79b8682a2573dcc046912aa58b3dd40c9815d02794b0e141814f041d45963b59164a5833dcc2a7854ca57f3dcc2aa854ca57b3dcc0368066a577459c46b847f130944b67ba83fd028a04f28afcf7322bd44c61228149226244b285ccf7521714ae67b9809100cd44367b9912aa1ff262c22590fea26b44d44c651179302055c88b510f916622d4887910ca56f3e0c4228876a56b3dcc037834300cd4ace7ba819102be04f27c5cf8b12d14ac67b9908aa0c31c5483050919f164242957c4d111ad4ab61429030a55726344978914a5531a2c0ef8b2f165a17942ef91b9025225ea953c38d13de0e3a8bcc0c31ee6023c1a181f722f14a961c889bf071545f68be8982a54725ec2d38a1120394a867be844b02b207240a5817aa53f068c4e881a4a53b1d047c5890710ca25a2855d0ab219d43b6876898ca0bb41744c5529b9ef602b294cc6df13014a5e36d8980a52b1b744c052938db22602948cf810e894a3e1b68986a51b3ddc3a8528b9102262a944cf7f0f154a1e3e48984a50b03c44bd528387862622940c5a512f549fe2d1897aa4fb169c4bd527b9ef6162293cc81b130d49de40b8986a4eb3ddc16152739032261a938cf790a7549be7c18876a4db1edc4c1526b8f6a260a815d02b130949a63e98984a4cf1f2c4c252658f9a2612931c41b131549867ba813ca4bf0dbc4c3525d86e2261a92dc375130d49667c183f6a4af0dcc4c352559efa1912929cf7300cd4946076897aa49f03bc4bd524d81e625ea925cf71004949260e0897ea48f3dfc17b52458846262a921c4191315490620f898aa47f10744c5523d8842262a91dcf7d02f548e67c28498a46f06f44bf52359ef20182919cf750c1548c611c8980a45f08ec4c0522d846e2602915cf81056948a611e8980a44f0c8c4c252259106262a911c885131548863d68982a43f221c4c5521d8f5e260a7c4cf8912c9486e3d98982a4330cac4c252178642261290ac9171319484e48d898ca4233e2c4b4520f92262632906c91d1319482e48c898ca41324544c65207820a25f2902c10312f9480e2e8897ca4033dcc2a651ff8baa25f28fec5cb12f947e62e9897ca3f717344be519d8b9e25f27d2ce33130638d48be51db931623ac89e91189feb3fd48ed8b3716722cbc5968fb11f4a476c59b8fb1165a2cbc59c85df12fa2c6458e8b07233a2bac0668aec9f4b25ec08b8b17163a2c1c8ce8fa195d62bb40608988a3b7476c7d08b19162e3e947d08b1723f6476c8fc919d16122bbc7f391831dd23f8c7cb919b1fc22a044d68a82a3f73e8458b91db12f62c0c58391f923393e965808b071f4a46728fccaeb016a2bb2875cd2121d6348a8fbc38d205e0e641ca81d703b2265a8fac98d129a1ab48a451f3819203147b451f192f61c442ae9020a12f25ec28a9096a3df25fc0ab81c920d13f5e4bd8f931fad47b64be82a90076040a8f5cbb10d122eca8f4c33f205e0dda82ad0551315479e2008f68a3cb04244be51e3930a0c8419282d71c8a3db28f0c8f923bf235c51c88cea337466c54a4fa19f422c82841d0831bc147768418ddea3b73e845914ee99dd22b028c1d18315a147660e8869312fd475e47888d6a3ab260404982a92315474e4c3876110aa20528e8c68312fd473e3d88982a39b033c0fb91c4a39708344eb8210a3931d8440e51c79b7a23ec6df4e7d829a39f410751c59ee60d248bc51c398061bb460251c19a4220ec69151bf98061bbc60251bd9f6e3db28ddc98920260f2c1e151b98d22079c7b791b79efe3db28dacc411f5630fa8d9cc111826300c6028bf713ce2fba8d8ccd10fbe334a8d7cf8d012246b636b8980a35743ec294897ca2e340948b88f6ea353070c4bf51a7925624944cc51a59202468e89488cea34320dc4198998a33f260404984b523153eb648c87fb130d40f64c0857320793fbe324864d1ed53eae15082a713021cfc4be4faf92fe18d487e4f9b876a20ec4c34fa9864e26127d3c6570cb23daa7d9cf710a193fae329864f1ed53fb61c28d0c9cd339a47478f689f1f260431686e70db541ee83d89809f3b25f47e289bf02193e7e1cc8395132d3e56668833d19a546668cc8f951f3e3e747fb8b5f1f1e3fb47f58fb31f4e3ea47cd8b3f165a2d045758faf1f562bb45758b2f165a2af455f80d30b3a25ea7d5cac515b23eac5768aeb165e2cb45668acf01ee16c44be4fab95ce2b545728afb161e3eac5924feb9fd62bd47f78fb116153fb67f78fb11fda2c3c5938fb316813e567c88b88a3332e6c5cc91991f2a2e2a8cccff716b63ffc8038fa39f222e1a7fbcff71f463e8459391991fda2c427d1cb3d1f422c8458b8b1916762cbc4e78b2c9f4346645868b0b1f5e46767f48af0a3333fa47f58af69fd33fa48cc919d1f423e8c8cd8faca33b3ba45615199a3062b4a8cdd19b233225f454885291525466e4c2919b2332) (ReplayFast.packedGroup 6 0x4f2e2228996a7931ba47b753c78dd249ea9e2c2a5132d4f0e5f08bf6a78323948e753bf930a147c4809014a77b23949ddd1cf145e486a9dcc6e925294ede2a892009e634464798921ea76b143c7d94f359e6a3cbc94c53b3a3fe28548ce53b18a26176489953afa03e3dbc3ae9278a75b261c3b0893b22354eae4c1851511d648729d4c57124014e9e4c086350ae625548d65141895645029d2c981096a058c8ea53a392fa032c9d0c29d24094e7e4bd85d70aae40829cec98b26d24dda9b7d36f13014e6e91889d9245d4e6625b920ea72f18b494c539591fa48429c9cf8d011e47f29c8c8f3271f237446c538d92f600ac096924ea717068c4e981a8a713261c164839724b54e1e098812f132d4e162888fb29cc7443489b8f691cc608229c1c981048a055c9b24f2183123da2873d0e7130d3bfe94392651e8a3bfa78fcf1f1e424a429c0c3fd07f63da2886c34f017244329bfc14302fa49829bec6511202233a9bdc981048e022c91853799ede40943b59268a6ef262c90f92230ebe18647b753758eae4a329b9c70f26e3192c3855171a2e2260a9b7c5690dd242868508a2125294db625c920ea6d7074c0eb902ea6d322dc45c8f6ea583159c96053679f2625ea9b2c9812452270c8a350e592fe4394816513da27a48228f3c3ff23cd44464bd828d22214d8e4a68980a6c3261c9ad935700ea42229afc029017a0604925535d8296069a9adc1c9039a40ba9acc19f13ba06829abc1c9039a3db29aac079251d4d4e32588e522cd4436048806d221944f689e84a913154d464c6892d24114d3e2cb9200a69b0f3c42a8986a69701e44c353499e7e229a9a3c76313054d166978d312166345467b8d00a32f1fb44c1500da0124bb460793351f7e3084806919525e62fec8cb8cb1266e4be46088ffd19ba4ce48548c2519e2340c8078ffb1966332466f8cf31a0a4bfc68d93051a5e4c1c6a0930b1fc64c4c6b9907f1b02401c6c890111b4242748cd92e0a68735ec6c753419af6362a774cd6f1a9a3ba299fcd271a714cf667e8d16a67733f4688533999ae33b299bccab19813ff66558cc6a32f465c7fe5195a32e465299acc0918394b266048c22a5a345ac5f9500997ba2fca802cbdd17f13fc67f88bcc9f233e445d4500b971e2ea296ccf9117454b6e5c78ba2a5bf4b7496f8d3aa5bb4b5c96e8d28a5af4b5c96d8d12a5af4b5c96c8cfea5af4b5496b8ceea5ab4b4c96a8cd8a5a7464c9698cc2a327464c8059005201231c28c9d1931959402e967900b25a230d2967d2cd259e307a966d2cb259a302a965d16b25962fd28b5d16b25922f7a8b5cff122d62f3a7f8cff91fe22ee27fccf911ff22e927c8d0011f222e42857c84f1f0642ba999d09b10d14cc67b980b700de07f403351b98d16077c8dc508b900a15447b986a90ae2422a997c87110194cb64ac880aa6572564311532992c221b2993c9610ef14c964b086fca647257c49f532192be187a98fc95f0ac54c761f383d2a6370f9c041531987ce012a98bc3e700654c56247848ca107123c1684fe5897a10128c7c4d303d93fa626980309fff3ffc7f451839ffe2c748c1918f166940067ff90011fca2c7a85ad0b5210546468c89082a5c742d49715313a3224b8a988cd971b4d4c3e6ca8da6a61b365c6d2530b9b2a3692984cd751b0d4c1e6ba8d84a60b35147cb53039a3e34d2980cd1d1a694bfe68f8d32a5fb347469952fb99ea342a97ccccd19c54bde6678ce2a5eb333c67252f39fe632da7dfcc291f7d4bc66158fbea5df300460a52ed97fe3052975cc01182d4ba65ea8be89fef2f5c5f55199a3322f127fad19917853fa658e90009fff3ffc7f48af29fff2bbc58450119be64042803cdf31bed4b9e9738bac9f474b9c5d55199a5ce46645d75003a0062e4a973d2e71f46401c7ff8ff51fee2d72973d003172d4b968018b94a02337d4808507f9bd241fa841cdd921054b8e6eb9082a3bb37548ee52e19ba6477285acdb1216946466d790b4a33736b48cd4fe19b563f827cbcd531f2d3f8e6a88fe2a14b353c85291911ab542968528d66a5bf349496ecd0f25b733ec96ccceb25af335496accbf25a7464c6544ff398f23fca7fdcc771ff53ff663a8ffc9f8731cc7fe519598de40128c9d009232646546368fc318fd46568ca8c8ca327464c64d4fbf987a3efa807cc3b201d403661c900ca36b30dc80651979866402a804d2d12012465c61891b51885465e8cb8c50a5a3306c967cc07259b2fc4965cbdb25932f2c8b5cbb51fe32e847fccf911719400659991829f23463c7c890011ff22d545988ff09f233e445c0518f96363f965778b049fcf2a0c7f3518d95023f9a808d011231a3f94700518da31a3822808d011231e3f946ff518fa31a381a85ad0b51b8a463c6dd50b5a16a373a8cdd19b1b86463c6dc519ba16a37327f0cfe11b82463c6db4fe1a16a372a7cbcf972322357a7cbd0a51ad53f8e7f191911ab93f8e8528d689dd33ba48c88d589dd342946b24ff39fe63ba47e18c869dd3465464a4ff3a326328a7fdcffb1fe63f0c6424ff3a32a324a7fdd19319413ff67fe8ffb1f86320a7fdd19519213ff68c98c9ea00b40147fe8fc319013ff68ca8c8ea00b464c64e4fbf9f7e40148da8c4aa00b465c62c500fa01e40148da8c48a00b465c62b500da01a40148da8c46a00b))) (q (q (ReplayFast.packedGroup 6 0x3f147279204aa1354247db8e971ed93bd677a8f4120d9493e9a68285249e03d4429934aaa172534907550992fa044404491e4aa0f2ec45d981df03ce3db2a82c3e12a07024c1c351398bae44e2a80c1a11ce6068aa7fc97d233a284c8fc54fd841239d410654fb82aa4982a7cc091256946ae02391ab130953de72d8e55040d53d60c581a0a60b26344a68912a8d73ffc800946b162d46464bf8159039249227f8cf7d1edd4b664278857133151664c3945924ed50a68c68b9d12f650a458192d912fe4364a3f8ff0a00746345cf897f171650748018ba71775471e8e39190a7d74fac9824ee99ada4fac7744fe1a38e3f82852d3eb21494b968c692e4a32b4fa48ca5193a31a4fa47f39193198d3f0e9f48fc2a59b46347f392cd18453fee9f48ffaa5e74fa49794fa3a31a3e8aa79d18d20053e467f3918d1f214b9e8c692e6a5a746349f48fe725a54b468c68fe725a14b2e8c68fe725954b5e7f393e9231a4b5a96acfe7231a4fa496a8ceca9e33f9c8c692d8a59f46347f392cea9df3f9c8c692cd183953b68c68fe71fe13fe68c68fe71ff140068c68fe720013ffe8c68fe71ffd40366b693e9238e4fac806516ba31a3f9c8b58bf8a5d33fd49744ff79fea3fda989d1c7262542d68e390b4a5c7471c971519ba38e466a984cd6d26114c1e6b693069fc74fac7f14f97a7d6351c7cb54eb9ada35c2a74cd6d1ae5539e2c985951ed5423e42b8f88a68f4d1c8478986a9cb058493054e3853a4ab2a70c7112999537e0d08e3f034d53760c881951ed1536e230910111a953664e5827ca9af261c7b594c70eaa446aa6ac58d0ca64e12a51c9cb2945534e86b8c10a9a31be437b8f6ea99f49644cb54cd8e6a194438554cb8ede4fdaa64d277145e49caa63c7ff10023daaa62c94d298724b490a54c19d363db2a5fc987067e40bc84454bd930a14944829286a977300c12f8c04a9730e841d48996a96f2634356894f241d4e669cc84b50d5a2602a5ac981129a18d494c54b3930e0f2c84454b1965e177c5964fa195d62bb47d0859112f550b64c38cf9216650b2a57c981096a058c91654ada6d2488a926d10b1b41493e4bd924f136a4932a55c0732953091c10854a792fe0a6ca52c1632351500e2539402a9471a84352898103fe0a6c13e54a1997a3384a4fccc5293b3294657505793120f2c82b549b9ada4fac6bc898b197a32c46628ce119e6341468c8d2f1a823f8c6b98d81292e35f46b890a51a7a34ac68a8d0119e2526666e8ca5266d525e8e38d93286e4c44971919b292b41fca49d2e1213a520aa48d293144e46b2a47c8f7114e1dbca454fb18e661aac7d8548ba91652367d388cea9171e343c88f6aa79b23949e654898dd215a494b54879db23b44837898ca7db0f6c19f8386a333237c46c4ff5a31a3fd48cc941d173946667d19198a31b2d440a88b529fcf260c7f3942912f6145c8c653e9a7d2261c9f68982a7d7352c6a4948527d6260aa42d44312f5520e6fc9010a75f4ebc4c354818162062ca32547fa3d62e2aa3ec02908da51ee0a781a0a8c7062ca3154799e1a3c248fe5477806a009c925535d83924d72752cea91d4a0e329dfc9850fba4efaa3ad41f27123db2a39c94d123d51c6240847711b151be16d8397254951b63a98769251951ae597811716593d267a488aca8d31d5c88c546785c20f6c1c850339ed618cc8195465807a518e014924aa8c3480c77c91fca8bf26344a79214a8bb25ec2ec85132762283c93e53b9930215a49dc545b8bb617744cc53b1a76225eaa2cca1121993e4e7c9855d2111515e4be8f6f0a3a44ea77fc98512fe24042928feb1dfd51564be85d70ad2480aa06c8df2819514e4c1926b24da145c88081a0a56315bc958545192f61c7c28a9062a89f1c6c3919064a89b0b1ca22544b930a240429292869e97473c7a5921ca893145c0c5924aa88f25fc01f897f08fa058c0ca8fb8a88b0b7c93a544390b2260aa20c97d0ae641c27a4cf49114d50fe2f185e1133150f673d8f6ca87726044a693dea7c74f8c936543986663db29fec94727f950de6d08da3210a36246c6540380f2500aa1ac471132d50ce7cf9088a863300c3788c04a08b126c822542f8ad2419aa16cd012307345469550d3930240948b690d29f6315bc8d64fff9ffe3ec48c1542b805a14549284f1f9e3e3dbaa14d18d005a3f9aa13ccaf198950965d886951765508e0bf9418a8434a1471e9250a83f261c03a839b211150765d881d11765506e69083ad1a4550667b69357282f00ac9c554159afa3632a09c97d01264812a08c6f31edd503e4c3934712e60b3aa06c98b22024ffaa05cbb10d222ecaa04cbf7280f2f645f054059f820e42a01c14f0411500660186f31809442669091091a454ffe0a7923ca7fb23f47c553fb91ca234278dd0cd1e36446a9fcc98b0ec2237c79853f78eaa4a329fac2fd05f23da29f9c1fb03fa3da29f8c1f503ee3da2853c8e5214d4fbe5d8868b17654fb6634908f18d54fae6a4934d1a954fa6634934718d54f2e22393caa7cf300c37b8c04a7cb183491953d78dca4f5a9f1ca0924d54f864c2909b07ba4994292897ca7bf26043739396a7bb2cbc5968129025a3db29edd2331ed54f664be82a324094f5e3758998a7ab34149e9cd191a5d4f4601f935ea79f3ad44cb53cd9fde23427cdcf9b1ed9) (ReplayFast.packedGroup 6 0x4b9cb1c8ba6a5cf4b9c5df563997622ecc5cf89e1173958de67495f719cd548e6cc95231b35576eaed963591ee2612b19c595270958c68a0892d24b958be4c282d707223a7c824562d8bca17ac7b7562b8592490ab14cf0b1e563daab13c7df06662612b12d1412425588e03c828d041258864f18206ac3f00b414681a8a517262c9458a31244558767c68fc1105e0f841c3561b92fe060c7dc56198b2e16647b55617930a01041ef9216ac2b073c0e58996ac2741d448f52018aa64802b08cf6d222601dcaca95972b424a6ab07c8d91446233a7dbc97d07ba3edab06cb8b20162eec5de941d173a4b6ab05d027241d58264bf8feb21f9581e4bf85251f5d58167d5829b25294dc6399858f26e1580e7d387332c03163c38555ffab3a43ee6958d2d2382343499d51aba35643ec4be55fd8c6a23e445355fb9f6a3ee2afcc079041157de1a88988a757260c3ab93aaabeb531cac655f3abe625ea7d7c97f0e723ebaaf9c5590bae44caa20c97d10c25102af8c20f13760842af7c0771ed957b60ea81d9205d57ae8a095e0abd3300c12d8c04abcf261c92b89bb24b54bae49695e0a5df4bbc9758c03180a2fec5f789e717d957964c5892f22313c5e93e8f1725013d6688c8f592449578e7108e251f9a0b741ed8386abc326349048a2d24194ace0a392b2abbf25f458b8fa11ffd3f0e6688cd30fea260aa74c9871f3e265c24f925ea37b25f47e683dd1d2e46f271fc98b2482069c0d08e3f22453e5e7cb94e8a60f3e5c98351b5a36a3f0a7d1cfa3177d4c269738bc0a9d353a49844ff3a9d2360a852d0a51a4e34fa96fcee927d23f9c8c692de9ff73fec9f48ff3197157767fd8cb4a9d73fec65950a5a14a53aa7f1cd431fc556e606795b8abb723e4242897eabb303342cd897ca6f34de44c253699dba4da2aebc98d03f2542aa56d4ad131553862c794e0a89b0be41a3944ca6ab261c25393549f1723fc7c553639cca4d8aa44d489130151960579464a9971e34a6554c5a98a2632aeac3fb28994fde3ca93f6a7c30f6c9f055d38b1e1ca42ed919ca1cf1d5487355d1931a24b448a502992f60f2c814540fa28224f2a6ac79729a940ce76c9032aa47116ca9154c9a992261aa31c0bb28c54ae60fe80cf069e4ae27d8cfb113014ff642f93fca7774eec4c14fd99fb2503a7edd3671fb5402e972900aab9f0cfc1ed82e1071d57361a08392ab970cfca335491a9222602ae4c94b24193d2e4728f4aab8f1d8446f921cab8b1a9490455c3807e485aae0c92d1319530e4c687fb1296530aadfcd411fc54da69b4898aab7756ec4c655bd925a4832addc7fb12661a84a2f55b981a23da2adbc7fb131956d605f80f4ab6725ec05f9284a6d34da430c928aab63185c91954d58a425352ad7c981053605748a34eff92fe261477f944aab5b21349374eff8eda3bfa7c4c9391f1156ae8198f6aa17725f401d90baa4a7033c92950339daa3b4434f9032ab53030c0638f68ab4f25f48f289af219d4fae9f59306ab4b562cac78996ab473fe4a7690d9283a2e728d5d1ab0a4e25fa856c97d23ca26c485655a19c9a3944106559f9a565676a758d3d214943de5d890f71765566e08d85df12f956664be804121454e6e9cd8980ab2f396472f820cab2b395472d820cab2725ec8108a05226556467178e2d165e2cb49ee811b12f652c44be524d931635dc6be8d9326224c4c83f9483213a4b84926919aab1f33448ac8cd2ab1b1d6c946558b99a6334419b9589930a46c44c1558799a227cc6695585866e0cec4cb5159a2b20cec4c2533fa67e3ba2a49cd7f1b26525c9888d7726264d0c83f8da32925560e4cb8475039e40b2ac0ccd30f3e260aa49d19b292555fe8858d8d2afb35e46be557b8cae233aabcc78f22022362abbc1170bea25eaabad295143a4a5aab9c64f11f2235aab8c97d053a47927e8c8f71fa155be0c3818b1ed155b647c956b9fd6233aab4c2ff130a1e4c4c155679d3e3db2ab2c2091cae083aab1c98117da470cab0cbf71819557e2538079042551ae4bd8b0328d5557694b8a13253145fe8bf94a0a31346244bf555b805607340d54f8b8e823e2a889c245222555666018c05237e1bd44cc4e779316129c1648e76a367304c8d98bed17ed555e0ff920eaaab26147d489ed21b5425684a897caaa7252c89a555193020a7412484af012648ba890cf692242492aaa7d43128023dbaaa3c0c32a8d553613d8c18a18736646cd91632185534660194d11809552e14381a2aa9307840f28996aa8f023c929552388b23db44649522aa8b36846a08d911fc6550ea748d80aa830b5c1c8553f8e2623a47c4553d88b23db2a9dc987059254caa9cd205138a481aa9bcfc1254954d61c689ed07154d1e9a38982aa67261c92d89b724bd54c61648f6ca80b1dc4a02552f8e6646b284fc8af143e22a2a96c97f2a5a427a95fcf8d257d54b64c2897f007211e486d8e47210d54ae3d1911aa6cf01ec9b355298d4a24cc48f55279ef20e9c7b65525827e0914882517b9f1a024c8bd55239ef23dbaa90c77125194ede7c693b6aa3f050ca8ec28d0411427e020909eaa370ce44cb551983c207947cf551791ca236aa8ac9051fa551a64c594691ed54d8e73092c526c5544e7d59298aa230aa47dc550f9c8638f40d2550d82a206929a5c093240d41b603b925c9e83)) (q (ReplayFast.packedGroup 6 0x3dbab1bc14f2c6d499642e9264ae8f26144bf852510c2447477f5745a89e1ea4831574390a6535aba0d5932266145c0d0572fae5e3dbab9fc6a70d52535ab9ec7fb0ee24fda96ecd21231b0e8c6914fe79182231c4cc53e99e924f22774c985202a283493453858a464e12ad1c6e722714a268598cf6a1c343849445483a5c24272b84c28129b158de8a0892d24c543c687896372e12520ab76d7092dd959b6878966c9f435c247d095a2a92743c4a4952dfac6e3e84b8492dea5cf58dc7d0970925ce3ba49f48fe7231a4b7469c524da1e24932a4bd0f1292d526e8789637293550a67d0970928514ce6b1b9338a3275c247d092e723254b367d0970925994beeb1b92faa15358dc8544f919f423e42968cfa12e124b42965cfa12e124b2a96bd6372e123e8497392d6a9e33e84a7852cf9f425c2496754ef9f425c24a7754ed9f425c24a764ff99f423fe27ffcfa11ffd4036878963720194366b8490d8a2d75c247d0916aa5d35c249744ff5ae123fd45ea8beaa0ff43c483f509da1e24272b9dd63719e15ce6b848bd2ae6f5c245e85733ac6e33ca920d2412e6638fab9ad14124115cce214937aae630a240e581a6a75b214c9d6572f930a1dac9bc8a0d202943468689202a92b1dcc45752d58b1e44e42d753c98dce4f2275dc14524c1512e430944aa79f49049e792631d764902969d7092c6e3e8496993392b0e4b52971d0f125c65252b96d0d717d93c967929118ae57303c5ec9008ae535c84b32572791c2192c4685725a202068ab91c8df13055c864968079130d5c7e30b95e4ae3b095c4cb53b58a324ed2b8dd2c923695c664c6892f2b895c5e0a39666ae2b237c46857139cba3914ab355ed829e599aac3ccbb2b0e32f2878d0f11bc6255c6f250f1a1e226027fbd70917a63fda8d9cbfd23654236472908ca6d74dacaf68f9eae234084503901cae1f1bb41298980ae1b097c12d8f6cae1719540c2897eae132f1c0fc8bc8a9a726045f78bfb29a55c1e7878f0124ed465e668919719a55c1692289d724815c0e0909206adaf444c8e5534da69a260aa41cbd925d2435c9768fbf25e64be485492fd25ca4c245e98be517f63044612900f29d6332466f8cf31a0a346469795bf1f2e4c2c989907f29064274970919b1b423644aa18ff31af256744708d2b2c1a34545e88d012dd25b5c6785701aa863642b7fd02f24bd5bf632891e0adf7262c45b921e9e43063c79056f3a2625bcab7cd3372def4cd48ca533181220d0c99856f5a6764cfab79d1131eda01dc10856f18ed64052b77c38f13860e4284fcf451e9e427ab76cfa12a0e5644ad156eb9806093c60256e997b2435c5f09560adcf053cb724f479e8e3d4484f56e5851a52aab71c14b03495b865978b2d0bde17b44cc56df93120f7cb6ec0b325054b160a392c4adb7261423c82fb242d3cae7b58f2b09a24782a35cfa112fa2c5ca588ff8ad9b440447292c3029e0a0c0bf96cca0033e84800946a9f432bac5768fa1019a25f2b6ccbe317ee59827a1cf431e9a427ab6bcc2119b646d4a1356d5a9d633228a9c98710a615748a953ff931611b49ff56d38f2a1e5c7b556d1829e588ab67d36704115b36a6f9112ad973da40488386ad93262c46f921ead8f0d6c1c85001a0023ffca588b18ad8b4d9c03c9276ad8726244e59282ad831e843d19280ad7f195c91956bd915628d445656bb82a2053c88c53a793021ce49d354f5805253d27f8c3a7108e3fc2a81c4b52a055adea98902f2d6e3db2b5cc39b01124a9ab5bd123248d5ad604996acad6746d46068c20ad6339e47b656af9f5652d2b56c38713ea0e22818c28320615a36b46920ead5750b4ace56a9a05e51bc1c680891ed95a9e31a88b0ad4b0a74b51c1ef29b15a864c5814b0896490ab4fd28f1cb2496ab4ec68b23a15a464c3855d2d215a6e1ce881ead33058489651b5a5ce46d296fd2e725bd46569739194a01f4b9c80752f1a5ce4bc27dfd2e71f7d4b4e97392d2a5ab4b9c96a500da5ce4032b4bc98b094e053c92189fb24c55a56aeb94d8ad272534afe5121a7ea4482b48c9871266446ab47d38128195a36514920cad172484a2d4ff19fe23db2b44c98b2702448c82e568791ee2362b42c38d0716426c7e092689cdb39b473581a6ad0702fc4bd524b819200ec925568193021ce431a8569292155c64be80932ae155ae480956aacff058c221567d844e08748e5567b8722394c1c35449807e5122b3cc97b10a659de28a9280a42b263449987fb242945fe665917eaceb25f402093d8ace7053c14193f100e20822b38c58f0e221c2ab37ced91daa25fc2929608acdb340468d930327d64c2c989907f29064274970919b1b423644aa195bf1a5e4d14b35d1c11a19501e60891b32386501ab34c97d00823e72b33c4a7041159968a0892f0411598e5d886991765598686b8c0cacbf1ce431a86e2acbb36646cd88cb2a45596e6688cd31f2a50e29d7cedf1dc64ebab2ccf7f1edd595e4c0829d245e39bc8c55655a6ce4a02b29c57123f959462908faeac9f09241218996ac9b1a9c3548f6aac97334488f8cd2ac93261423e8041242d39f6ab28e7d1ed9591e3199232a8e71a84a395645abb6117446b564388fa2612b20d5f7241d58fe8a09212ac7b024c1ee8386a56f17cc95b563b8be217dc85852e7985e0a3c6165309a612) (q (ReplayFast.packedGroup 6 0x4ce614d94d8a3bb18b446590bcaeaf15a4bab4fe19fc2477484e569582fe0a0caed898d129a5a548a4913503661abc358898b029e069c4c191012da62362b7cd6f926713cf679e970b12fe47844c14eb5a28224cc10792431d6a593a7f8c8491fe140de4bf8feb206d5eee4bf8d991b3639ec464845903d65eec7b64f3d85063cf44c496a52f1e4c5c4be979f0f1e260abcfc14f131a25fc141897b2bb6236446791010c9e260c42994cb2722238cab5915b0aa65d04bcf90d525394c5e4c595db262e1e3c4c15317a332260a75bcd152f3b336cb9d8d00a563085c10c8386af1f5e3c4c2898d05063cf44c481ef29b20a4c76695db0996236488092b1029e5e74a6f81a703423adc243849109164c6c98b931d1fca260c46f9315069e0d3419f952b11ba238c46f95db1d6e121c2458fe50912463c2489317029e4404265898d12fe48348be8e1f08065c149e78e7b1f0607ac3469098a62b0a0c0a781a129be26241ed81ef262a25ec429814f0342069ca6f8fdf22fa0f4470f8e211d52100c8a68e7b2e094c56b6182fd22f954ae8a08933041255947eb52b1931646644c1578f931232f44c68dd1171653cc9848ff72e722c04800960d2e6e2f9c9778c191f7e0a0c79e96a5162e25ec4be94b12ec22f8c8d98c25201e3fec0f794d91d9a435c4bf8d371a1a576c6d490ed029e5e3c1a7833f19ee260c4298a390f2a1e5cab98f6b0aa6456c9588bef2db230848da95dd19924bd4a5090a92e66341468c93032eba35e49f5952b228224cc10782092aca2f641228fd72012020499a9315232a121ca4d8eb329be5d9aa95c98d12f6214cbae8d79276237446c492092e7e446c5ec87a3201257cc99a90b1232a5dbcbd6578f931226340f7828329b22c04800960d2e6e34dc60c90d7171653cc984973917ce2f8c8d98c25201e3fdc9778fbf1ff643b4bce814f099655a44c283db197a0a4c76696a512fa25ec6d496c32f1e2fbcb6c8c21236a577466492f529425ccc97d952b131a07bc14195d1125a260c3ca87971e5659342a991d306d257b2a95cd79130628e43ca87972ae63dac8ad85532a564504499820f2f36085c74b8ea52226265c75994deaa5725eca2193b11ba226341498ecd1b124824b268ca52f3632bcad28cc519b65cecbd690b1218657cc1e2952aaf873acc75b81a69fbf129c1af8369071a085c109532799a20ccc669576fa9325ceabaec92d2eb943b665e898d1ba236246d4898b1aee44d4885894d17de5b6461091b52bba332497a94a12e664becbd6973b1306526451c9055232a43b4bb7553d8ec25b22bc7c22d2f1e5a4a79ecf3d2bb654f4b8588ceaa7b26044c6894d2a7a07e48a44f578a364742a9ec97f130218d4aed898d129a22b479e9473931a2534141920d11b251cc89a91412202262c0a792c3034e490cab294df1cf254f279ec97f130218d414189892bb62634b49894d1e9222b47788fab2c125c2c79e8fc1131a25348a4920d255e44d48f0906f125244047ab88ed0f3623bc9938fdeac1353640fc91489de326044c6897f2d263cf44a68635229241bc3588ef12c115f064c6894d22695efebaa8f7f2a9d5ef65d88bb32a0e5eee7bd8f28ae572f8cb9557b99efe4602b95cbed2ac62fdcb9557ad9a1a341cbd657b79afa3454acf514d87220e3416b914caf6b24b448f57b3984246d2bd8d0d917c62fdab2bc0932cad5ebe580897b12fa2c5ca5892d0af5b3464981934527d656fc98595431b225eae6d0919b25c55ea610795eb26c95e9e16b9048af4b04944cb579faf3e2632bd1c98112f6069c10381b3035e4d9c91697410126516c4be529f839a390494f57a18946265abcfd0d528b6248c9064fd5a3563f52bcec98d09720864906914112664b0abcdc1ef093a0924961579985ba49d2bcbd10111b15e565c58d2b21f6506cbb293392a0e4cdc967d2cf23295e4e062808f24095e4622c845b1ed95e3e7e08386a2e340948b8578d91ee466271fc98b029e38fa8eccbb30d1a47644cc52899a06345487d92891a555e2e31995b0af13192ca8b52c18b2e4b02b5fc60f0c525afaa39c93328e55e1e0499538af0b4cd499f91952f024ceabc1c98b0ec2237c49d9118aca73294969574792fa25fc4c297470a4a2184b295529929654a2bc0d33726715dfe3aa9520aefb263490495d12ef758dc4c54effaa7225f2ae2c98d12665712bbcc97f130a25f42928a1710c25de42c58efeaef315ac8fd575ba2525d6a958d06f25614b5e4be88610ae6480a973d2e725ae34348e0933eaeef4e0c88a577592824832bb9c1ef2bae2602a8bc78f2a2d5dc614d8980a6e31ab49b85705ae0a262abb0cb9d2ec225fabb7d00926695db6327862f2b615d86a789760a75b15749d6576b90a61d8490e5769a7d64c2aba3d74713095c3eb878f6caecf506c7b697659a420e9c691576391be1e3c46d5761a1b251fc7d05499997a32c46629498a8af218c9085455a8aa515aa93cd211a46506ca939108aebf154c958575d8ec2446aa56c98b1dba3b8430c94acaeb71d6c3b7928caeb312e489a4f298d161a447b7574f92fa2614ba78f292cdd5d5e7718ee1227247fc5069454aeab300cb868c04aea71dbc7f55751942a47faba7c97d130a21844bf852523fa3c1cba3d1292e8d5d360a19260ae9725547e85171a776144c8b857499ef6) (ReplayFast.packedGroup 6 0x4822bb8d77123ea26047f2898513065bf44bf8989221a0f6c24184752bb6468c4c5814f23be5c2cae2828d222a55a418993f5077a23640f896ef22025b9c897973128320e9475197a0a22b26144c6977123ea26044c196fd12fe26cc4c483db090611d4aed91a31316053c8ef86590cae5c2cae28fe5051a4d7c88a898d130a47d44c089b313124d7c1ed848308ea053cae2828d0f2a5b4c83a936d2e6a556c9af898507b6053c1468ec12f4e278c0f89137040e3f34bcc95e300e658bc203822728324d5c91d57a7829e261414696e7041e0914b279419065e5e9aaadd55b225e069cbbe8ef1036606bc1e0834d1f9e44dc7318597257e462a88ac8d92202556c89781a72e6206cc0d7911503f241d4b7397a927ee50641248fc120920cbc75089971d7e490a88ac98507b626049b697351de2490c1a69137222a0b5c7509048af43490c1cf97a09de34db4b9a962f22263db40398206a6330aa47e757719fca0a34aed8983131202fc8ef97732e1609f4bb88d371fca260c4c480bf2ee60a34aed91df2e1609f47d584cb130a0f6c7638c19197a37446c48d0d171653cc98497391fee36a44bf8b9d0c9e194c98c95db130626347f2898923be25fc329864f173a34dc05f9773051a5c2c13e8fab099626141ed8ec7183232f46e88d89171653cc98497391fee36a43ca95691de25b4c82b90d71fbe0a4c67b897d162e577cb0692db2e6e2f9c9778fbf2f82053c7528bef29a630948078ffb23b230645c594f326123fdcb9c8be725de3efc7fd8cf721ae37444c68d0d22161d84ae8892d2e0e59347808bd92f365ba4bae95a51842214c97c91b51606329485495dd195e45fc662973319b63414b9d8d191a024d149818d152b7e3e5c985931320fe401c808909d25c2466c6d08d911fe6567469597952f8e34828ecd7c31d663e0cac592f921524764b2696291e0e2f64b7396e9184246d4aee8cc92942465499a900921b22ec4be48bb2af831e5451c897f131a262c82a95d12f82432ca69975d184a214c8078b031ff643b486c8ea92ec14c668cc88d928e6262c88088e311ba26045f7814f29ea537c0d381a121ae3f7c14992ed2f8600b44be95df1f7e121c652960d25b6124424492f32e6e4c648c78be729a63f54bdd8c25201e53ac66492f529ae0c4c18483bd19a25bbc66f8f9f2e6633dc97d92dd1d6a3b5ca3693f72c165e6c878918d132d535eaed91df2e163f7caef897d2ee60a3413e829311ba238c8cc898b0ca6193c69b8fab183232f46e88d891a1a36a482b8cf721524b7476b946d27ee3f048248eb52c165e6cad2899721e23abc6905771ad2a5dc2b05c98d12661adc35d86bd0d72582ca6494d7128a250444988a310961e9c4cc8fc90d1a495478f4eb5a1ae262cbb98c191d6a3e0c8ec52dda1ae262c4c69773183232f46e88d891a1a36a47598f832b164764b2692dd21e15f2633792a9237247fc2eb9428a3b332f46e8898d241245244998923125225145ec96e9184246d4aee8cc92942465499a900921b247645d84eb3931a3ad44cb964d2f353ad60a7898d24125cd44998eb525863accb2757c7aeca2cbc59693dd108e5f167be962c9d4b26344a6906f22913aa65d892a9176551ce4c69773129a18d4a3988aca3d301e48f453cf9ca2397ca9a5569aad22622900cd011a293f7e05894e2a9333484691976707560e8caa454a19af25284b998d051a1a346498193eb1b125264a4d973b1a42348ca0d97ad109259728b8c85322e15e363c7978cad9b278c91657a3930207c40ae91d4ae0b5e446cd52c9841627441064f3da1b22f8a7f2cfe5283a3cf469b8989171653cc9848ff72e722c04800960d2e6e2f9c9778d892bb636a44c68dd123ea57144c08bef29a62f64b7490d725e2309c8078ffb13065bf48ef8b9f0cb24b6c86c9009259246d4aee91a3131635e40a797050f1e46c4a6595792722236497b907511c65cd492197a31976332466f973325f632946578cc519b65cecbd68d9b08b25b32b82d5db1e7a260c8ef87072bb634dc79e8fe513065c145c594f326123fdcb9c8b0120025834b9b8be725de26348fa94d325e22fbc4c095c52dd2309c8078ffb21ae2f64a0e96fd173e4b6c86c9009259246d4aee8cbd19924bd4a50973325f626148d1898b029e35e48ef970b1ba236246d4920922925cd44918929128a3f7c4c483db23be195c4bd88531a6e36246868da92202236465295690f2a5b4c65794e70aa648046628f8d279e336cb9d8d072f5a34646cc8d9b26064d14465845b27d656fca939543292e35f4ace8d2b1a2a340467b833f071a0d7cb614fdfa4863f7c12282472cb632946578cc519b65cecbd68d9b08b2444c14194de9fbf47d44c095c52bb6468c98a898aad9b07bcb6657a3931a1964a6590752292251490489230cae25eca738fa724023e348fa898126da5c2c42995c507b60c7c14183892f46537c7519112a79f25ecac093390e1a4a02b82d1f51302477c383936ca34726348ef86592ba246643ca9074aeb72634ae886b50d665d6c8d1517da33223648809262aa5725f458b94b122d55d6e32b975b1f4d4c560f792c29fcb3cf44bf96fd13054c7686c9008af3f0cfc98bd02f22994ce66688cd31f861fc44cc578f9a42348ca0d8ff09e7b26241418f3d02fe5e3c0f79338af1f3cf44c496951301))))) (q (q (q (ReplayFast.packedGroup 6 0x2fc90691491d523cac89a91e122823eac76a85530b16262cb6890f30c56438433993af104645728becb0322fa2f8c6e894f326125ce45f38989017e0a1cb9e894b18323fdc763920d0996452475491352aae4784876914112663eac1368293131635e4329962917de4b0cb688bd92e9e5e6c0a790ef17ee33dc86b83db2b4a5f0c652964f078e425433991ff270e4e34889832f29ad42564a5973d12fa478432990ef1b1247046d48fd3114e32f4416909528c24e348ba8d37201957464c6898312fe50a44c495d11faa5cf44bf90ed13015746aed897f12f62624b9e894b12fa5744a6a979507b625fcaed8ec7241a272c8a48f2b226a555c8f0914112663dcc4c5970b2586053c8188247042e0a0c10482192f86121c248931b1fae0cfc1b4836525060c4c1c954d7873e496287ec97f13025e5431a87390ca6148487e4fd581960a74754d1e12e1640c2876d1e10ca63a92877c82f0ae243bc45350e18c5625f48f086730ce247fca2b91fd0bb644e42ee882d0eba427c87050f392fa252c4538f49105a3e2c8799094af9324a49065215ac9a4852970d40b22e943ce2ed91390bba18ac87996bcaba325f44a589852ba21dcc29288611fa2499c3158631213e44e497057c7930a44a4ae8579593024e9c83795fd92aa1dc4afe52e18f3244a484ed15b2e0f15c484a55d1930a1dcca2553d5ae664f54adf5183a3063f8a8ecc1a713560692801d0032e6d5cee66e973aaf83237c32b96d311b13afe80d95a69d4332bc7f2514f8e5e453abd4d6e918194afe4bf8b9f283a4b4a8c7d18f0721398e4718723211d3bc689c915b226559be4bf87392cdd48fe5978121165945f686c917d17655f165978b2d2f8a4f72922c98b248a274c91f577daa923db2a64c55b10925322759cb2f165a17b42f79098a4cb26144a0872f141641949329098af4b2cb409197a4a49f4f2436a86d31e91518e9b793df1edd55b6319915aa2ff4824499898ca3a7284c7c74f0b9efa596abdbd45b2e214c6698c897cadd3470c5f7517d971645f2b76d6ed232945d66cc8d9b2162116c22c9174a86b3dfcb165241a302594abc3d78712f95c3e6018c05049e5c3ab6ec3dd2db93b061549204aa73024c1549538acc359844c0562f88b24912a68cc03180a5344129824f236d5eae6c89497262235f46bc910b2f553b367f98d90a2d34f5c42e9168addb4c7499a578b8d3e5e2a8eacb011716475486c8f7f2dd95cd63b794bcad5b3f04b5654299306576ca1491de9fcb331488a5429a85219444c18fe512fe11f44c296432bb655e43839734a853260ca1495db23bd50a64c1942913025c2c4c481ef05063f9460c96a529b23b34149829b12fe577cb0697372c5e132c4c5814f2f8635e486b8b8b29e64c247fb8bef25da3efcb9c8be729a630948078ffb0c9e12d4aed8ec108623f92760cec1248250d4ad28997194a44041ea94eb25ee23646e884b51a1a36a43c796d31a6e261465e91a305c23324b74975b19be308467b9733236a42a46828caf25fa346466293eb1a5e336cadf973b2a863404bdb9496ac5f50a44c090d7171653cc9848ff717de4bb460c8fbf2e725c2c1418983131a2624b5295df2c1a5cdc5f394d3184a403c7fd81ef29b20a6c4bf864f1d9a3eac7f284b52bb636a446f8761125a4664b5d878f2ad25b4cbe18d37130a32f41ed962f12f602fc6e893512346132c82b8f011e0e3c2cb748cf723a6446c61096c30f3a46d46698ca52bba4be465790a922fe3314b998cdb1a0a5cec218956d28c600a48d5924f23fe04c49c3964f2f363acab17c8530aa6446c40f89f72b955e9e14e90309d83262c24e8447247d38feb9590d71819590eaed91df233219443c79642acdf18bcb37543593163484691941b07460eaca1a8e3eaab7348469197a187460eac4cb55eb867e3e7c953575b867e3e7c1c8542993063f94aed92eb1316053ca14975b2bd5520617e9480a2fb43647d092a9176157aeaf5917caeb7576cbcb975aa853260c3ca87971d495eb67f591deadcb440446c57bb984a403ab1bcd991176366ab9ac98b029e263490497352c6e10949214ff1875a3fc2759cd771a1a34649818d01268a3454adf8f972a86493421e959d246234ac1bc8d20ac87590c4bf54e39f4e235a8c7d67b28e7391cab3522d97765cda8eacb0112f62e2c86c8fa127de4602a22c1872d315b2e7e696caaadb12d4ab69444a6db0a7413e575b884a57848a09242a5d74bac4c6556d82865392a22c2e11f9a5114b655771a3722eca7f2d5db1fca0a344c697712ada47d4ae2975b1302262c0a789832996477cb7e95792e1619647d3897f034e068483a81b3035e06dc9b6973523aa278c103922d26ce035406d8f8d269e3e72ab6d7711306532c8d8878f1fca262405f8c191ba20a346c48b8b29e64c24b9c8ff72bb636a4bb991df233255e476384cb2e16262c6bc827d029e5f0c0d094df034e06cc7408ca512fe2e74243956d0ca651cc2448d3713022fbc8c790d729c63accbdd92ed12fa2c5caef83d5078e3efcb0692db25e65cdc5f394d3184a403ca7592f723462f64b7496e5184246d4657917f2e665eb44bf8ca5198a3ff465d919506224cd480490d91766541c954839f2852038492c51d5a3aa462c104897d1f1a4d9c9a757ada5f65eb488accdb2e75468e4c689330d52) (ReplayFast.packedGroup 6 0x5cb4b8d558dada656347b55857a7ae1fac7de5855931a24b490458278fe2609aa8ec14f2a39614eb8e832f2a3560eec1d898ca8730cf4a1c55df828e3da280bd0172bbd4ad686d8e95242d60b67d5982ca2fb4cec8be52158e6648529c9d39325695fce1a697f2b0a30f5c90c584fa1524bf2c26c4d11311612e0ab8f6cb09358548d45327a2260cd4b27551b980630148c2975504ae0cd4a8d53c5852a4f12be5d1152f964c9c7ca9847aeaa5bdac22cb2f0bda2cb2c21c573130161061ed804101260aa48f9810eb07f26343528933241160f620b8413220960ee4a59148b07347e450c91faa58b3da489b92c4a103214c28a9080ac031c54b005837931623ac30a9054b06b0aa44c05833a3e64a0a75bd59d1d6e34aaaa9c98d0ff6554ac18c98310a66072aded5bd131960bec158206a7c74f8c4c1582d9f3219e47dc582b84ba09647b65829889e48e2c0fc97d00820aa4c0f58278fea2662c12c159038d608e949929714562602c10d1ab008247f2ab0cbe12ac25eca795c97d22ee3caa749ce931d32489ac0dc24530354f9631493e4b03f25f41f09786b03b260c28a88e52da64872c0dc14d220948a63ef832ca03324ec30b95b10aba1c447cc901924516066606900eacb31bc4b2c970caf4b3e9c8ef5795965e2cb409095912f2a5e92c0bc8af144222aa8aec98112aa4572b05d4eb2c154f56aa18cc927a9605620a8d78a7b7189c30893dab0271c24467581192f6144c2ec927ca14342844c0580f8ae64a52a2ac97d0e665152c06d5971ed9602e8328ee8b013129c8f45807931a1ab44a69212b00b38a47138e2b2831600ea2196c2b003337cb9957ff960225ec4be8b172f5e52c4be157fd8f1e4662be1d6f723865f0aae8c4632ba15fe6be192d12ff15fee8d88ca6aff3470cb7b57f185065fc2a50d4a113155fde99c8f812b495946b28897eafeb13444c44f15a35a3c5494c57f385f25e6279ac985197646c4bc04f159e2a3cd2bf8c14f034d5fbea0097eda9765dc29e4cf7f27915faeb2d8f7b2c955fa6a6a8b02afcf25348a4517193061e3c8b8577b925a5deabf2cd012b4a4452a3dc28d28f53cd64568f491e6a3dba8eac97d16324752bf1d767293200ac0cf57e19efa4092befd54f20233de4baa569190a65a4283fd07f2021433e04490ceafbb1a448e85417aece5264a0b57a5af4a2cbab74d71b2dd24b32bbec3a72ef95f6e4c2902526f2147481557d9ac2a06a2bebcd2b1fc55f5689c9710afa70a6cb5157d1a5123f8aa18d43123015f3eaee8cc8a7ab337c9ea57cd9a5a3f8a785cf0b2c9547565f6898117b22e745c58b0120024b6c4bd91d512fd5d3e59790f9165947568ea90092e9d5f2e6588ca527193c7e7c69072a4ab18449194fc98c6a3d22a4ac94b2929446e2a9911aaac7558cbd9562d965e58b4596518d994a5e02ba7d6f7286252ecba78b2f165a46040908f7f2ea943c67ff92daac17332475accdf2e7141c67d59070a70f2cbc9c38b2ca5bb3eaca6c4fd78d3a59c2bbec3ad07465df284acca5271957fe99e95fea32f2e744bf8b8b222a4e348cb9327212938fe5ec8be1200a38fa98dc76d27ed403668d8d2ea3db47cc8f6546192a6515aa6bcbb103c62eca9c6cffd222a5cec8d88cbd266d4256bde92cb2ded5f0e5ec92cb2dee5cb4a77517da67e42948be571d980630148c2971cae9f2e2cb7b94ef28025dc6bb88bb0a5f7366445d8d9a9e532ec47948bb2ae8b25ec3d39744aeaf5d5c4be56739c463874b3955f59da63b64afa53718e2a4dc2b5fc6a32d7d4e163c8858d27093fee2688988a5670ff40fa92b2a5e34bc47fd4fbf9f7e3fea979d2f125e5401e7df92f2a0ff41fc8035733ae664beaaabd7331a0d5ce6b998d049f473e8cb9c5309a6125ce2807cc27201d5cde5de97369d8f255c25c8980a4cb1d049325741ae8225ea778cef112f547a61e591e8a2e345c44c1573f94525cfab42d5352d095f26be4898ca99353244c3575daeba261abc9d79312f95e2647b9788a897512c4c253af9dca4eba9b4cee126d13fde1cd84b5067e0f6c04582e1072539de7178e2b1ced4656ab48302aedb1a7cbb653ada75a261ab88d71112f54ade42692b6ac8b4404b22544d87f651329b1ce6726c54fde3ff93f6aba7574c4be572ba35625e42964fdd82a23f72bd4d7a92e554a26944942cac533bccb145335a66a46528aec6332a5d50d65978b2d286a4f72870c1512c193f9e7f38d9aaa5f26042b9952eae7b1fbc93755d193065744a1495db131a44fcb9e86b51f4e477a879c2d324e93cae80d8fc4a25701c4895574b8c665d2a754c18102fa3da2a77d4ef23295e5622a84531ed943be03b929aae0b5c146cc52158d3a1c2ab6ccc0d2e355ea6bd496d8a2fb3fcca4951b582a20822966d2cd236958364c588df0ec24462910d26b14724882b4ac9810c661a7c94b55d1931257440bf969505365a8e14196a2ad2b2624ae89695130144ee7778f6aa4f715ac93d51618c624582ba8c97d22725d4489d55dfada65dfc7b550ed8e82515a7c4c85311c63e227ead0d9200943f680497bd21b14cd696890d726693e263918f88aba325fca148983131a574487e8fd52e7a43b27eac9811faa262287ed5db12fa43f4aef960d2e6e2e745c592db162e25fc8be894b2e7a25f4a6a921521de5e5442997c91312)) (q (ReplayFast.packedGroup 6 0x54b44c2572f930a4dbc9ef90d32e5d5d264bf91a9136641a2a12d4252e92541acacce71246d655e32388f911ad6556323818d0c9625fc14d827cb2a7191c8258988b2a343ac7bc8f9aab5b210cad6594f930e0f2ca5f5787853a5e1aca6c4d113115bfea7e96feb0ab26343ff9854b29724bcc7c51b580e246d287fd0ff319965267b799479efe4d5aca2c7dd2055650e7cc9490b2832174c51593f930218ccb2386c1253164f62688988b277450490954c5abee0cfca628986b27326141f082e12c9164de4488d88b26b5c2caed8a2530b151664bf8181055200ec8f75277a4ee51649b39250a0531c1cc7c5683ad0640a2c99c8f72929610e4be8fab0536610c8fe518b91ee233ab66d6cd231564c67698ecf291b23dca46592f886e3ee2af2d5e5131564b64a595c91452483ac95c28527e209f2c94cd013141649eace90b31a556496b94920ca1df022c87757b5929e1fecbda58cd93163db489198ccb2473e640b191acb2435c2c328938b26b625fac8fc51724d56476b1d8fe6b237566c94d5919896a5b2a751ce9b1d46490ac8bc98505ae638474f9915adde0e3c4c08f8d0e664142848c9032121644e4c5846d21fd64462a89710a123219484854a592fe11dca5258bb930662ec936590f9f821dccb775403851a500ac86c3cb28e9642e0a581c923b164264c694c72b89641e4c6906b227d64164c08e2f1c4e07bc8a5590383de0a14a5558bd894e62f2c80d0d728022602c7fc5150e2a16ba7d6cfad13193e8e7d18bb1261253cc5c589df176563f64bf81850cb55ea64c38345100d514e4c08957097540663519018ac5758ac4c5584bb09625fab74d6e921b1580e3569602a7c74f8ca2954eda9da5ea2c4ad4ed31294b5676e92d4af975f2c4c251c583e64712c7dc6a529c158ce7679632b16362c44c358adb15a2622911d22313156166c2c897eb0df0becc375691ad22261a7ebc7331fad5dfe3fc977eaa531feca9458f9931a484c51f9208aaeb55d44c058f7923a2632c53d569314d617e7d5985eb07360e44be53d185fa4f42b2cc6f32cb163d63ff94ca9cc724ac73154618e7a51827cdcf9b1a415726ae4898ca1bf3b4c76c898d1296437ac79ce2b1c4e541aba0ce311c5a541ab09c2d72ddd57d64c59715233224b432c953d11162234afa9612a71f23c49c75021a0420a3cba058f192fa0aa4c72576391ee5d8ac77d141125e5c84a8f58ed896612bcb0a58eba05e5bba9d0c0932741471604891c4a87b48f4a1e81a6b1d30be417e93f305f24fd4ab79698b1cf486471d9216b1cb25f40498fb69cfb053c14197731cf9638ec4e9610a73b262c497939ca12b42544c14fe39f3e579a87dd0fb1fc55a2e493968aad6346a4c5b96b0b1c3261482489b32431637e4809516b1bb20f442d90aea24f262c253898b058e449ac6dc11d1ed9636617d98acb1af261c03c989f251d63560e891a8b1a726242688da8b1a31f74938513b9e4e44eac67c3c9078a58529e5c3c9078a4f2ac66c2c924893c5e3d490250f4e3c5a91dc245039248eab15d7912c563db2c65c14f094e5884af64f9b9a46506c7cd58c989a22622c63c6a5125e484aa1ed4df2879631601c902ca30f25fc1519186b18725f41ef80411e814f6e402880327b641aac60c98b07f24f2c82e58bf930e0f2c037928eb17b01dc10558bb940e486a836c987093e0edc83656338f2e3e9cb1958b985320464915583393120f7cc19584ba1ca46a401c984ab16f46a471c8fb8b16b0a340a7947b13ba067ac16d82d3167277491b58b180ee62be1cd925cb15b0f2cb6f58ab9f323ee2c54c8df1305476e25391daa8e75a7ca39925aa447186c4979222b14f3f043de9216aafb37447f995532afa525ac52c0772591628e4c093d70d3a42829fdc64b27f5628668d930327d64c2c989907f2906466c6d08d912a8656fc8598d2eb13f4504909589d83de0a0c898589b91be450ac4cc7572a4150c6bfc94312ded625e7e0877307156256bd497b2b12734b4ace589182ae46a473c9364b11f4dacc46d3472bcd622e71e8e35240d62267498f6cb10f0ce4aaa50f59c8e43d2c42c32f2c9d57e614695f8abcb186caf2577d87565df2c41c9870736396492e50cf92fa04448675881acb60934ad24e4d93021ccca484fbd92fe060c23c98589e9f0a2410751279316053c8934f459e8a3d3c4545857b0ae1fa47de4e599cb239341c6587f9cba393c1c6584992fe05fcc24540797c2534c5fe9406b0fb38b47138089205e0e32b63c3532d8d61ee2ae8853103d61e642a8982b0ef3f34a815875a20223940d35873930a0b841ed9649011e4fd2c38c6ad2fcd54f6a9e898ab0df55a4c36d715130561ae24e982eaf5340049728ba7245a2f8c8b597a921b161a66d092e3a3364b8ac33c97d07be032cb3a5865912e36229eacda129d64f546c858638f5249f2789cf1321414b5676f851325a95ba696596e8a9df2fbca774fe79fce3662760c97d011a3b02962c06d2a39479e8f392c49e6b329479a58619f3246a291cc339247152161e69484b0bf3e342e29204aa172634356950ab0bb40bca99585b871a426c943547d851a51f2c2cc1cd00724392b71d02f26b65b8a966d2cd13055cb626584cf132d4b363c7910108da5a1a71fc94d0ad21b8a86cd00125ca2e9c91692db21b238fc5ec92cb259a) (q (ReplayFast.packedGroup 6 0x41aca5b5a2d9f462f647fa8be525dd63de8a098f6a93352640ed81dd2ab568ae21c8386b41f3b1c9094e3b9c763db28e9d1d32e5d4a1647b9198af87057c89652cba5965f0a79acf35130544ae1a4912aa69b25ec9a692849d8325f41ef8ec0aa2b18c4a8a577b930e4d5c164977b341e0ee492d52379f6a576c4bf923713ba57eac16c97f1f563e64c165a2985923a8c92f5a279ef65c129fdd6d327f553be9fd8982af875f0ca774ec192fa010476058adaad21e3cc568984a44348844c1595981fa03eccac901aaa3f01e4a8f51b7ab2248fc8db9180aa7754ec4c34f119e223c6494a5a25b216406ac44c78f130554ee1cb953aadff261cb7f94fd31114c664be8041263154264c0897d01260a74b2b9508a9f326241ed905729f24fd2929c06b010a0d240fe9252b44738bc7138285222601cc0f791cab1671c749485607ac0e25faa88c97f08fa058ca8882a9008262cad10ced920d65482d0fcd0d2859557e0a691132abd4da686b96f6a0a73c0c829539d931624bc9ce8f6f14624da2d0ec9810d3a1ccc9b75a1ba83a25fa877c247073643ba9e0c9832da64f02d0cc1f903de517c4c0533780f2599a855c9850662486271dce3b1c8a42aab9dd1152e76561c99b5a1780f253f2a88c97f008211f4a885a1588fa3f2ad09c9810e7218bc81e5167a2ce2344ab48fcab423263440294b6aebf1ac4baf526ba4ba497ca42934724d54de64c290252056241428f9378b41f0ecc1d79614b41b426cb615707ae0e25f2d05d3f32d323da2d04c94f2e7b41bc9074f6791e2237446d4f61a05e3db4b1a83909ec755a49414f659eca3d8c7b08f6725b25cf2d03c6f104962602d02d8b31f71680e97a8ca529d56806ab4989b130552e60f494b8b0d3550cc344e95abb623e447b8fb521ca485c4bf90db1d2a4d5acffc98126ca444ccfec33131093f2e4c283db1f9567ee31a8686ab8f571c4c159f9a7e24af2c07c94f301d5deeb0b8e9521b549ce4c3915524e64d1cbbd59f782fe410ab24c98507be5922cfac6b5269d4a961c792a51f1a3b1c8d659f392fe2e748f599ccb3e3501cbdd59ef89a22622cd4c97f02fe66a286ec8df0eae4372cf6cec7241d67ae3ca9898a3f3177442e91f8b3d325fc151902cb23f4d1cc8f59e7829239d41074e39a282601ab08ce271c5e584271ace351c72068acf2d45d33495d86bb09008b3c7260404599c3245d6786cd4897e9d230b7474896eeb12325fcc488980b3bf1c3438b8998b3bb0d5c1aa8208b3b73e64cae59d98f7e5a1a97bd5692202117c8a1571fae3e262a97ad2f525ee561c66459d7829661d2b03c9052c0d4b6e80092dab3ab058ccce59d381ca3e72ce8c04107be3bface7c1110112043aa88c97f02c65442c2ece311c5661744c3571b93161d7c45b971aacc35984bd95735ae6a2612ce6cba724595c6eb8d898aa4ef3664885840b1315595eb2b8980b1b363644c454fb87fa53ea866c987219a61e493b50bda7ea62b2b1ac2d72c693cb67968f332179672e17d96fd13056726149829f132d3d2e4c185151e95671e5fd8c10b38b48fcbdf4fe5930a32ec8d88fe4b387394472f838cb3830d74a7e59bfa8b64082cdecbb117661a343498998b37723e4456542587b20e54b77596385f6658ab31d663284963ae19f98eab30f3e9ccc359a5b34a25eacdccbd921ae4b3a80cc55d0b5d5e2e32b978b203166de8d5956905c20f6c23e87c1242d66265cf897f17166622cdacf7d1eda40bc16b96ef322a18b44c059b3a27265e2cd8c6ad242559968a09721251d64be218992ead4f23e4b5356fb931624b4a9e522582a248927e3c98b0ebe3f1cb7d81512cc966be9a396c89f633b1c7cc82331f6166b619f835125d6261acd5cec7242566a60ab81c92e91669e4c2878f2fb566969ce85d732f1651628e9944b34700e40e681c69ceb39d473c81a6b25b64b44c659798e2265e2cd0d1412b9159264c282df2c916676cce897eb33f4e34680599d88fa3ee2c36d569060261b29bfc15d26fd49563149254aed71444bb5599b9a420ec469156b1aaca5ac41075999a2022384897527b8ab249eaccbd1412ac94386106821122824382bb5d76b1305665637f91deb2c755a4cb158b7abb623e4c5b59939f325d22cc8d6d33135663e4c28cbd2cb64be2cc6d1ab2bb619fc7dc598b919e65fcaed8fb8ae37487c50d9224a28f25fcba493571c9e396c8a352d1a5a2435cb8d578b8cae5e2a9d9d3b312f9515e4a8873711ea515aca5d94b131957eeaed95fab313507486c5987a252462acc2c14f29bd5e7e1ed979eac4b3b1cb125983ad624d92cc0c14b248558063259600b2ff194447c88cea083214c820597d9ed61dbc94687a51dd165ee8a09208b2f3155cb88570392fa00dcb81597792fe07349c58e35218153ee0a094faa70b19649c253a9900a4ea2cbad14131f165ce6c498a0b2e34dacc254e719cf639c4ba459299ba264a2cb7c97f039a6312cb6c9810d5a54bacb5c2c72fe565a64c3833f271143ce16290f2a4f7175c41c927aa72f26043789396b2cf1444ae35965aaca50f2cb1d199130553960a394e4b2c3576c47b9554b2bf3f041709692ac5f262c164962eb15f261c03a98aea33b3db49ab802b2a95447688e919d1dfa3dbac34cd91261a61a2caec97f26b65d22cadc28326b142068408982aa5b) (ReplayFast.packedGroup 6 0x55a482b4ec39d8665540fd93f520ad3b0e4c0894d0ade3b0c90950bd92fa62b415190432c1e57ec73290bca5574c8c324864d11ca655c4bf818d051e528cc839a3d130e0cfc38f897b079641dc4c283db0cc61c6439084cb099e5b4c7b5960f271e576c47a96171eaa483c955920933da4c1444c898b2282620c4c0928d32d20a6c9a392b930953b0e35f9296a5734dac92d4f559e763d52b0bd1a72132484a7aad21b1eaa48728bed41d26394ce665e8caf198a5ce468c8d2f2b7e5bdcbe5949b1a02248468a93391a565e048be5323939641dc4c283db26462394468956911ae655c4bf9a5d2c2e41dc4c283db11ca2344ab492b9130e0cfc94194851d86415c4bd93231296235c47a879721d2475ccab897f34ba133cad58fdb051e1c9438e93e5053647140f7906129ba0b7490c921731ce06e4cff906f3276641cb238151041257c41ae8223044a57329f2c94b130a2394d2e898120de15ccd0498f93276641c413882127ca591c3198151252e3d6ca2d8999215e3d949378f6f304e1bccaaa98e1041e00fc16e93f09fb756ac47290e911a21e5c95c89872ad241dc4c283db20ae25ec2678515067e4a0c1e294851d864c8c4a5995712fe69748318fdb2572261c47288d12ad241dc4c283db20ae25ec28a833f2506521483193672b5643a43cb93231296235c47a91d732ae425c4bf4fdb930241bc2b99a0931f2641c40293e50c6640f47ed92970e5a15947ad8f1d264a1bec12f825b04ae09844cb90ab1eda00e4c43561792fa585c7da82a307064812855d0ab1309425e4bd828334be632c83a909724265a2c4c555ab91ca43a446887972572261cab49077130a0f6c82b897b0a2a0cfc94194852646655c4bf9a5d2c9a56aca28871f31f2641c4c0829b0d92635481d5323a572261c47288d12ad2655c4bf9077130a69741ed833f2646272c98c9057250625eca42851505363f1ca28871f0aa25b4c81d861331a93f1e99188e532ae25fc4689077130a272c98c92b9130e55a41ed905712f60a6c28a833f25065214d2e81ef1f8e25fc4bd89852632163cd2f4fc79f8e471414d833f130a0f6c83099c129ba0d9c1ad8e912f313f1e831927d26ce177c877828302fe697caf68fc732de66d489c58d59f3219a40bf98d4a1570b5c85559c183de471414d833f130a0f6c147906129ba0b74c7398eb33825bba991c9812b56253447288d10f2e43a483792b9130e0cfc83b898507b655a48eb88d732ae25fcd2e84cf0996272cb61920f2426415ca4283c512f614548bc93231e1a564a991c97b0a2a26044a6879720de5b4cbd496470c66202430a9323263e3f6c8318725281e3d6caae517992fa45e48194fdb93023f6c2b48f19252d564e4bd8981129a23d44bf8f731e123c0cac992810e4a40cca2d8f871eb6581494b8f99309140ce4c283db12fe25f4c3395992c2e3ed4151808905ba478ca6e9176ab57253447288d10f2e43a483792b9130e0cfc83b898507b6235c47a956923ae655c4bf95ab2066272cb61968d2426415ca428f0d20a624ac492897b28a2564c87c9598a69725f4154934aa573239446887972ad243a446b995712fe41dc4c29a5d099e132c4e58ea513020a6c0f792b920ea4524763894b11360f6c98c98852c6a5ddccff82d7322e057489a9216a573239487488d10f2e3a94cab897f34be260289ac03f1f9960de4c59837298e44d2b1ac98103de0a6c9c1898507b65554c70803f2c6a0b74bbb8f6d2226270cad78f6900d24ae2c42c98103de25fc14d9383130a0f6c26584cf1c4e38ac01c98e72aaa478c16e83391c8e0cd4c42984b04ce537491580912e5a12bc9cd5a6185ba6382d2fc17f2fa56976aed847911ad588e2539622b4b707340e4979eb4b3261c19f9474b4af4d5c1cf83a52c296956c42833922254c9ebdd9a02b10b62149935a53a2ce534ad28cbed263943164cb964f2189693e4c3833f297e4e2472a8f6cb49b26045f790d734972fdcc0c5743ae86261a7ffcfff245a5cdcb1c90f0b49368d45d3973733e62e2c8785a1ba0163cf45c591eb343567c697499f09f7f40148b392ef29a63efacbed97d13093e46d1a8f90ae733384b9c555799c2555ab99cce12e654bd666f9556abbb577497a5a47abba332aa75d4eb25e96916a758ccaa01f303c80757b3981e5eca7d1cfa317c94b467d18be69feb3e8c7fa5309a6122f928b3d30917cd40169848ff49f433e8480250099f424022805cfa117c54006800900aa5cb40049724fff9ffe402a952d6ef25494aee95d9166a1c3472c870519d82fe4672a76d4ed25a164863259920b41368244c65a0baade682a85ed0bd13115ba6a7696e8a46f23e491b51f9a3f225f2d00c2fb34016746ce8897cac2338b4b085041a082260aafdc8f92bf5631ec63898caccb24b4b325979b2f225eaa72c1f129c954fe49b953eaf0f5e1c4be58438546610ab23c6af2c8d5f2ebe58982af8705f4be1512b818a44aa868d0d112f968867699a20ad1b5a344c650dda1ba260a7b2c5f91ec95d7e400975eb4873eac7c6810123fd4dfe0f8937eb4831e54bbf56339da658cad1fc5df2b6968f6a63917eaa730f74a9c59f1a5de67c2d1dc78f26f93efebdd8fbeb3e367c47df5a3987c25422d1bc98117de435c9765a359ffe4b92d19c98117de435cce35a3193022fb48e199c6b45f)))) (q (q (ReplayFast.packedGroup 6 0x32f46d4966304c60a8c4be8b17346a2e9cbc28be1280e2fdcbdd9a032daa42a497e91b5211e06c45d8931d0cc25aec8ed95f912f62c04a51508fa1663434991864d0c92192c9118cf920ee30644729957173e3fd49558bd91f464bbc4c289cb031a4ae4652900712fe36a426784cb1ba223341ed95db1dae3cec8e2898117da0ee4b3182a3162e68d45d39785280e5eecd0190a925fa32f4b6a8be117ee25f413182951a6e23d4478941d0cc2199433396bb2232476c90d8f552bf25594cb4908f067e26141ed96272b0a0cf4836849f30565bfc7b695f100e204fc9fa508f92f62c049ab8cd12962423ca7892491d6a556498e8f991a325accb7b8d2f195e3ff4adf8f97312143269099209129a3cec8e28980abcb41acae455afad86415cad754a3a96253c28dacd0d19f232f44c297b3195e3314b9c97cb1a32687c9a2959d2b7e3fcc7cb924d292e5eac2538d7d1b1264dc6bc92b3111246d49fa5785a83a48b2bd5cff32f564932b31c28304f962466868cf9197a26146689891222a0b84d0f8f452b3a598cbc25891b1c211ac91395db11b15e167f99493263a5e128e2c33f07b625fc14d91c5255a25ecc0e9857a0b24fd40ae985723514ae619f898507b6576c26584cf12fe4834af08ec733c72604c5b829b310a4e0ccf18f60a5574c8c324864d2556593451487952c1e488c4c39323031a4aac35088e532ae25fc95c829b0c9a59343ca960f2bb607e4c489077130a0f6c32494cf1452528c35484cb099e0cfcaf283cb077252144bd8515278243249068ec733c65e7ca1c8ec2abcb0cfc1ed94cf2d8662dcaf28ec7298e5a32af2c97f0536576cc4883db316e3b1c4e184af2d1a3cecaf28e833096389c72b5223a98e4fdc44c920c9d8700e4aaa54cfa0d664b2741c3db1c560b5cc75584b92fe612c7b6936b1d06391c0ec8e43299d62de4bf829b33c662da955d32311ca655c4bf92b90536272c26584cf0c9219340c69077130a641cd1e898707b64c6419f92ab1d8e25347618987067e0f6c472995712fe0a6c9b3922326ce261c19f897f11ca0f2ca42897b0a2a1544b698f6b303a583c86493472bb644f485e925ea447488cc3088d89d873b0cc30960f24463964c5b96c2a5572394cab897f2646272c95c9077130a1924326990726320f6cd1e898705364aac26584cf031a5a34c9d9213125e24ac492898b28a20cfc8299882a8a3583c9c795db11ea51449b38f031ed63ceccb883cb2b5d65c64c3833f12fe65a492e839b32e151464c3833f12fe272c98c83db1d865b0c17e82f927e6261c4bf89cb26323b0ccb4833f07b65b0c14d84cb099e0634a28898712fe53e4a0f815d30ae612aa28c97b28a25edccc1818d12f65144a2d884f25b24f5c39698b30d2e62c4c255983a5b2456cc488f811e7662eccc18e270116395acc1c97f0536624419f83db0996133cc2599831eda50e49b5815d03b2390c9fa9259012259dcb9658b7abb60cfc1ed897f05360bf417c93f331225e7c71598b7309605748fb809127e96186ab496c2a447261c4bf95db1116488c84490bd87360e5ccb855afa90a60744bd4e57a4a652fc9fa8e572b5d59de2579534b0af3ee49b583152ddd3b0e1e58ec2a5734aac99189cb031a2394cab9077130a26044a686a12fce45ccb46993b2c82484c4c3898b125624941ed92b904c6615c7818f0d2cee26144c383db3106583c9c788f5050a5edab3bc97d206659dac2bd3232572098c4729957130241dc32686a12fce19244a69213124a24ac8b9898b32765a340c696d31ed6583c9c78f3b2bb623d48199857050a25ea819d5db130a0f6c4e5897f12fa619cacc8041011e40b48bb90331c860ee4d2752b9a646192c32489810d4225349098925125664ecbf392ab13960634472995712fe41dc4c292b92da6583c85e93230c9241dc4729957031a192c9558981129a1a8432697e73276641c909892b124a4ae4b69960f11ea576cb468f6b1e764e3c4c289cb194a45cc6bc898b1a6e59046e88b9f12fe32f46d498612646192483b88e532ae063432592ab13022534350864d2fce64ecc8392131256249495c96d32c1e3dac7bb898507b6261c8b98d7913162e7c69b96411ba2272c4bf8cbd1b520f2c82b953b194a507c17e950727e24ee2c30c97b303a615ca42884f04d643dcc5893b8a17b25f4c339043011e42f2c2bd45b2da62604472981d31764b64c2b872d31664a6434b9860a77330647fa8bed1302470c9769007130e42cc6868cf904fa410c7d58b17277268d4785965d174e4be491690a922ce4bf4d1893eb2f765b5475a8d191a5e56fcaa1930d262641fca41919b1b4236446c488a10d8a4a6295cc98507b626048b9898724265904b4689cb12fe3dcc7848f031e1a4ae4c41960f271e23d4bdb83cb20ae4fd4874898b2a76576c4bf826b1cca4d848d450e984fa1b14b0252b99e1a3c0c7b9898507b625fc472897d208642f4b3b57b7af6e25eac41d5691ec6415c761d48528a159de46c8f63315a5214b3b897aa17b25fc4be82a3130a576c81995fb1cca4fd2955d3230c96272c324864d031a2394cab897f20ee2614147871f294625ecd1e8987067e4aac7b990bd1ee6261c4c288e532ae25fc0c6828f29460f6c38f897b1d862394cab897f0e3e25ec4c283db130e620c14794a311361b1c909588391b2) (ReplayFast.packedGroup 6 0x3fbc47a88f12bb6132c2678985241e4834b148f0122825c449409679290a3d741ed833f31624e0c98c97b72d163e1c4c59969309543be46c95690f2a5b4c8779569130a57dc8298f0d07b6415cb61897b290a14543329280a1df5dccb9e949313022fbcd198ba70536435ccaa97bb255a0a3c9789a0312f64ae428a973717c22fdcb5997cf12f625fcb9e898105365dcc69b8dd1139632f44c283db067e42cc98c938320b232948ad9063195e49f42a98f01198a177c67c990733da5cccb9c90ef1a1a4c5c97e8d192cb66214697911508fa56fcd0f8d8928d95dfe4c38cf7298e5dcca498ba72efe192c324864d298e5dcc0c688e532ae25fc4c2829b32aa4ab4147897b0a2a685c4bd88530a2a154c8319318b42f5b4c8208f6aaeff26045f6894d2bc23a9497597c912461e54bbf875527ee583c9c7889f11ea685c28a9040b42f25ec5818285208625f458b978533e22f84a038bf72f76680c8549a17109645bcaac90f71a6e6114b5994f12f9e5282d0bc6672439528698e96f729414f16b7b9507263951b67cb959d2f5548969a39224ae7b2534b9e52b992f62c0495c59e39faa5accbd98ed7a1ae6942864d0c922823b5c47a9323119a576c4729957173e3fd49558bd91f464bbc3258dd11396132c2678c190c9206344bf9077197a26146d4833f2166678c0fc890d121e524c5d3946d0772329469b9007278a5d04af49a17245a25ec5808be1280e145495c97bb20823f54d0196d519f25acc9e090a9195e0e649b58cc52e724bfc8e28e2d1c5225fc3ab90e7131635e4038970527ea4acc0a98d892352628414a97e4a38b68848e2921d17da3d7499c53c58c9630645cf8ff51f464bbc4c28ca5200e0f6c8a088cd2bb619240c6897f197a4f1419f83db11ca0c1c185988d067e25fc19e8e451c8e0ce4b41902d0a2a62ec14a9041268e3f8ac46d02f311a0cfc76b80773162439cbbf9831071e393cb41588d9eda50e474c988d23d225ea9e2ccd125f24f041cc839526d640bc01c9227205a49247e082e106fa4f147cc928d26ea22a48e6898b27ea11440a38e67220551b699188cd2192678c487946d03f241dc4c283db22823b5caed89cb0c922394cab897f22f260dcd2095213132262c6bc926d268e33e44729957173e25fc991864b13964aaca498ba7067e41dc4c283db22822f647d18dd10996133c60c818d197a36a47be8e291c5a38c4ba095e9342e0534b82922d12f62c04cf88be1280e145482c913925725eec69b96c31faa680c65291cf078a5acc85496d5195e3314b9c949b2b1e113c8ac911522066384680843532e5526ea4d827d051e09fc93f936729d149b693695aeb06f41dc47299572646192c95589cb119a4324cf181f921660cfc4c283db228237443248b9f12fe36a46869837342e25ec82c981cb06f41dc4c283db26462334aed89cb11ca655c4bf926d2192678c48681f9067e41dc4c283db22823ddc76b9323119a576c95586490c9a2394cab897f205e56bc3aa93f7102260dc7e09219242e0e3c01f96271eda451404395dea78326146528b9f12fe192ca498ba721660cfc8a08ed711ea23c446695db1f463064324818d197a23949e09141050a01e4a1590e724ba204490e53c192f62c0428a92b920825cdc67c98b12bce501c85493472f7668848e2921d2daa34344c08bed109e3d7497e8f5930bb556499c588d8a2a62ec820988ca937098c9e2982b041d4eae4bf8041054645dad0bc285342d607660c8bd91f46524c5d39741245a501cbdd8cbd194a5b5476b88e50a2a60749d59041268e262c67c949b26ab0f2c9aa549b97b23e8c60c9493174e5d0491699f1280e5eecd0190a925fa35e45f095e916024ae47ea8d372d664faca4d96f7263a62745f6526d9c4e00e4aaa91e3067a5a0c28a9059239d589eb13926cab5f40bc19f898507b656bc16b92192c4e3a64af3985d290a25ec28a93c0ab5f40bc19f89cb1eda01dc92f93472b5d678e19f9077130a0f6caed93230996133c324864d031a2394cab897f320e678c99186490c9a641c19f9077130a0f6c86491411eee3b5c9558dd11396132c26788e532ae36a43ff890b1e7656bc17e83b927e262c4a108b9f12fe192c7bb89850c923b5c1ed8f3b2b5e0bf49f89493174e1ffc19f914131620634aed91c517da260460c8ff517b23e8c9778ca5200e34dc67c890b1a1a42cc47a88f1119a32f44728515303a62ec42b8f552ab2671cbdd9a032daa42a497e8f5926724ae4580828500f2635ca7e820924ba3a6c7b6943926d600e492492271cc20df48e693f4a84325ec142807931ae53f4a1059e3b3da4c14bb999e2a8434974a1094c0a92768d49728b1716020a34cfb4f599766541c87b865f32d23d6299cccf91a1a42cc19f8cbd130a48b45f08bf72d6632bc66297391a3234bcadf8f97263a4ce4b7b97cb1f02687cace8ff32f56524c9268d89267e4acc99d93f52f0201c4ac79432a5730a0ccfb94a392fa2c5ca5155af867e56ba864ced72bb64c8c32589cb0996133c324864d031a2394cab9077130a5794864833f20ee26141ed81f91dae4c8c4e58649031a2394cab92b912223cecad79077130a2394cab9323031a192c32484cf0996272c95595db1dae4ae479d864d238a2fb460c8b9f1fea2f647d192ef194a401c69b8d0d2166488c67c8dd112fe)) (q (ReplayFast.packedGroup 6 0x3e24429901923e24b54c7f8ee727322634c1f946d342e053c3ff8657050e13449ac97a5220223c446896170f3e4ada91ad3571eda506481680eb01c6035c91a830925055f96bf2898cb3a7261cce980e301c2037cc90925cafcb1c0cbf24e2d92fa0f747168089240e39567138e55297d56b64be990b022656b2bf2d1ab0cfa26244c197e51f56262c9d18981129a64ec819878f09a2462a819c4d104f240cc8ef57e5a3ea4e8c4c055ad92fa02ccca780df1f394aded0b92b72b5a5afc7b758a1a1860474b8250e79efa596a8e2c16308fa68129e0c45b20394e8e4be83dd01264e8aa50c1850306462aacdd59b2e216116d239364a033214c80c5a17931a531cc1f501d9ef23be4817901caa1f543cd27524ba63a492a80ecf93203951b6400983eb09723dcabd554d9a1a33e465294eb21524bf46c48cbb2daa3ad468c8d2f2b7e3e5cbd5959d343e44546628caf2a9a5aca9e4d3c926ad674e06c99d29def3bdc80e539d9dba3b84772939cad1710ec2209a049ebb25fc0bf935b218162167c693d8b28f3dbcca39068b45368a44c358b784f63062a3ed70b08d2233a790cf691e4251f288bd10108da450ab9cda49255150264c08bed0d425022954cb9d12fe2c5c4bd8b01296253c49544e3b9e8238eab76c98117de435cb76563bac7642c42fc8fe6a93f527cb9c5561a1ae55827accbf7311f435cb59585d97b2678a981ccb1197a5dbc6628d012aae346c98193071a5e34c487bd1c11a1a34527a5c34b1311496e92d953324be25ec9b394430e224a02912c46d3215635eb6995c6a9732ec45d994d72972541a95cc65711a164463889910a09f177c096897aa673073401c9234b0af0f141e498cf132e11d481652adb4622f64a03595584f65662ac9ccaf348940663889018acd325f41519668a4ff25ecabb855724fd3afe4be83dd1d7d4d569aa8986b36766cc4bd4f03930268748498f6e9e1f32c47fe56cd9dee486a83ec94d20f94fee23e93aaa953402498e95912ee160a60ee9828ab13214cbae54afa52a55d4c169296a5533cf45d98bb112fa2c5c95494aea5133434944564bac96260ab2dd65b2b113a664c68803296d5746c0091e72e6567ce80099f317155ad617084b507c25ad2c52c247314969265ce9a48a6cb3ad4b9c91e7ab0e33127d4cfa913e2489a70fd8b5131566161419984ae6f13444c44fcf92fa00f47e7524badb2509aba1c5112e8548be04584af04a248ba88dc9871002446a7a1cf9f2ddd3d1e7a38f4324f161368868f68a95f3cf4a3f900aa22325ec1e59110ac9326147128e2327ea59229d2c98101264e944f194aea8cb44a4b0759ed854667b40fc9465069a0d3ca6e80cb0506410aa32c33f130e0a8ccf6898d06a201048fa86b50d662604a32984d09a21c1c4c196d32bea662c0a7815d24956136c269465067e261cb9b82a333da07e44c691f506a2260404986b5069e0d3402083e13082043c70f97a302ba0efc8f383812bf64d9412389832dfa477cd0290691f4e57449ab94cb1d3241228f3c9811ed2479cbd197591315492e4c19465067e261c15199ed03f226348fa83512b8a4e0c4c0834f069a01041f093f51f9a47cc7b8924b27a23f3c83a897b29964fdc3aa858f0bbe4e644298fc124424a8c899904928720a3c9b394a8b09b0a8ccf6898d0d661ad4c2693fb130551961a7834d1d5153beab494eeb3db0d3c1a694dd131a59044a689812d46032c1de898d2c8225341a899ed067e261c90489332f463f349258981012601041f0810f1f9e4504a32897b0b1e177c9cc92a32ee6134413495951d2a66544c153998a2e260ab9bd73706a25dcab9bd737067e261c4c697e727495cde1a6834f2e6e537406581f90506410ab9bc33f130e0d44b9b82a3131a4e648fa898101265b32b9bc35102c6542c4c05001a00248b4b9b963925b559e6aed90e4b40b68144bf50c9a63a5b62877c97d24a203d42c785df21a14aae4be83df25555dfe2689322a55725f44c2897f318654b2991cda920ee239465e995712fe2e7c991818d0c9a192c3248c19139637449558bd91f465dfc4729957173e3fd49558bd91f464bbc991864b13963064324864d031a25fc83b8cbd1b5243bc4729957173e3fd49558bd91f464bbc991864b1ba2272c26584cf18321924326897f20ee32f44c28da92bb6233447888f521923fbc7b996792bee531c8358f0f1e063c247868cf91a1a34dc8598ca5200e564c1ed864b031a25fc14d81ef32aa4ab4147897b0a2a615c940559393022fb44a692133276564c17e82f907724fd49f8949326722e9c7d582630546581482791ad12fa3d6c4479785280e5eecd0196d521524bf495c807931ae0824b8b9224a573261417e82f927e2524c5d38ca5183225ec95c85151e96213c42b90f730b93d2e4bd8f4b1de14ce660c8ff51f464bbc80390b3130a0f6c6868cf9031a32f4a49827d174e0a3c142897b25721454b9b9281280e5214427885720b25eecc58955934065b5485492fd26722ec4c478f58ab2726141ed8f0d1e1e57dc47895db2d86415ca4283c512f61454ac95679a192576c99184cb099e19340c688e532ae25fc83b89852ee65cf44c0829b2cf23b1c4a591172f3e0f6c19f98b7310959e6991864b11ca655c32690c92e7a41dc4c0897f13965dcc0c6829b255a25ec28a9955051e) (q (ReplayFast.packedGroup 6 0x4c2c9718da11b22550cadf8d2f1a323b9ca768bef2126605ca2a814f1e9a4f8a781c9811e062534c0398171ea23d2449290af1f32516c9eb91a7252207441379068ab5b0c5c18c9885b0b263aa851c711131a1a94bf2827b0e16066433b91ab12fa4adc1ee82a31302428c7a09807310a56b485090510d863e6477c93c920d14dce4c484d126e6163c4c295d9263226044c1898d0b2a164cb7e972b0a5e4cb44a6950b13125f948d5977b2f521e54ca1537393121344bf2898513124dcc4c08987131a1c44352870b1dde329469b953f1a1a62349b88b8b29e653348019167346250744a691731af2262cc039141173e05fcd0e943b2c96470c5f683db067e32f46e890b319f2260c6c491ab1b5209bccf4988d0e2226343528983130e33e46e88985197a262419f83db26e62fb4d0e898123865f94a1d964b299a2e7c9b88b8b200625348b98d79283a1c2c77794f322ce68c4a9f8d0d194a36a41378d371316601c8a0817f2356510c503938930c24f049b096e524694f068598ff525da4bcc97c90a925fa4fac6c4871116024b6c79e8bf730325b5475a8d191a5e56fcaa18d9126224b8c6d08d991b364f0485859e9a7aa54ec1e59361246a6184b7253d59fea4bb497992f921524bf49f58b0130224b6c8588f3d26162fdc971981927a95b96816990b2bb65b929b9c98909a262344c2898907b6261c19f8cbd131a1a946e890b319f2260c6c497e50e2246ac6d494cd04f60a6c3859373173e3bbc0cc8b8b20063fd4a9f941d23de53cc8b38d0d1d064bbccf491c3129a45cc4c58d791a6e48d46528b0125b63cf48d992f3099609a4c768b01130e26147418d0d07b60cfc65e90b319f21c44a218a0720b2395480e952b3032680cb6a90a925fa4facb8c8cd11f2a0c1cc7557199d6a346469795bf2a86364498892e333663682c76d39f302242c4b6d952b3032680cb6a90a925fa4fac98592e31b423644aa195bf1a5e346475a8cd12b163e5498b98eb31da0c3487259e9931a1a94388988d299a5f9414d870b033246ac9b991ef1dde54fc32b898504f626241ed8987130609a4cf498c72e32237c763979f34b664d48cc996320a6416482b90631e266792cf4c98d0d4a1c44c4694cd173e3fd4bf29373171653cc801916725de534c4c3898504f6260c4c4870b1dde0664a9f829b235647bc1348ca525e634dc2658bef1d063434a0e8da929620f6c19f8cbd1ba242cc67c8d89131635e491a8b0125b66634d0196d521524bf49f599e91602261c7418d0d29620f6c19f90b319f21c44a218a07203a395458b94ed195e3b9c6628d191a5e56fcaa197ab1b2256749889a1f25c644546d08f9522e967a69cf981121624c2c9718da11b22550cadf8d2f1a323ad4a4f8cd12b163e54a76931731d62c5cc76830d33d15b6e4c38e8307b61c442de8e5524fa0f149cc938b31da696acd9cd991b3666cc8584f13a7324e2a72ac987067e1c448d585bd0126043cb888e551f263db471e9920b11b26144c483db131a46acc4689811e265b6c0cb897d130a657c13d82a325553c4e4c68981129a1a94bf2943b12fa26241ed8987067e260c38891ab300e45ccc33827b21460a8cb7e870b2282262c7c680890332674c85090511e261b0c7cc8ef9328d62364c2827b263140ce8d58f990cf64922789c9810d3a1ba47899978a40f3f54c4752b792fa0f74a0959b39192232ccd955fb931a44fc3c788052bf55dee4c2898d1296631c4c586a5227e57dc40288032dfa64ec7d3827b2ce2477c13782790996133c4be98c32bb640b41ef977ab33f5bdcccf58ffae763402bc2cba72f094f7e4c0895527bd602e38388d0ad3f366493b970508125a7a7c3cf8728b560b67d3870aabf7437ca46594392fa05fcc09986705463e34ca195faa82725f415494129eb32fbc7ac89809fa31dcc47b88af1e5e3f42917d98d23866062cc6cf3d34995f963808f889d8325f48f98ec11ed154fe32b9906a6bf32947735275887e10e4d024e4b92fa0f7c9fa80c51c955a163c79714b1774454aab4e4b9c9648129b1c64b11ca234a71dd1b72ff14aae4c282fb2555436e4be95db246e4ad486d81571c7540fe4c283df04f2134426584cf23be576cbbd902cac371b4c919506591525d8e7cc9236af175f3ca4f4ee7995e6112a32c8f728c94b6621c843f1f713d6679e8f589def3cf47ea5a4b97c2692a77ccef91ded3e2633e8fab235626247c492d90e6e1ca450c85b90e6626044c188df02fe3b9c4c3833f131a652cc638e631d8e2504bc59a5b26b62614bb188f72f1a1e3c832846b08ca118cb0d903f26c662ecb428fc10ede4d1c0488fa724ea4d7cc88578b9f5640b4aed84630e06477a9afd35f1ed13b9e96c8a19130616e480c8ee71f1224ecd078fab321209d4bc552d99f1226248d5898d125e601c9d18980a21f22cc45a910f25b254fa7c4c7031306263473189891f12261c19f97e50e6626042dc8a190e521cdc4c5867d1f561c448d5827b09a209d42678279099647bc8ef95db11ee23c4cc6902d130a585c0ae81cf039607349ad83db29f23e0c4cb9711245e3e4c7b683b9256948d64c483db130e0cfc1e5941f1eda00ac91a503f91ee1e3c7d591ef207e118cc16902d114e073476389412f3e602a8f8cf9f29653e26bf285c90b72286439487371306262c4c487110aba) (ReplayFast.packedGroup 6 0x5fc3888283029e5fc436686c526ba656c9ad90a12732496c7c682c923ca3afcacd9356a1a725f484890d3273e4054868876f0ade5232c86c98123ea261c4a689850d4a25ec0bf828726e6601cb20898b22824b34c859805321a2622908cbf72016484479e54138d4a46aca0999611f121c44c7d9671329a163cb008199131251b41ed99b708fa67544c091f5129a261cb20921326e64504495898b13064e3cc519033130e0a1c1e59190a0675c4436190332141675614d99d4a0674a647c6903326b64a9aa36d41332c226243528f892ce2163c0cc994d31f646ac4c2851d212223dc4c18e6328da4e44b97829b096a47bc860968b039a3bb44c3833f1eba57141c58f8d273e4342ae2c33f07ba5aa2776c7110d4a3e24b3886571dda531cae25961b2c22624a9cd77f130565860bf898932c226141ed897b2a72261c1e5833f216633e458192e5200a2e2c800916725de3294a0e89832dfa2e7c96d8f3d23664bcca0991ab1a1a3abcb3c9a151b123d0c4c58d77125e442c46f94ad2e3658b469b96df20ae2c5cc5b97bb312a53ac77390a91a324bf469793eb26165512757d96113123abca9c8987130a0f6c4bd80bf20ad3d0e1438987067e0f2ca0f83db300a62fc718990b23de51c42378471052e0aac7cf905701aa52ca77dc9ab05220a2c1ed8987067e616424184751f3e52ccb7780dd061a4ce2b3cc9870d4a59e4ab483db130e0f2c19f941f1df63a0cc5f941930b20a2c148848308ea0c4c7a15679931624bccd5996334b659e277dc1570392642cbcb9248b17f3a0c7b64eaf93023abca9c89832dfa26044a694130e6665844c2897b13121a941438987067e0f2cb1f953b26c2507cab48983235650648c89471321600b488088d92bb64924819815327ea62fc9a38efb24363d14a314eafa6e6262acb0c97b1312260ca9c88f72af25e344c5878f2942642c4c3833f0796507cca78e2b2339653e4c38079329d54e60bf941d16064b945c5900122ce260cb7e8b9f25b63cf48d991f5331a3294a9c8cbd2daa26244bd900525de4bcca7591ab2db6195c32c9a16adb72614b6d83db2dfa47d44c086a5126666ac8ef95db32c2439495a98590392073c0e59357307e57dc8a68eaf07525cb2b6dc3db23ea2604352893333564524b7e8da91a1a55a469b96db23be61bc46895db113a222c4c58d7922024394c2c8d891b36642cd2d976719ee42a497e93eb26163744c1f92e32bee36846c895432b7e34bc68c8eb519a20c1c8c756db8cae1964c84553993061e3cc165471a6c24e2abe2cee524d25f12aa2cda91ba24b8c69b9544a3236014a0f953b28ea4d5c0a5919130ea51c2a09d1ab2826192ca9c897b329a262495d88e51305504ea09897d23561a94b6d8f890e2265340bf898907ba032c95b8981129a601c77a91ab28265b6c4c4897d01964adc4c0994d2bee0f748fa89872d7205fc328946f054625f2a37d0c124ea51bc9ab4ef5b27e0a8c38593d91dea3e34c91998aaa7325f44c483dd2a7202cc4c091f5130e53bc82b56dba82657dc4be91ab12f626241ee9539016626048fa898707963d8cb6d90cf13165c544c150cfaa7226048fa898712fa02cc1ee95f707963d8c46795db11a24404cbf894d0d4a58fca9d89832e2a0a8c4be83dd0166433c9ab97931dfe3e74795901b32b23aa40a582c724855b6e4bd9539130247d44c3897d01660f74afb83cb1ec625340c296db318e262ab6dc97b2a7226044a686a5327647d44be80b307ba65fca9d82a31f3a5b6c7954ea19d4259b2a09d41313115b6ed1295db2db5504e4be83dd2356032ca09950b13015b6e88088d8a1273014d038c02a4d338c4717965a9db73b6c76e964a9dcb3b8c772964aa7cf389c714965aaf2f576cbcb55b18d4a1ffc40094c71f4e56c2cbcceb52ff63b9a781c98d0d4a652a9b9c98d129a631a851cca5212a3ff4aab53dfa7be617c7c75289a5125672b7ac98719f242ccb7a5211ae8250d29b4cb0325b64c749b456cd8f821f1c46c4eed9dde3bb43854efb9df65b32d0ada15130951b63c799b7130965368d5994d28da57642c7898923ea4adc4c058a38bba16cc2dd98a311ea4842a9cd53912f960b6c259931321151b6ca697e50e222634a36983f0d4a1ffcc16594db29a428c4c1937311ee1e3cc0950a393121344bf28983131a1a944c493732f121e3c47b978d2af2262c851851d1e065cbc4c397e51306263438886a50e163bbc4c48cf9216637449b986572f12507433b8b9f200654fc68688f72af25e344c590a3141a34dc7818e630f1e4e3c848939f32f20f2c19f941f033246ac14d91ef233a129ca9d5979af122e2ca79916716024b6c79e91b319765e346bc88f70f1e23646d491b11b121c44cbc9911334e522c9f3876f24d2424c65287a717de4f52b97c981129a5cba9cfc98d0bba176cb0b4f03a6e6263438897e50d4a1c2c4c19789131223dcabc978d1316428c848851d141a1e3c9c781990cee398c8d587c31e06261c9b9898d0e225f94352870b1dde260cbc4898911ee55e4bc6898b214609ec65283db0f861eec69b851d141a52c46bc8da9171653cc80286772006459c977953f1a1a2e7ca0e81990f1e37448598cf91b1246ac14d91ef1d0648d458092db1e7a46cc97995ad20b24e7c265826921625b6c58b952b245e53ac85492fd27d6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x26241ee833f2352622cb568ec73012164caec94e7291e569c3b79015115e1e9c3d487dd1e5e49fc81a5809a8e2261447b957b282659a4388994f30b65a1c4be8093130626241ee833f0552622cb568d371d8e2e2ca799005160240048b392ef283a65fc5cf92db1e7a46ccc04918b235263c48a08ca525e646c4bc68b191ba242cc9668da91e2e3f043b5876f321e63aca4596e31efa5bac8f794590aa24e648c08fa5250245ac7f49443245e0c14aa690591d1a465278bc985202a22bc4538f2f1e2d5ab64be89852d5a61f474b87a70f523db47be8f17204a576493f95a6b11725f496681cd31163edcb8181a52bb20314064814532223da47bb9986b1e3261447b966913120cfca09897d07ba5a1c8d89471012637445c594f3160240048b3941d32fe2e7c96d8f3d236642cc80292ef0e221a946d499ab300e5ab41c68bef331a34dc3d387a917ee4bc486b954d31e2569c817927f2fc160264c298090f1e260ac04d82d1309616e4c2985b0f1e260ac2dc987305a2612ca7c985329e1e3c4c1594fb29e26144c5978d1305653e4c29687329e616c4c4833f0796507c880990b050e4674c0282c93011653e4c2994f0f1e260aca7c987305a2612c2dd82d130959a64c2966913165e344c156ddadba2622c4bd89730b559a64c2943b294226144bd96691312261c19f83cb283e4b34c85994f1c564672a1dc78f13055ab6815901521365ab2b34c9852cd21e3c4c15669b05a2612ae2d8cf1f2546a619f809307ba4a9c9ad84b52c7a0aa40b18651030a43048d4803708f611cc21784272b8a052c950824d1f3e1284238923d2c86260aa38d47113125dfc4c1561d87b6415aa38c98128e22e2ca79961d162e3ffc8b39a311302470c5f6900525da5074b34897d31f62e7c8788f3d17ee606497886a50e6650ecd0e964b0b1e64344c491f5130e42cc4a6964119f21c446d48d0d2c7e54dc01c826f1ba24dccc038d791256249469b8983194a53ac85492fd27d651d4bd796d91dce32bc68c8d2f2b7e550ca4b8d7d2b3a50b488a8cc5197a1b34848878f27225edaa38d373131551d60bf8987050e0f2ca9d947526c251c426784cb32165d2407080e908de39bc91591f0aa6f58744c0897d0d4a1cccc0395372cd258744be98fb04de61a493a8d89321a09ec4c091f5130e1a9439996712a1632944c18d37300e249449593731af237445c594f3162e3ffc8b39a3128766874b258657173e163c0bf898907b642cc4a6964119f21c44a0e91c317da36a46868f8d0ade580cb69938f1f72576c9a48f9932ba5d241c781c905ae4f527dcc98722ee65bc7dc902f1f320e3c94c934905ae1b0c47a92352f6d61a6137990d04f626048fa89870d4a59a4b0e897d0e66542c65289831a6e4dcc6bc8dd1171653cc58b8fff22ce68c4a1d9a1d2c9663ec5cf858f02fe26241ed90b3129a590467c8711283a470c5f694131b523434c348d89302647fc72691391f323dfccae97491f720e440e493d4aa6f1b1485053d586260c7c91a93d4b0273e342b795352c064d6ccae902d1f32576c9a458699eba572ab0ed90d04f626241ed96690d4a0104b0e94e122f64f62b0ec9812c3a1a944c098690e6650ecd0e964b2cd259c432b990d13120f6c8fa8987129a5904c09858f171653cc801916734620a8c020817f04f633e438891c317da58fc6e893732a16601c6bc8d3713063294a9b95412bb636242c79003173e0a8c0bf827b21662534a0e8b8b1b5234347c6856f2c065b4c9a48f9932ba0e3c16b831f0626673c9ea55419c9a42847cc86c32e920724aa08f7f2a765f52aa0d357246a0224aa05537b21a09ec4c091f5130e1a94b3498690e6659c44c19807129a59044c483db302654dc32b858f054601040bf8711230e4eac7dc902f1f323ec4c8a905125325b4c16b85b70d86673cb88561da6e6262aaa0d7110bbe043a9eaccbd20b24f52a9bc2a3008205fcc3e95372bb655047c6961d2a6a676c45355419c9a3e64cae95412e9154dec3e918727563ee48178f611f3254dac34c98130d264344c48981129a59a435299550b261c143848983300e650cc9f96d2b2ab26044a691f50d4a58fcc86898930ce3e3415183db04f601047a0995502fe5904b3498071306674c38191df11ee40face9c981129a47d4352963f2c821c4438590a1235a674c3618f992e225d242fd93c8b0d34dcc4c55541aa824d5aa9bd537114d604e170847d00820a8cc095669930259a49b9898aacd326048fa898712f626241e5990d07b61a944a69641216633e45c594f3160640048b39a3123862fb480292ed283a36a4686963f1306507ca9d96fd26c22e7c96d8f3d17ee6064978827b02fe0a1cc3094232cd260147be814b32166874652970530ea4b34b2594eb11b232f485495db2daa4bf475a8d191a5e34dc13795bf1ba24dcc8c48f971af23624c3459cf850e05fc02083e10546673c9ab9419205a052caed987511b159a60bf897d2cd201041f082a3344a5e5c79550d3ac4a3d82c09da051eba4a967cc92a4b21b261447b990d3112583ac86c98511ee26044a694130d4a6434c03892b13061e3c9c791df30261c0ca1d90d30d4a261447b990d13022534b2093731316601c4c191df0e0650ec3c79813271e2624966892b23ea496cd0e9091334e171cca0525b87ba0a8c4c3827b2282) (ReplayFast.packedGroup 6 0x51c659785fb16595f16be29334a3db25f404983dd23d95bc681296f11edd45a68b48984a45748ac7cf50c1806e4302cbcccbb130a5f3ccbc594f81160e6ca9a51a982fe26248d4994f28e21a94ad694e1274556b6ad698fb28e246a414d8ed513120cfcca783db26e61c4435299e1262e62fc81798eb1d8e683c25784b305ba4524c63892b124a262c716858f2ce2260c92987370e52477caed88f12b8a5edc8d3803f1f263e0c7b483c902ba61229d1c97d00824e8aad6d8fb28e246a414d8ed513120cfcca783db26e62c04972900521665074ad68cbd1b52343432b864b0ca219645c59003173e6784c4292db22ce4c5cc5f98eb1b123744d0b8f3d25de3b1c25784b319f246ccc63898b1af234dc716858f13063294979934b00820c54187952b19a248bc97c96d521523ad497e8d1927d634bcadf95431b224c449718da13366600ca2e534b9daa2624c7d947123520a6cca7865133c240bc32c98850cae0f6cd0b86a5067e4c5cd078ec7318e262c4c198bf095e12cc716858f124a24acc758fc126e61c449a599e106266814872815d319e4fd403594bea69757144538f992e92633cb6155c5abb623c447a90e52b8a5eda716c3db12fa0104716934b0232615ac7dc9892352653ca38803931f6653c4c491a91c5200e4a38829b039a4f9c7bc8ed5067e4dcc58092e5200a1c44859941d2b5a32f43528da91a1a195c32586510cb264d45c59003173e6164c42906925b6459c24184751b123e640ae8f3d25de46cc69b89832f26163ccd98dd1321233e4cc6858f1f3264d43258f79067e0f6c38886a5125e66acc63919932c65f0446f89450aa26444cd296c10bb6443c45588891f824124b778e413242543476282892eb566366bc8ca525e64be485492fd27d64c2c9718da11b22550cadf8d2f1a323ad4b6a998d0e662534119950b30264fa437158fba74663ec77d51f39f1a4fb2bc9c03907b625f498c934b2f2647cc72293f534c13beec2c95db23be260a9b9ced5329e51c4352817f13120f6c19f83cb26e651c4ca78ed52352607cc7d86a502fe0a6ccf0898907960cfc32b86591df646a4ca79471303e05fc32598fb1daa0a6ccf089890cb2195c7418039246a653c76a8989067e51c41ed83cb326a658cb6152359316642491a4efbaf3e62fcc849625315d4dce9b9898b30de5b0ac42c3db08fa0b84c4251a99daa653ca3886a512f646a44c48efb131605fc9b9c98323be576cb7e985926e60a6ccf0537387960cfcbcf98bf1d8e4524a0f4efba3523b54ca7897b13120f6cc3783cb067e5b0a8d4cb0325ca40144bd8ed5283a653ca3886a50cae192c3288659030a2e2c8018b9f25b6459c79e92ef236632949798989067e0f2cd0b91a91df60a6ca384efbb3c25d2474181631b123bec32c8657342e33e43258651030a34dc801994f28e23b54859941d2b5a32f43528d0d125e442ccd593732f3e66349f3803934065b54c008eb52cf24bf468c8f431a5e35dcbb495449df7262ca0f94191df662fa76ad94f28e21a944c38933341e452476a898907b659a4b92871131f6163c2ae829b02fe67844c18e6310a64b5480c89872e4a260ca0996330cae685a80cd1df2bb623c4c2c90d5229a40647f891530f561e8c468572582fe261c4c4994f28e23b5467b941d2e4a618c4c18ca52dfa6784a9c8d3716064b9480296fd173e2e9c916916725de47d4a6992f30d4a45248ef888b2df6366c44e8d89113625ecad68cbd329e51c4a098b8b25b66634d0196d521525b6c7da8b17307e1e5c46891010b3225ec7d9802d316960fe8fa8b0325ca5bf45cf8ba7245a459ca6992db331a5b54c1f8dd112f62fbc6d49a172b625afc6bc97eb286a3ad4a768ea0b0c70a6ca385725930e195c32c9a169dab09ec98c55adab5a23dc76a8ed92f4a260aad6c6a52b5a5c9449999aaae4b5c94c318989329e676438886a502fe63ecc2d94710b1e0a6c19f90912b5a3b1ccd584b5095e12cc497892b124a262c4c1878f27224e7cbdb991126ce523c7cc974932ba633c84455adae4a618c4c4994f33b205fcc7d83db30b651c42c7829b33c256b419f941334b65e7cba4803930b23e640b1998709060c7c7c680932dde47e41cc898321c63e04c2b9a0ca1c7398c3c793910b1e424447b90e313324264456948f118a44e4c885725ae4a51c4cec98630536653cc7d86a502fe616c4c4982d23525d240ae83cb33c20cfca09933933565894114892f315e53e44c598bf01ae6012cecd72511ee67643529471329e616cc31898912f655ec8d483cb067e504c3288185209e0a6ca38504fb3c24ce4cd59625125e62bc4c5904f317d67668ef8982ae4b4d4c4c1504f9df6601299cd9e113120cfc1ed979f007261640159987090611d4188831f1f1a024c99c96ef209e04ac7cf983905225c94cec51a987960cfcd2d81cd03925894c5798beb0c7653ca38827b2631661e9f69a5b063e40b2c2dd57b130d60b64c1878f305955ee4c1878f3059574e1a89350b29f2614ca793531305653e0bf8985329e262cbc68982b41b6834ae9566986a260faca7c985329e1e3c4c1594fb29e59a4388898511ee504c35296872af6616c848858f13064e44471939f3222661c3b790150f4e618ac4bd8971309616e4c288f72af65a1c8c5985b329e59a43889471282625f415480931306)) (q (ReplayFast.packedGroup 6 0x5fbca9a920728fe3e82d1dda3b130a25fc4c1909f12025ff284fc4d113115c1e8c09008b47768ec4c65267930a25f429289012a2a252c3b988612f8e499cb83909f22714d86a9d906eb47768ec0fc8987130a25fc4c19361323a40c44c08a2d0d623b563c7890111b2440485382831316129c0a7956523163eb432a876f330a679cb1596a6a6c313444c4553b8ede41f6482907cb47768ec4e58988b23b272c4c459a9b352520a7f3c97b1fce6474427927caa6b623cbf75a3ba0f268ea751d23f2ea95f764bf851f2fb94b2e5ec96f7338a4b2ad1dda3b131a40c60f7898513061e3c4bf8901130e262c253814f313a0a0c98a9565206219444675031930a260c4c393a3a14e0a0c4c5814f0f1e240425391e1259a4e8cb85903129be0a7410c8217222658ac4be8ea332662624292833f2a694e8e4c5814f23be55e4b85969729be4e8ad1dc985130625fc67c91b11976329458092e517b24c2497799f3280e4bcc97c90a9130e2f845ce90a7171668ec96d8c192f765b54bf793a51a0247843278653216b32bc6d48d791316641c6869557268a34dc8598d1527d656fc85a57ef97da2fdc4c096b32fde678acf9d2e533e55adeb5b8f6ca9a74b44a6958c9a7ea0f6c9414f039e0663240bf97d313113eb67f591e0b19326344c0894d31923eb44c458c9a2e6262a7d6cfad131a26049b9898731923c0c2688da90d422534b209213228254ec1e59361283e02fc1ed8f63130645cc6bc892b124a33e48e18bed050e05fc60c8d371daa415c6528b8b300a508ca7997050296642c8029875259a4bdc80388d9197a2e7caed98fb1e5668c47e197bb25f25b548548eb52dbe3624950918911421bb4a894fad931a26049b9898731922534b4680bf07b64f44415905705f201e47d64fc3930233446698edb1dca3f0c3f88f8528c53eb64c6894f0d423c0c143817f32563eb43769604b18725f415198c29f5b053c7d693f1042563264c6898126e626144c1878f11ee26144c68981129a45cc4c592cd0d42484c8a08987050e05fc4c498c90796583cc02990b34b143060e682a32181631e67b960aadbf343485996deb17f26344a7906b2d1967862079a58a4af261c03a839b24ad4dce350894d22913b564c4977f130563ee4c383cb22ce6734c799741094e6962ae1c3fd08fa4e049fa95c2aa2f3fbca8b543ba5fe44549f5930b1a024c4c806943aad6f0b6cb5b50b5ab3e35f471594372336520c85a522d928e3e2a795c0bf12fa0a8c02083df1e55631647296d322855f6ebdd960b27a5664e40288032da64f32b6fd2fd2dbd50ee83f95bf28754c36989930ca913520c83f59fb91ee14947f5873933f55a067bd968129124d5ccc95945b28a474cbed52918e5a4a428e9d1d313014dae9b598c5205d394e0589042adc336a48cd4f858e5a1cf44cc5387a70e3e14b7050b9ae82596ac55d8ab217142861d783b3132d5b7e9f596deb047608c8508f991f565d22c12d357304a3db281fd0b3327b4bfc8069307327965d69899974a61b4c3483f50b5a16a41face5d41d3399569e68a8edb2f396366a0e8f90a8775c04a1d50eba1d642c4b6fd3d3327942d685a915da61e550c912d0851b1166a6acf919b1afa50daa94cd7d2a515fee65d898525f25feca755619a60234549f592ed327b4c2cadf93132e0265d683f943b9b424c368cd9482a14b34ac8525341a682367a7f9cff3261938ae7f98d92aa87550c9865529aa86364ac4bcd1b1a614c0668c9300a5db34646985005a00a4bb27facff525d94bbe80292ee9df73fd497752e9a5d24bba989cdd12625520e6e89482a32f465c7f25583ab0625fab0bd61713193ef67de8efaaa6b54d4c4b555f9c52557ace1d9c3130168a6d14898aa3db68bc4c6573dae7a2632af2d5e51319533ea67898c9c4338848f65015a02a2612ca2d9451309637e32398dea38b47144bf5589ab12261acfed9fd34a93a0e7188e82a7f74fec4bf5739ae7225f2954d2a912f960a623798289f43402c7d054e587fa5392805d00120156376c6e8f6e9e073c0c4c5898d2a52389c7148e2b130650ec1439422aa5326244c691a92a52261c1e586a51e06262ccba993d2c32260c14d84d12dfa66a4d2c543baefe2622b0cd1a9131a1a9489f880521be54a4781898b32ea2614b0c943b291a5284912915cac332614bc48982a2bb26244c383cb34b2262ac9ec98d0d4a46a44c0894f327a1ccc2b99295242644fc86f915d0d7e20147d39618b27b26248d489812b76261c1e5898d129e1a94781898b12fa02cc89f90df094e59044028fa7327a0f7c02096df31b2569c7b189833396462c151903eb27b46a44c686a5130a260cc9e95faa7bf26044aa93deab4f25f40598987022201d4ad38e5329653e467c8922ca7470b2488950db91ee25f415483df0082436aa70d0a925fd58ee71b9248a42b0c7418b92829e073c0c8d45619ac3248529d2c983194a4e92901cfab24053b0617c82fd1d816476c8e85f32c754e6e80496d8a35346a42688988b46f3fd4d1b560b994a260c4c28cbb2362582a9d2ccaf1fc960d6c1a93a4a02b1f5c3b39014ade35bc44c253459a1a4d128a6c1cd2299670e04599c327354536d2b914cab5b32bc97a5345a68a4bd468c55579a1a4c0497e8d19216633dc77351e791f23f2297ad2f523ce555a8d4d1a91319) (ReplayFast.packedGroup 6 0x5b4c4569349222e5dcca5450ad973a2c044bf903123c2191c5c592db0506262c0a792e517b24c24cf994072dfa3064bdd99f10c9e195432988f91b52129c6c48d7917c225f49cd95dd32ca26048ea90ad0c6a253465888ad348e57444c48d372bfa0cfc85196df1b3249dc22d8459080e6614b158e7d205e01dca63925ea15b2c049728bd9261267cca03897f20625bf460c97bb33e22f845ce91e10c8e2e2c96d939b2bba32946579a472ba22c644be864f0caa194c4c59a3b13022fb48ea938d1312272c85692cd222e32f43ca957720de340c85a55fda3c2193c329906b2bfa44fc3588faca9536614a545965ad4a2622b17d62f32c940c62688988a15b0a0c4c5814f094e498c164943d32ca01dca7b826b040e39448565011afd64044bc055adaef256b2982c6af260953c6a788980a0235bdc8089030b44f689c76f59659316053ccb25241a8624b4ab67c28f2d9d4b4e5ec8b0112f65e049698ee51efa57a49205779995e32f466297609eaf25fc3488f56a2af535480b587787be0b84c3b551597b2425488a92691dca5452bbac9232ee9684e3579a12a5a72f64bc0926927ce596cbaa92d2aaef2e74abb897ea40f3ad4a4f926927ce5d54b5950e7823e265ab28cfeb2ca15646afe93a7a74e53548374f85960225ec4be8b171f09427e97f959f27d6427abb0cbd9160225ec88a97cb1dca5d848c0959121cd4b4eac892d2ae8f3404c495515af7a5bb2a51cb01294625ea74bcb2f165a56442fa8f0a9dc3345487e8d00a9535594cf3962aafdb10b421b923ca80340c4bc058fbafae4f14bc0507da16641f44c3503197b245d485898f320614f165ec941b2eca41f49e257ef97b267cc5f08b9d12fe2e2c96d97eea1fb5f2c87e9114a85f260439c98f328163ca4b2c942ea93b5274ae850c997b249a49f38ee52eaa5ef4864543197b22c0496d931d286225eaabbd78124d24f9c77297bd2eaa594c5978b2d2b2255dc785547f92fe2f6458c8bed173a2c045c592db28fe25f4cf98be117ee26044bd96d931f65004a3897eca0fb424caf49526aea753549fb8f6a9f5f25fc29289012ebe3ebcba9907cb47768ec4c658fb92fe2f645c58b9d16024b6cc7d99f317c22fdcb6c94bb295151fe98e947f31f553c65ec8b0133e62f845f68bf7173a25fca78897aa34b2f6458099f317c22fdc9729309280e25ecc0c900f338a5d8287ed2691dca43f276bd8191dae403a9cdcb1912fa678ca9a8b2f165a5644abb9770a14b340cc9e57d19a1a340468a8d891af2262cbe8933b2e024c3c989907f2906466c6d094371b32366c6be845b1196549c852557d9d8e4522d1dda3b12fe1944cf791e113054b2eb4b836b2bd94ea62a993a8b47725fcd1d92cb130a2404bfe8982a59713444c45a3bb47626144bf897b25962404abe939b2ebe59bc8d2865330fd4e6e965897b130a55f44c484cf099634dc4c5814f05064e6c6d48d7916024b945ec930933e63064cf894072f765fec7708cf7215232ec5f08b9d12fe26045f790d717ee5accbe799791d2e4214a8a86550c8e193cbd396a317162c5c7d592db1e5632c4ba38d0131ca481c8ab9778aa2b4b2ca8a51a5a34a25fac72cd0d268a4c0468a95bf27d64b340d3949931c954564bf91e113053a5e7708cf716024b945ec930933e6501c60c97bb17c22fbc5fb898121ae5acccbc81ef259668ec4bd8985131234dc4c5814f05064e6c4bf89011b5235e4cf897fb21522e746c492cd1d2e1954323864f0ca65e9cb5181a729be2e2ca638b172a2a3eac96d8f2b1a1a32c4ba38d012c32366cb8291752aca5f748a0889524193a5e965897f23c2260aabec985347625fcabe8e970ca661fa74bc98534764b2cc44957cb0ff3a94c7a8982b1cb567c84f557192fa0a740f784b507ba55c4c7280931f9a61fc74b91130482056c8de557d92fa4b2c9cd89812f4e25fc32a91e11305624e99e98972b7e624c8e092ff2b3e55f2c49cd0d2aae4cec9f59893213f35f484f5889a3165f9c3cc879b20dd55f69f5957ca9e35fbca7896b3338b51c4ce258e592fa0a7406598e4a59713444c4569d92fe18acb4e5081a102260a770cee112fe261496589012ffa260aa2fd06f28bd3b864c29a3b25964e6c770898b094e25fc4c4988912fa499c0f78283313a4c54b0893a31305622648098892316194cbe3898126c25f9a9cdc9cb13113b86965898b347626144bf89891dc225f414192cd13065a5cc7a836b3196581a770c901130663d43c78fad2f8e3b3c400973d13015f1e14196a50caa233a933c97f130254ecb03c97f2c0e2602a8ac97d130a54544a58fd124ce162cbe35607ac0e431c7f552cb89a2262276fcd992cba1034c5ec247317950c6a188edf259542064729080b1f72c044bd98fb263938b6c0c94bb1c5952a65ec8b0133e62f845fb897b29523b847719901273552a65ec99f317c22fdc5ce92db12fe5dc4a5496e8a73746049cd56e9add26714b6c4e2db032403ca0097712639518e9e995bf1f2e4cec99f8d152b3e544a7c2d4b125a5544e6bf8e2b221665d2795c98121ae2fbc5ec8b0112f65bb4b7b98fba7de4024a548ee32301642e4a4929cafdb2f645ce897f2db25fb4b745031a63a6404b7b591d9afe38aaba3cfe513055de6bbc9746a13f38accbacff332e9481e4bf86550c9e5a8c7d59746aa6b))) (q (q (ReplayFast.packedGroup 6 0x2f845fb8981173a2e2c96d8e2d197a5b54bf78caf198a43f497a5571960225fcc3b90312c5e684c6868da9131642146bc898719f242cc6528d371dc2306432891e09dc325fc5ec92e5261267cca038bed17c22fdc4c08b9d17164b6c7168cbd2daa4bbc9789a0321525fbc9038caf27a63314adf8ee1213d684e4bd897f206256b4c3b89810506262c0a794d53426253cab8906b0f2a578488b920f228266140fc95652246490c9a39a20a1935e2c8648eb4aae326048379a13129e41ac907587792fe58bc4729956ab5b56b44c651a5ace655baad6c98b206268ecad691a530ee09dc0c581872ae22622c3bc97d053a53944c489cb1f9e61da8d2d1a52c5e5f444bf89011302477c329987ea34b260458c897d17da4694b52947f16024b945ec930933e6501c97792f12bba56b4686962f131636a481890851af225fc4c38cf9216642a46528caf1dce4f4c69b95bf213e5bf468a8c191a0247549c657d1afa2260458c897d17da4694b52947f16024b945ec930933e6501c97792f12bba32f4be7949d131256b4b17903112fe3d1c67b978b1a6e53c4b17897f0caa4782a78d4f113025f440fc97e6a9e353c48a095e10ffe20047d654f1931632f426784cb1a1a36a4a78911729f61e5440088f92f5953ee88b87970f2a5cf2a78c2831316053cab290851af25fc4cf38ca52932596c900ccaf27a63314adf91152402427a7a3d7d12d4a51fc4c08b1912fa2fb48d28cbd2f9e2624d1d95ad07c258bc141898b029e40c48428d79094e5134b39833f2ade3294b5c8caf198a34dc7a394f125ea306488a82752cb60824a7d9832afa3261c81895ad12fa5a94652898b28fe260458c8bed234a32f467c978b2c5e42146bc8d371e8f343485993d313022c644be8bed234a51fc58092e517b24c24cf9940725de4bc4aee8cbd2f9e52746d4897f2b7e427cb7e8d1518326112ad6c97d131256b414e962f2d3a25fabd3c6550ca25e9ab4ed1e12dfa1954b5155adac5e25fc4c091572b59611665e947f17da2e2c58c897d34762f6458091d52ef255dc68151578ff6478489f9a410ca641baad6d62f12fe56b440288031f5956b64c0950b206226044c489cb2c5e262c4bf91e1227e194c32786b12da6445c4be898b130e129cb399697268e0b1cab797a713026884d0454f193022c644be8bed234a32f4b6a94f12b595a964bf962f0c8e47827e4d1430f2e6822c19d3f506d260ca9cdcb0125ca2f6498499f3280e4bbc9798981163225f45f691a5340642a465e96d517c22fdca78939ab2532fb44c08b0125b633e44c38cbd163225f45ec99e328625f3ca4f976f32514e6ebbc9207325158be2688988a5974b2c4c55241963249044be5031931a262c5ec8b9d12fe2c044bd9031130e33dc429962f1b5223e48f096fd0c8e194c32a864f18322e2ca63814f05064b6cbb9939b29622624a6c8fab1f9226045f790d72d4a2c5c79591571a6e6114292878f259a4e44a6588d92fe206847d6915b11c65a749cc855322663bc486a8f46b08b35e4cf98be117ee5acc9729309280e5eec658984533e257748548d0d26024facd238d8913162e744bf976f1a024d14be896192ca663cc970515792fe58bcb7e8c191f92260486b8bd9160267cc5f08bef17ee5acc9729309280e5eec8188cf723c2191c5ce8b8b25b60a0c327897b0ca64e6c4c486552d4a2c5c7958cb1308a67c4aee90a92962261ca6397731316053c6d488531b1235e44a599072382455cae48d371e02162c8a093af27624b0cab2824b24f63ca47b7965d23263f44c9e97611a013f26b17897f23c219543279031130e194ca6397730c8e0a0cb7e897b27362624a6c8fab099e132c5ce8b0117164b6c4c5814f25ca2f6498499f3280e3064bdd99f111f236a467b8d790c6a2534baf8fc91f5e57f485696d3197a680c68692c32aca236488b90a9043650bcc3a998533ce2fb4bf7931d29323d5cb2d978b25fa4f4cbdf93072dee3294bb797812fa14e6eb17897f23c240c44c38653173a2c043238b8b25b60a0c9728bd9261267cca0396fd18325eeccf886551b5233dc6bc9a3b17c225f458c939b32ca57744c08bed23aa42a46589a472bfa3a94a9d8cbd2ede4c0c9a297d1194a55dab17c4d1131142b64a69141241940c66c48d79131668ec5ec8b0133e62f849729309280e2e744bf897b094e40c46d488f923c25bf4323865518322e2ccf897bb029e0a0c96d90ad296226244e584cb099e58bca5490d703de6274bcd93152c225a94b5198812746663c58b821b043232f4a9a8bef1e565f3c658976f293a4bd469b9a271af2262c203846f1b32593c652999b24ed689ecc29a272c565e7c7cd96bd327a19ac73e8d02ac5f40c44bf91e112f642b44c484cf0996272ca588b9d1602191c5c592db0506262c253967325ca2f6498499f3280e5bf460c97bb33e219546d48d891af268ec5f08ca529d658bc0f7989d2f364c54b0896a52d46090cc4093a3162e086c10a8cbd2a6a2fbc795974d2daa5e04657977921464fd4a4e8d031a6e3b7c69b8d7913160f5c1e2999b250664f480994772e093b7e861903eac5f478432382830c9e195447c898b094e26048638635129a3eb4b6988ad2692445cbb9962e9cfb2eccb295277af024292a54d1e10c8e0a0c4c5814f0c9e195447c84a71302431c31a894d1f5a) (ReplayFast.packedGroup 6 0x4b4c944560380ee0e6c93552a383f207bc4c0894d22915dbe5ec91152ede4f9cbdf92ceb4b7696cba456cf9d4a5d7c3cb93cca267516c89996cf25454ea62c786591f4e41d49d44f5b8cb254facb6d4570b1e252c4c0996d0ae61ab4399950b300e3a64141862d0c664a54402820f320e3d6cb6996031f4e1bcc9da8f6731ba677a969cb17197a5ffc969504193061e5482057cb997a5ecca1397cab38b34549f3979c9f0b261c253807707360cfc92f50b9af0242e47c24ea3a5ca2f649849407338e3a8cc6c50d9a63a43627a7d65b2b4a09547a7500f97b22c647ff8be117da2fdc4c08b0125ca4c24a03897d12f6606480799c52011439e6cc8d9b22c65c1422b811d21cd5c1e5ec8b191ffe2f845fb897d16025c1cb5997b31efe5d5491f9008afa75f4c4c65205ada623427f3c5131fcd392e5ec8e4aa2f70a0ccfb4e4b9faa3b5ab83cfff17c22c044bd8bf72d665ecc84997069e8307e489f57d3930a58bc4be97d31302262404998669d5b0f247569582afa758bc0bf962f12fa0a8c4c2897d2fa63d044c483df2c5e260c725917b008248147c693190e121c148ef976320a13d06b17897d054625f44c189852c5e5f4c1f08e4b22f65bf4c03914123ea1ab44a6964100823f147a09645131226144c59a292bb645dccb791e30772693ad14c2831316053c4bd9995211a5fc4cad912f26ae4e64a879a2928865952b22d62f130a25f40208e4b1e823f146528b0125ca2f64818930913165f4c4c1917b2dfa2e7cbc2940725e62f846d491f519f2261c356941d1b1235e488084712c8a192c32c8b8b2a7e4b6c69b8fd51dae4c64a758bed21524c7486c8ee72dbe5c14cb7811d023e120c8615645930a2344b22956922ee65bc95a8f6ca2f7601c8a0898b130a053c4be83e1054626144be8041240a3d048bd898b08da261423c8041210e54b49ab84671d26498a725c27b2fa758bc0bf828312fa0a8c60c894d130a010458c8d89197a35e44c58b0125ca2f6481893091306329480389891a6e5f4c1ef84d10196630ca6c977f099e132c5f695991b5207e40fa8e4b17164524b208fff130e33e49418be1280e0f145fb97bb29d65b5485492072bfa6284b6f55fd99f232f45f68bd916323ffc5f08bf716024b9498494072f765b549039031200e53ac8548da92c5e50744be8d891af257f45cf92db28624904c9499e319624e3468199a91b313f3e0638fcea1b32c644be8b0112f65b64ce290d8aa4f34346c48d792a4e262ab0cc7fb2b91549e9a28d012b7e549cb0c562fac5e260a818d30925dd68ee8d592b4ab5b25ec42985590bae4082c08d65d216255941479810a8034f9ca00535f9af236649af96deb35333e44c38d79131640fc6cd88cb08b6654497f93eb261b35e44c5900d267a56fcacf97011afa50de98794372619549e68a97011b32366c987845b11964c4ca9399a920fd43264c390b32fae5c04987931320fe520c8cd94371afa34dcacf562f92fe58bc86489012b5a19548ef55adac5e56b44bd9a3b2062262c4c6987712fe26244e584cb099e655c8d28987219234dc4808b0125ca2f6498499f3280e4bbc8ab8283194a4bcc67b8b9d17164b6c6d4908517c267d45f79a4d17ee53ac85491df194a262c0a78b8b21ae35e432897a718322c5cb598f2b195e3b9c84a9a471a026392864c97f2c5e432432a91e0a19358bc4bf91e112fe25ec4c590312c5e56b44c6987734762624cab89cb0996133c8d2898733ea2fbc5ec8b0133e62f845fb8b9d17164b6c9729309280e693465e8cf7194a5b5486492ef25e6680c854979b21ae36a48428d790ca25e9c60c96a3162e5acc1498f2b2ef25694bc08d011a6e624acfad4d523c2194432796a3298e086caf091412629455e4bd9a3b206258bcad6898d30ee25fc4c489cb0996133c8d2898710a60a0c3fd91570a4a2184480878f263648b4bd6858b0aa615c4cfa93b132ca1954a3e94db11aa49cc47188dd2342453c80f5965b2ca41c4b51515792fe58bc8ab865523c1455eb17897f22ae306432891e0a2af68ec818962f131a61dc4bf89891396132c2679957234a33dc58092e517b24c24cf9940725de2f844c39157349a4bc4d0190a9197a2fbc5fb8d3723822e745c592db21ae36a4b59978b23c232f44c5979b171642146bc86512f4e5a8c58b82931e565694bb78d01201a56fc84f918d26794696141898b029e07bc253944d234a59ccb0895f131d2682c12199fd28ee5bcc89182d90592490c923846f2141655e4bf962f11ca655ad09c7fb341161de4bf98772c5e19548f051a5894e51348d25877ac5e26044bf897b2b5a40c44c59a3b30ee053c141898934260f6c71689010f1e59bc76a88532ebe5d4cbd68f390f724f8a76ac4cf0996261c4bf89010a4a260439c898b218e18d44a692cd23a23b54bf881e903c607e478f95ea9c5b684c686897f347640c4b178bed17b22c04cf98be117ee61dc5ce8b8b25b64b949849407130238b46d4898b210a32f4ab88ee112fe25ecad694d5130255c4818828313165f9c75281f90f2a445c9654ee199ee34dc65296d521923b848fa8c189dc35fbc9728bd9261267cca0392ef12fe2fb45f08bf713022e745c592db1c5a4bc4d0190a9197a35e44c58ee11a42348ca0d93c510923c2cbb797812e8d43f64bf8bd925ca4c24cf9940717da)) (q (ReplayFast.packedGroup 6 0x329458092e517b240c4b178bed1d464bcc4c0894d2802619c4c1878f11ee36a458c8d891af2262c4bd898719f2583c9b1997f0d5a2e2c5cf941d201e4364a758caf1dce42a4afd8d0d2aae34dc85993d32dbe4d7c9f595bf1b3611648ee91652e025f7c8c09437259e647c6be4f85819645ec0fc97e6b23f4e34b555175a2ea5c143ee991f1f09583e67c8987194a2c049728bd9206258bc5f68ea325e65004c3389830f1e23dc6d489891b1235e44c58c192f7653ac854960f1716053c141817f2e0e236426784cb30ea3b9c0e681cb0392430cc33940111ee260cabc8cf92c5e3a8cbdd8ca52e0e3b9c4be89890196262c4c384a71b5264cc69b962b31864c32861d8dd078a34dc86196dea80313444c4583ba0ea60ea986ccf92e0e4e946809867130646c465d8ca516024b945ec90312c5e3a8c97992f92152261c58c8d891af225ec81f8d991b3642cc46588c925fe46049f58ff920124c3286ccb0125b62f648008be117ee4362986c98b1b36366422c8cbb1b123294b8393a51a024c3479a9401308d3a8e58c897d16024b945ec930912f6501cce38ea331b2424cbdc53b5930212d49bd5221a23e488298ac17d29c9619eb17898530ce00e498a93b508fa262c4bd898905c268547d49569067a39047239a55130614549de5867931a58bc0bf898913164ed4b1792b3130a619c17083db2a4e3f34c12987323ea4c52c12c98103de0a6cc8c914b07f60be48795867ac5e262c4c4987313064c549da814f2752261413d92b308fa25f4c3398c300820f7c1519825256a023c9fa5873ac5e26144c58989276a4acc4bd93151306214c23e9873029e0a0cd2f89811ece0b841ed95271f9a624c4c4898b276a58bc959898507b60b84d2f89810506053c4bd93151306214c23e80cf2b724fd4ae18f772fe63f2c9a392a31d4a53643cb8511036261d490e5893b126697c4c084d11306145447290412d9d624e5c584cf0996624cb1793b52a4e592460c9a5f17da260469b98b8b127624c7bb87ff0f2a1d549f88f692bc24f8c13e9141052a5594104967326ce392493c838f07560e9cbd0958530523db2c49d06f2fcd3d9e98a98732c5e2624d2f898117da30644c1894f1a6e3d9c4c4898309a24c8a7b3cb8b1ece62e4d209a12b17332f46528b0125ca2f649849001280e5eecb6a8be12c5e50744bd946b33c632bc5fb94b1162e4024be592f5130a40c48039a03293a262c9da84d11b524acc4c19315210a35e47b894d5173e4b4c68198b931253d9e14182a32c1162e667b84a7289a59cc7b45649ac924fc48bd5873ac5e26144c58989276a4acc4be987330cd69560a7958b850605fc0d45201af16480294dc07704ba0edc94d53159312262c9da962f2566261c4c2944d094e59cc7b49527930a11f401f82fd1f9565b60389666afa74fd495a53b5a76a2632a00cf7928014ed69da81ef13165f4c4c1996d12f62624bbf814f276a58bcd2f93a9197a32945ec8b01171640045f092e52612501c8fa9a4d2daa40c49799a0317de2fdc86b941d296226146bc8d372a4e13444c455279b525bf45cf92db263a5b64657949d2aae33149f59527130a0f6cd2f814f317a3a0c19f9357094e0a0c0bf826f262a632cba48365043e08741c6552799ee5e2ca939115212a3344669958b24d266e4141826f0996133cbcd9a552b0a2c5c9c196153172596a9d4c97b0b1e214c4a587fb3482515c89f8f412eea5f24c7b93a90d661ad483a96d30a223d9c89953b5b2da26048fa8bd91602260c4bd97d332da2624bbf8b8b20022f845f68bf71302253465292e520624c24a0392f32c5e5074a588d89197a35e44c58c19050605fc26897bb2c1236a4d0196d505462c5ca35900933c65f2c657949d25ea4ed465e8ca516024b945ec9309130625ecbe9996d13125dfc5c59001280e3064bdd96d52c5e50745f0817f130225341419609054651accf18caf17da2fdca588b1720125f2c97a903125e6680ca4e91490d5e07e42688da92ebe262c0a788531b1235e48e09a41202e5864ac8915b1a6e14448a08b9f2be6604485253b5aaae4d149838d372b7e549cb808cf7286e52a46be8b9f2769429696990a4b2db65b486b8cf9194a2c049728bd920624c244c489832efe2e2c800940725e62f84b17941d2022677cb7e8b9f25b6392cd0190a9197a5b547ea8da91316053c4c384a71b1226146bc827502fe09bc26584cf2f364c54c5e8f4f1d6a42845f7931d2db232bc66291151a0243246bc898b1a6e40fcb828fbd0e0e3d6a864cd0d2aae4d1468a93072191428612189870d5a253411096412e92073c9ab98cf21420b24af3596dac5e25ec80889810d5a5f4c0bf898913065dfc5c58b0133be5bf45cf92db283a2f645f6931d129a0a0c67c8ca525ca40c49849001280e4bcc5f08e4b340642a465e96d51faa36a44c5814f130e129c6c489851af209d426584cf25865594cb68d37230a2604b82965d039a15a43799822a30b5b7ca4f8eb52db246147a759df89a22622c6ec987067e129cc5899691ed9404667c8ca5183258bca0e8bd913062624268932334be5f4c4c394a920062f845c58b01173e4b6c7ea8bed263a5f2c68092e52062401c98494071c96680c8548cbd33c65e2c6d48985131636246bc90b325fe40349838d37207e4c346cc8d9b08b2116c4659010a76b) (q (ReplayFast.packedGroup 6 0x2f6481893091d3a68cc97998672a624ffc83c950f171640045f09a4d29d62fbc5fb8da92c5e67bc4bd89892802262cc899315029e058c86b8d37296242148d88d7903de0a0c0bf829b2f366614cad97f12d2e133c265939903a233dcb0a999f215260d4a9893ff1306262ccf7814f275160d66869835276a452cbc783d5162e695c16d90092dde5b647e692011c6632ecb7e91c4b197619c83c89830f1e5a1a74ed5311306619ccf7897b0f1e4ffc83c8e9cad2f262cb4b836b3195644ea9893ff23ea26029ffd62f30ce260ca9893ff26a6644c4c4898b1cee44040bf960eb227329458092e517b240c4984962f30ce260ca009531130e4ffc9a98b8b2002501c9798be11312262c3c7941d029e129c67c898117da0a0c5fb817f32264df45cf92db1c964c74a7590a91cee4404c3a969726ba537c9ad82c92eaa3db4b6c8077195e64c41038fe51ca2573a73bc9830f1e5a1ac89d5311306619c9ff89810d5a57ea9ffd5312c5e260cc3399ef12f62624a00898b029e261c25383f9030611b426493ff322639dcc6f9731099a63041ea93cab01f603c4c058df830611dc9b898df13020a6ca52816303de0674b5855319306619ccf7897b131252c44c59401210a3294b178d7916024b945ec9031261230648039531029e697c141817f13022fb43c790252ebe34dcce397bb29d641e426784cb1b5242045c5900117c22fdcb598caf348e57447c2898312f62624d2f898102fe0a0c430931b129e684c2c68523308658227c2cd0d1f0a260c3c782832d0e440496581f92fcd3e1667b8ee72d0e61d4a4c93d32b7e427c68a8d01212a5bdc8048f85162d42064c1878f21021d549e65531a80258bc4c19867131241e42679531130641e49918988a453260ca2693f5245251247b4553193161e3c0bf8283029e261c2539687259a61d4b4b998526ba54c416498dd00ee60bcc675229930611f41ed82e1289a4fd47b49059007e48a48e75025829e424cc809024b3df2634cf7962f280225f4c1a91f52b5138f671e938ab3df58bcc33940112fa56a4cf789892f12261c19f83dd2d72262c9669530b26332bcd2386ad1a0264c4c2590b4aa6305fc141898b26ba6614a989696af135e244c1550fa6a6260acf7d9ef12fa5004c1a962eb3df67bcad4898330ce1ab4afd53cb931611144c384a72e624f2c7cf98c12a1e637494f9258ab532634ad4962f12fa0a8ca00983502fe0a0c4c494d903f25f9aad4c98b130e129ca00962f256625f44c198672b5213444c455a9a0ee23dcabc814f02fe0a0cb399697330a4d7416482c71eda56a47b4807729ee081c72890baa80350044c65603930e42c4b2e87dd0a26580aa00d867130641e43c788f7280258bc4c5897b2952214cc7a8ea30b1e4e1446c9075271e55e4a4694a111c6053c8104ea3b0ce41e4a0094a9130658bc4c4898b34be2604751814f02fe63d447b97e7311255e4b1495ac9d47329458092e517b240c4984962f12f65004a588ea3162e6364a0392f318325eeca75986720f252a469b898331ea36a45f089891af2262c4c08bed129a5d7ca4a95171716053ca0e828302fe51ac80499e3195e691cae890251dba424c79690b12dee67ec26784cb271a428c95f8d0331c940862a9902121aa4522812c98310a61e3c8b8902530ea4f8c0e8875d0f56667c7b75517aa2e260aa54d867130658bc4bd94011d4641e43c788f729524d8ca50898b2af223644c4960f130e0cfc3c794a1029e163c25389810e661ab41419757217e61d49ac902503a24d6c9cc926b333e01dcca454a9ac5e2624d2f8cf9194a2c049728bd920624c24b17897b280252c47518b1731b2501c9798c192f7653ac854898720f2619c4c1878f11ee36a44c48d891af2262c5f69323099e132c46794a92af22e2c0c29989330a5fc40a79009195e3b9c0e781c922ea656aa4ac94d0f1e23dc4308773292a3f442b9974b204a1f54291851d20d63dbc7a88830b33f1764c68551791ee63d44c0975f2a2d3a8ea0089891306619cb17898b12f626347518981333e23dc3c79a5f211a42442c7938511b24e3cc25957911c6053ca508f8710a663d4a63948b2eea154ccdf4f879302260c3c794a12c1e262ac68c51d31a1667e26889889d472634a0089891306619cb17898b12f63a8c47b878f264623649c788cf2af2238c0c2814f2e62667c848858f23ea0a0c4c3987526b24d74a6f98dd039e4e64a2183c5332a5cb47c3927cb33f329458092e517b240c4984898913063a8c4c6932317164004a0392f317c258bca0e898b029e619c3c788f7119e0614abc8da9280236246bc897b1832697c7c28283330a5fc4cad84cf09965eec5f6898719f24d740e794eb295242a45cf92db33c64c746578ee722eb33e44c38ca513066374a2183c522ea5c7469b999f207d3a8e26889889e233c44b884e9db1ea5d7ca46523d931611bc931923d1d3a113c7b65401931a25f44c4898330ce58bc4c5897b280223dc3c78ea334be64c4abc984b029e403cc7a94c7291a41d4a73997b1ee6457c7c68e2113061e3cc9898f520ea57ea710c3dd2afa47d4bd18e211f9a3da41c38e8b32fd403ea00986713061e3c47b962f13123a8cd2f9363294255e4b07898ab2ff3a1c931560f930e5e6cc4e99852fe2133cc6798dc9d4725f44c4962f13023a8c8fa8f849d47) (ReplayFast.packedGroup 6 0x5abc909544b930a24043c7908b28961db4bd659ef97de2c0458b900b33dd4e464c285250f1e4e44480898d1cc61a844a687390c6a642c9099169273e249471f965f0ade3eb4b9a876f202a21749df8ee92d4e3dbcb0b944f1e664a428e9c9810e72474aba9d2e52002459c8d9900b347b5e9c58b573f930e1574429973f34794de64c484d132a6260c9bc987ba3c2193c32994ceae7326344c18981129e5a3440188051f594de69bc898909a2654c4c19739183261ec9bc898909a236a44e5898d32a64c5c6bc8d372e86260c4bd94b12ea6261c19f8e832efe47845c5970b2d26262419f83db1396132c1709445096a572ca269699284a0e64b6594772d865e7cb6383592d4211bcb84972cad273624b4997a734a55ce64be829d2d39694e4c390b31a1a33e46528b0125ca67cc8b392ef200e694cbdd94eb21524bf49f58bef173a2c5cb9c8bf72cc232bc77393d32dbe56fc6cc8d9b2e022324a1b97bd1afa4cd484a96aaad27193c1ed898d12f61a84caf894d0c6a1ce4b4991e722c2483c79f94d91fd6456c14785510ade5c44ad186e2aea70f6cba9587ba6f2697c4c4575389a2478432794d50aba214c4999a3d298e4834354964d2e7e3b1cba98755067e50141ce987aa6f326044c686a113121344ca9898323c22534b8592132d5f260435082830d8a5abca6c536fb1e65d04c7551d393021a844c2852512021e3c73191d320e652d49b793792de245b443285b50a2649c43479168a2c308b41178386b2a7654c4bf9a5f1311654e4bf898913962634ca989810d4263e48b0897f131a26044a786a1131215cc0bf82830d8a5814a6c5161a2f625f2ca9c97f32a6697c4c4595392fe4c5c6bc9743283a654c4bf8989139645ea912c983130a46c46528cbb2daa60044c484d11b5226346868d37195e4e94aab934527d656fcbf3898719f25aac8598d7d240238ac912595392fa540e4bd94b11832329458092e512fe2e7cce5916725de401cd1897bb29d62fb44c0898909a236a44c68d0d1a6e260c58b94a33436558c6579a472ba2555c9f59503130e33e48598ee727a656fcbbf8b8b2ffe4e34b558d011afa3454715909f244b4894a1b5503931a260435097e6a62f26244c193172a06263449784d131f21aa44c6892f31f21a9ccc85503931225fcd2f9502b3d7200ccf55503a62e26344c086a1125e63e298bc98d125e442c69b8989183232944c18b0125ca25ec68684d10996133c6d48e6311be4c5cc4d878f0f2e1e544c28cbd2c9a482490995f71d8e540cd2f8b9d33e6459c977900732a645844a68941128a2e2cd1e93ad17de534c96d8cf921663a0cca797bb2a0e53ac7ac90a9195e3b9caab8cc527a656fc7cb94671b124c2c989907f2906466c6d08ecd2d564454a8793e72cae2c5aa81c98d125e260c4c484d1262e626c3cb87952c9a484c4a68980a8cf3314ca789891d06541c85983db1a1a34dc6528983160225ec17094672a060e644be8b172fee52c499a950f2f023b8a98bd31712fe697c4c45317931a26044a69172a75b261ca6393aca2c3193c8b05919a89a682ab4cc2fd05f20f6c17096993231595e1f09657262d5c26ce49708ae8734dc4c4898d131624bc6bb8c19194a260c58092e512f613446d497432802644cc4d878f0f2e1e544c28cbd2c9a63e490992091d8e57dcbc18e83329e33e4a838ee5131226344c5892f13061344c89989b0f2e1e54b2698f90f1e26144bd974328023a0c90495f724263b1cca79507139655a41ed90591a6e306458092e52d6a25f458b94b11f22459cd2f8b9d2552528c8d997bb273a225c6cd539da73a6192772cd8926464e74885894d17164004d298fbf2f7653acb6a90a92dbe3b9c75a8f592fd6595ca355865930626344c5989b0f2e24bc3ca964d24125e0c67c8ca516024b948b392ef200e53ac854878f197a5b5490998f912f65d0c46f8da91aee61944bd8ee71d6a3d6477295812c965db42ab8ef0b0cb5b7cc32957326ee4a2ac89d913280150ee75a943ab22725fcd2f8988a80326344c58981129a45ca81ec98d1302262c4a691729dc7340ca3153c78aae175c9e35377930625ec289945d21ba456a945c7951316237c4bd928b26ee5b2430b8ee30aae1e8c778578393165e0c30b94c6b4b725fc0b184b534b5571e4c18853131a5784baf9967298d5d0e4c5892f1306261c9d6855d10a65e0c40086172da65d0cae3556daada40f28e9cedd130a1e3c4c086a1129a23dc8e957b792f6163cbdb50c182fe430286dcd0d2166460a942c78f25093b0676090dab3df2fdcb30562f8f1e5a1a78acbb3281619b478a55b9a89a5f0cadc550f960225ec88a90951d2e4cd2aacc5bf2e21553eaa787e92ab141e632c879711a1649e99e9926aedf576c4bf83df22560aa40209a0502ba08849fa92c900ee3a52c8dd0b32019504685992fea477052491d5a07b40e5042ad0d781313a596a9ffd3ff12fd3c464bd85d71e21565e0e693572cb201dcacb95a132353b6e88a8edb2edd659eb699966a7ff073401c9248aeef25ec4be94b1162e2c045f098d92e714dee5c5900b17b254d4cc44e279c4e4deab23c6152c8d4dee4c08e2f26f62764bbb5365a94645f2d22da4526c954c64c0829b03de4e0ac33d3e730565692b23c6492c8d3a7635a8805241d632e4c68983319644046528b0125ca))))) (q (q (q (ReplayFast.packedGroup 6 0x2f64818930912fe2e7cce5940725e62f84d2694eb17de2fdc4c090d713065cdc4c698cb32a6237c6d4897b12fa2c5ca5194b122fa5b646579a472ba2555ca0e92cf2ba64b24859897f13065cdcc65898912fa507458092e517b24c245cf99cb280e2f84d26898121ae2fbc5fb8b17294625eca58917d2db2329481892f329d632bcd2395d12aae343469b898d1b520a6c0bf9a5b1b124a148859323197a2e2ccdc90a3271a4f4cb6f94411aee4a240a798bcaba7261c67b8853125a1d84c2a957d2ba6446ca7199c32bb60a6c9c1965b222a4d146808d1513120f6c4bf8d3702fe133c2659859229a5d9cb1b94a72b3e3624a20590793065cdc4c698cb32a6237c83c90750e0e441a964c98d32a65cdcc6592c931f245044bd91c9130225fc4c4898311be41e4c8383e102fe629489f99eb2a7e2014a71986f1d29641e4bf89810536654c6528b0125ca2f648189309173e672ca0392f317c26934a7598cb131a5cdc96498f9125a33e4854914112f647245f78bf721ae34dc4c4898311be41e46d4897d162e528ca58917d2db232bc773941d313a6294b2d92cf222a3404c8d95bf250a4c8c885913f320e54fc65e8b8b2bee4954c3799b932a25e0499e95b9213e36246bb94472baa59ccd0552cf994a260c6628ffd197a4b3c9a98b8aa593654cc659737131a260c46f907920ea1c1c88355a1a7a648a29d0c27b274162f6c5e95a0ac973c2cb258077272e4b22c6bd8d7130538ae6be8e2b221665d291dc157247556e6c9395b8a393260c4c6898710a61fec8e48761125a446c46f93512b7a1acc41296d32ed65632be1d6332a7d56e6c8d94112b7e3e5c88595b8a393261c49691c8b09310fc2569848a45356fcb559228b2db0a0c0a7996d2f85654e4c484d132a65ddc4c298cb250a260abbbd77709a22622af7d5f125920524af757779312654cc65898311be5ddcd2f897f28d6032cbd3904aa8d730646528b0125ca654c5ec9031200e4c244c4977734be67cca0397bb29d62f845ce897f21ae260c4c698cb28d667ac46f8da9221634dc141897b12fa2c5ca5194b129aa54d46579a472ba2272c99184cf0996412caa99285340255cc7d68b8b2e16261c67c8cbd320e57947b991311dce33143589141282254545f78f2b314a340485c991b324e56fc7cb95b932ea36247158d7d1aee6464961947733fa5adabbbc983131a654cc65946b33d626244c09777019645ec4bf8fad100a3f22bbbcbed1302260c4c69953319651accf588df1b52442c69b8989050630646528b0125ca2f648189007261225ec4be9777274e46cc4bf8b9f2f7605fca0e94a326ca53aca6c985d2aea3eac6579a472ba24bd4a61898719f25044680991b2b7e3e5c99196cd17164b4cc9395b932ea36247158d7d1aee053cb3380712f8549a69349866a987260c4c699eb10a61fec49694c32ebe517c3579966a8d72624268995331962624141898311be51ac065917b12fe23e482588d92ae65c2c32987952da653647d597a7201151ae4c199533196237c6d4898907b634344c6910b1a6e0a0c60c8ca516024b945ec9031200e4c244bd897d162e5ddca5891b32f7653ac4e59323250a2e2c65e946b2daa4deca4e8caf2aae33147d090d734be465c4bf8b9d268a5354c4d9a012ae656fc82c96d31f2e5d646528b0132a625ec4be94b1131a260c4c49323162e30645c5946b26f632bc9728bd926125ddc8d997bb31964a1465e96d51f42697c66290d7232e4d14818900729d65274aab8d372b7e3e5c4bf989b11be55ccb6989cb07b6680482c969d29aa2e746d48d0d05060b8425a916117de5a6c4c38cf92d564dbc898833f2166653ca89965b25bd5d666c495b92d564a2449687612ebe531cb5d911b17de3cacbac99dd329e42e2804c98d130241bcb9e8f0920e55a6e4968761298e154cb4d911a9f43306458092e532a62f64984977723665eec4bd897d296226344c1898926462c5c5c5946b26f63294818900729d6632c9428cbd2daa5274aab8caf1f42237c6d483db1a1a442c69b828313022fb480497cb268a4bd4adf8f97206e2634bf3892d0d5e571a81bc98719f25aac8598d012b7234546c4909f05c235dc0a7966700e25f0c4bf94d5218e626c39c9036ad375a6cae55161845e0f6c10d822d22c24fb4afb89872b124d9c870503792fe23e44c095690f2a41bc81b9073298a46ac7c69a2b1f9555d66528bd92eee2fb45fb89833196237cb1797ca9f93237cc4d87951f915106adf92299f2e56e67669974af8751344c197c32b723da4a93878f24515b36b669440b0bf617caba52d992fe010415183e102fe4fec86092d92d51654e4c4898d130625ecca984d113964de44c2890123be193c32996af317e2604a2597a712f95abe4c1898909a2654c9bc89851202477c4e596af131225ec4c1898d09a2654c9bc89851202477c32786532e7e0cfc8598d0d236232ec60c8ca516024b948268b8b2002459c977900725f21e3c8a18da913964c5c6bc8d372e8652c48e997532f765b54c0092fd27d64e449cf898d298e468ccbe539f99f2582c9e995bf273e306458092e52002459c977900725f25b54c008d0d1a6e262484284b5240267bc14e919f088258f29cfcd892e0250dc6be96ab274a5e9ccf756af92fa5e9c4c484d1130626144c6890123be5c2c4c086a1129a) (ReplayFast.packedGroup 6 0x654c0fc8ca5130630640f7898d130245f4be584d1313636a451c87970f2a412c4c484d11306654c4c6917d3196626c3ca8da903ea07dcbe5898527ea32f40f78bed13022c049728bd92062329460c90071a6e4b24686930903f23aacc9c99f3280e5eeca7596d52efe5f9c7d68b8b21fa5fbc4c38cf9218e52748598b1923aa6114aab957728c5412e6c4910b0c6a412c4a697e71f5a4024cdd9213130e33e4863867510f635dc9cd4eabb196654c4c484d1130645f4c4d87950f2e07bc4c0897d0e7240268048facaf9745f44c498cb130613443c7989aa2fb654c0f78bed1302263458092e517b240c46528c19200e34dc4c492c91a1a4c24c6581f9130625fc5cf99cb17c2501c5fb97bb29d645f465e96d509a236a4be5898932a609ac964917d130a0f6c0fa81f727ea25fc0f78981131a07e4170952708fa4864c738fcd2d863aacbf39189130d5f2e6c4977f2fce2e2c4c38cf9283a4b6c85990a9240e4c7497f93d32f965e328c4c97f02fe11f48c483c9205e572c2589848a2fb260c4c498cb11be1e3c2689686adeb3434b7a52c9b2a609d44c492c932a626340f78981129e07e44c184d1241e200c4028faca593632c4c192c9130a4a142688988a593654c4c681ef1302253c0fc98cb241e2014401898311be34dc4c4897f03ee07d49fa92c922fa0a8c02082712f6a3fbccc99a5d31555ed64bf82a316024b945ec9031194a30648039309173e672ca0397bb29d6654c0fc81ef13022634c6597b519f242a44a7920f31a6261cc7c8bed17c22fdc5c5941d25b64c74c2e8ee720ca4a144c15065af963404832993912fd41966c4910b207e35dc414887b20c945f6964995303f207bc4c0898d3196253c907898322fa591ccc9517d96024b945ec9031194a3064803930912fe2e7cce594072f7653acca981f903de26044c698cb2f6a33e4854898717da2f845fb94a322fa5ecc7739411195e4b24c698d3713062e2ca0e97ff271a3404c8d95bf1f2e4b4c4c1928531954b4e9699927288236244c681ef130207e4c698e2b1aee5ed44c3898912fe5134a9393f0a0cb4194c0b52c989a22622ca9d95325925cdc4c18fd723525bf44bf4fd7a5925cdcca9898d0d4a260c7eb95fb13093f5e4c199532e6e5bf44c199532e6e4b244c4897b1fae25fc4c4898d2e6e260c4bd92c91cc6654c35287111302422c1549511329a252cb1997c32426477ca67827b124a48dc47888f51eea3e6491986c92f6e3b02845c97f25925cdcca9898d130625ec73186a512fa422cc7c8925227e437ca2b882710563e9c8ef967111e25f94a2d98389faf25fc7eb897d07be01044c6897f1fae25f44a786a531f23a7474c8fa7054609ec9ec91df1f1a576cd028f9904624a5ca4886c12fca58cc368961b345d3f5e4c68fd70cae1964d1752c993065cdcca996fd25915e36b559440a593260cb9b98cb25925e344c25441a2165102964d953259268448fa8986b42325fcc659a112e6e654c9648989335a5684a0e90b31a1a26343568ca516024b945ec903126122e7cce5940725e62f8469b898311be36a44bd97e719f24aec4bf817f05060a8c13d804131960f6c46f907912f6024c74193a1021e163ca858e392ede177c7de88d9332a5c4432b9052a5772fb495d8d89250a442c71c977f197a2e2c96d8e4b29d65b5485492fd21b24a144bf817f05060a8c267804107b6665437f95db246e5c54c37902d2aaa618495a90f5319e0224aca929aa1b343644c686ad12f6163c399898d129a632c885897f02fe0a0c151897b1e22592c75a96df1aee57b49619367272e5c442ec85b7227246b494a8f7f1f32565cba450d996324364657949f348a33149e98e9724514aee4bf817f054601041ed82e1257666747ae870325495686ca992c92b4225ecca9973731964b24d08897d131a4dc4a588b01162e66246528caf25ca2f64984897f173e672ca038be1294650747259a4720624bcca7595d12aae52dc5f68b8b1a1a34dc8599a4532a625ecb9b98cb259268444be8983131226349b894b116022c5ccc48ca5195e4b945ec930912fe2e7cce5940717c2528ca0e8e4b348e40c497994eb2ba2555ca5b8bed1716343469b88df1b5265b46bb93eb1db6260cb9b978d31953b6e65e8cc51db64d14adf8e2b30e25aaaad0d1f5130d69166528caf1b52260c6c49285221647d465e8cf9198a691476d95a0a96f3294657897f02fe0a0c4c194b71a1a34dc4c48e8322626294b218ff730b23db2c52d0b31b523624942910b23ea38e465e8cf9314a3314a4f965b27a648a2a5bd1f5130d48a688a9228b4232634ca992c90d5a25fc4c489832e6e632c46f907912f63a64d0894b723da4724c7c94e31f4e4f6c95c95db2d0a61bcba883df00820a8cc539a051f3248cc43c9939216d5d46356894f313e25fc4be8733050605fcba88fbd2a5e603c7cc93ff2e1a57ba7decfbd31c55d464be87330b1e3dfcba883db34754b264bf898913065cdc4c698cb32a6237c4bd898125920f6cc839a4d00820aa404999ed27064a14abe99531302693496489891d0626044c4912b12fe0aa49c199ed012601041ed827b02fe554408784cf228e05749fa96c31d5a0464c6d557d930e214c496876130aa55f488d99c32f46578ca718fa73082576cc3791e2b49b641c4c492c907b634346528b0125ca)) (q (ReplayFast.packedGroup 6 0x4b9e973991cae035c04aa19489a6264c04a4454ed931a251490651c7a602471ac8ed91d260163664c28f6b22525cd27fccff917de2604c6c8f5929da30648d48b9ca67742ccacf94151a1a5e2c99d917d267e5f349a09701261e5b84ce551c7a38e36747f0907eb3973f848e3907ea60b4c144c652e5a5ca672ccf95785b49268d4bc256e19b465b82980cda12dc14d0e6be93429fc336a47f053139b524c4a8e3cda9238d6006c009300ae675ccc98050a9a1524c0297ed80125f94bfec0092fea3675ccc97f500ba01646ca79ecf3d23655ceeb9d8d02a22b4454681514d839245329b5d36b12fd60eec1d898c9c6338c4aaf5619ac322632bbad775131951160fd9444a45b218c9164fa99f522612bfdd2f12ff53eeebdd99f12ff546fe8df8fbb2f7d45465d88bb329ae45428d1c80123456366c6c99f2b2a7549c7b457cbaf9609d4ca957cbb2a607bcbe5898d3196654c0fc8983296226144c484d1329635e44c5878f1b5209c4132826b18322c049728981129e56ec4c38cf91a6e1dccc3d913f264658bc47b918b12fe2e7c40188051716400c88098f9283a4b6c8b392ad26ba249479e97bb2ac6582c9d28d01323656fc7e994b1130a1dcc4c098cb32a607e44c1897b10c23ba4a3099450aae5d127e9c97d16323f4ca5898cb12fe50748018b8b16022e7c96d8f3d2ac64e9468092e522ce4ab4bdd960b130626148d88cbb194a26048e18bed200a401c97c90a9131a253cca981f912f64214cbb8f9b213e4cf44158f351f1e38ea7e9cfd32276209c82d57cbb2a607bca58898513065f2c3c7898d319625ec7319953183246c465d81f9194a2c04972898117da470c802900725f241dc853989b1716262c6bc900122ce4ab4bdd91d32c5e253458c922511ba484cab1892520165d3c362873b296941dea588c1916024b944bf8b9f3396459c95697bb130626148d88cbb194a632c4c091c317da401480392f92f96654c0fc941d20ee4a145c5898b1af24b6c79e956324495f2e2688988a2e323948b84fcf9f9e25f2a58d95303de2604a58995303f25f9c4c654b1b2a609d4a5897cb3196260cc3d995303de30646528b0125ca5ce4cf9916725de401c5ce9953131a5f2cc65898312f6398ca588da919f2261c0fc8981255a5eeca7590a911f2478431a894d0c8e194caeb8d3722e6484c5c58d7925b63c54a5897cb32a626344c191e10c8e2604c65894d22e6262c4c483db099e132c0fc92133276193c4c3827104ca09cc135944d30be262c4c0995f0e7241ec86394b51f1a5b4c37695cf27da445c1ca839b073210cc215843921fe552471e92392455617e4be93f10d8a00f4c2f94b49e2b362478a93491e7a3eb480495631e1a3c2439d872b1dce4a5cb6f924f0d7e3f9ab9cd95303de52c4be598cb2e722604ca9898d04e209aca5897cb130e632c0fc898311f218d48f0894d1312194c33a995f2d1a45ccb20949107b64024a5a898b1f1a4d2437695cf070e11f4950902f087e668aa58d95304ea654c0f794b09c7b390c71e54b1931252c41ef84cf099633e458092e512fe2e7cce5916725de329460c9007255a5eeca7590a9319626045f6804132a62634138827304d65f2c6d4898703f2260c4bd941d1a6e40c496c994b1af24f7c253977f17164b6c79e9563195e3b9ca0893eb2cea654c4c681f925b2437c4c094b112f666742e1956cb33b654c1358271296226344c092d9129e07e4be598f90ae666746c498cb124a260c4bd8e631f8630644bf8b0125ca2e7cce59167255a5eeca0e977f17164b6c79e9563194a32bcd2395d72062261c253827307be01049ef994b1af234dc67c92ef200e53ac8548da9216620849e39495197a3314a1d8d992162548c7388f7928ba0224a219a4f021d59d658c96753186566487393fb1b1240fc680938d2ff22cbca3891b70bea04940918e71040243acac18fed073241129fdc97f00824fec860992f319966764bf80413196654c0fc898308fa6674a5799230d861afc2e19558a5b35f2cca9898d0996133c8188d3712fe5074a588cf916024b945cf99cb22ce4bbc6528c19200e4ab4bdd94eb2152632c4c08bed04e209ac6d4898703f2260c4bd8d0d21660cfc97e92d9129a5dfcb1f9173171635e496d93eb1e7a558c6578ee722fa5b7cadf8d991b36458cb8084592f2a39c446594372fd635f4b55938d222a5fe46628b19197a5a043c79602a963654c0f7898912fe50744c0897d32a62634c6581f912f652c42c6904b129e15ccc7c98bf0d8a5a52825c98d206226044be98cb2096540aa58d4b132a625fc4c1803f1ee250744be98cb1302263413597cb03f240f44a78573317e63e4d0298cb32a607e44c08573131a253c79386c5252d68168ef95db340a52bc7cc9232a07b26044be898d319640f48259502a963654c0fa98cb040608144bf941d18322c049728b9f3396459c4bd897d29622c5ca519a1b23665eecab18ca5195e691c5f6898119f24bbc80394eb21522634be589831cc609c41358da9130e07e49f890131a6e40c4a2682c71b124a3c92f894d2efe510c9099173171651744928d792ff20e748588fc31ffa348ca1d5031a07a632a825cd79129a45ca858cd991b3642c422c9680a5b34b646c457cb89a226228becd0d21664f4a919c6c12465632ec65827532a5632e69b89893196) (q (ReplayFast.packedGroup 6 0x224cb48829d1b12366c581897d162e67cc8054efb9e0625fc5ce8989017e2634268898323c24c8cd1e971f171653cc143864f0ca61954b7e8c1930f6343447c84cf09963bec1ed98dd12664dcc8d19121298e2fbc7d699912da607e48138f7731ea4fdc3aa8d7911b24e3ca6c8ec7197a3f04a0288a51126238c14e8293256268e4b3d8d891b362c5c6018eb33492671c7df97bb3406532488b83db1d0638f4bad836306c23db42279980a99333dcb4894c916065dc47fc93352f165e1c8548d15312e4c1cb8099d72fad63764c484d11e0625fc4c1987b1df60f6cb8f898d26460a1c8f086552dfa637447c84cb130e0f2cc3088d9222e4cc4a0f8e291c7a00aca6f8e3505f20b74163938b081e51cc824541f9e0625fc4c484d1099623e44c1987b23c21954b8f8efb130e0f6c1e5986111b2133c143941f1d063db40a5987503b607747cf807921114cc61ed83cb30c24cc414380bf2d86485417e82f927ea5bbca1293f31c7a05141cc902f29b261d40ee99c89df7260c4c4898d09a23c0c4bf89851df6468cc7a8fac9df7260c4c484d11e0625fc47c898d130a55e4b8f9323050e478432a98dd099e132c4c38efb0056537c9c5840f2a313bee4c484d1130626149428d791e0625fc4c6987b1a6e34344c390b319f232ec8d88b9d017e47849919a3d1df65bf460c88f907961e3cb8f962f194a401c97c984f27d6637482b8e8f077665f4471938f2af20a1c32986552d3e59349988287341610d4014950131d559366c497012b7e4f4cb0597bb2c9a26143c78f3f2a764efca68564d9f5a593478499e100524db458b9a4929a625f44a68985321645a4b2f597d9312261c82b83bb13061344781897f11f226344c295792e3e4c8c14391e10caa637426784cb32fa44f4d1b802b29be54649c55a379e062e744c4898d09a2260c9918b8b29e65c7c4bf987b130e0f2ca0f98dd20ae0eeccbe913d32d2541cce692d1130a4a146bc8d371a1a42cc67c8cbb236223e49988ca52dfa3064b46894d346e401c97c984f27d63b1c7479579050e47843278655017e5a7cd2c970f2a02052c7368e7500525a249b693f32a7625f458b8f3d24623eb48ad93b6b3c3261c1e5950133c20682d1eda3d2f65546620895192a6565f64c4898d2d1a253476384d1130a58bc3c78f0312fe4784327865330f623e405f81f90d5265f4a84505793120f2c4c1898d09a22614b1788e30f1e4e3c781897f23c2193c32988f9017e415cb6e909b27c225f4a5e97350fb21494c6c964d1f1626144bf897d0a4a4994451909923a23cdc9638f0523f53e2eb4692131f1651e439791a6ae3f26242688f0312fe23e405f898b2e3e4664bfe89872ad258744c258dd93122634781897f11f2133c26584d1173a6374afb8d372d1a64b44a68d0d17de0cfc4c38cf7234640e4b34917f183207e44c1932323c25c7c7d699912da62e2c32a98f527ee1d546bc88d9050e53cca6c8cbd114a224cb48829d1b12366c581897d162e67cc99f900ba5b6402c9088fbf2f765984d01978b21524facb8095bf27a6675ea4c99d7282d63764c4898d1e0625fc47c84cf0996134405f8983264661ecb7e91e10caa194c327828731ba0f6ccb589332e3e468c89094c72f5a5b4c0fc90271eee4fdc3aa911729b23b1c7e09405070e02441158ebb27ea3da401494772a02552cbcf977d219965ae1ed898d09a24c8c14391e10caa23e44c383cb1d0661848cc88d913164404cb5941f20ba38f47b658dd9e0625fc4c4898d09a2260c47c898531ba468cc7a97acb1bb3c0c4bf8989131a13444c18985250a262c47c95792646478432a9985130626242688f0312fe478432a8287130a4a14b1788f92af2261c82e898b0796637282ec98b0296417473d9874aa7726144c68d892a765c045f795bf338e5f6a890c98d09a2468cbd687ff22fd5c7e4c6898b11be626c3b087970f2a468cb8f4e3d80560f2c14380bf222e477c32a8e3d29be38d407a814500de4482bc3cca52cd54a1e88088e529e952f6a5e928712fa46ac1ee9786a603520c98094152dc15c7eb8f8f6aaf8b2c5c4be8bef13025e74be298feb47326044be9a391f9e5224a8255a7ab4e3b74976536da7e64db2ce2c56d25254bb66868cf7130e4f4c97699c52f1d68e64be80b1347225f2ad3ccf71dce509c67b898727a64bb4ad39108ac3f260cc3a961f27755f368789a509e7b53ccce692d121e23cf4bdd96d519f23ad48be95bf21663434be6900729d6613c9f58b0317de3d64a13979d1a2a567ca94915d26765e0499a8e3127b94cee859959f19f24cecb7a8d89268642148e3500b9e7a402cba093ef2869484690893ef2f613cd6b7b959f1e6a5cea87bd5bf201b403487b9896b39709549345211962e3ffc908897ca82b50548858d78a6833e8c77d57cda5a23bea99fd2e525a15ecebc292d0ae675e2ca1390a92f3a3454c4b97d72e65694677b988fb11e6944bd9565192fe23e4b28524ba7a64bb46908d2328363454424977124965e72902c8df240946a65f7898121ae4012c8ed3d332393f3e14e8fce9d6f3adcabf591da7d656fcb80548985ba4fcaabfd57f2a5236248ae90852911550e4c58d772216550ca949488ae775cec68a5733ab3e3e5cabfcecd261e4c4c83f9483260255fcb7051a3a3462632b35cf0f31fd46ce8d9966b2e65) (ReplayFast.packedGroup 6 0x2fcc79941d12fe0a0c7819a011316053c717807330d6410cbde89830eba3deca6b8bb3176207a49f784cf09965cb4a5c83c707aa049cada9259269a00b491055c9930657244c690430ff650744bf940b27de407cd00898b029e3c0c1418a2f34325724821898910a661e4141905f00e6396cad9505fab92410c4c480bf10a22ecc5d8941d12fe1a4c346898d1096417c3fd95672816541c8dc8f7f340e4834491916f11fe43b48ef99c512f96866d0c96c522825dcc9615a19a396081c8a09a18b38b19ac33697a7338957264c690430ff657244c18989228250744bf9a011316053c4c695671e06410c14198f31766432c931941d12fe68044c5898d2086450478d940b27de407c781934722aa4d9c765951ca4c7498c92189fb1d96559447c91e112965e4433588aca197450478d941d12fe502c82193ef203e68044c5898d1e06432c9a3915526ce3b2ca8e50cba83a25fc5d8819b131a410c49489230ff6559c1418bb30d264fbca0590cb0f1e1e5c3ca89851e9250744bf9a01131611c45d8819b131a410c494892322821fec0a78f03050663cc7659a09258a4b0cab2898104924494a7284cf1ed24544a408f8312fa48b4cde4f49a27e23e4b7e91e112963eb483796090cde19ac33696291e923c1c4c0829d23fe3dbc8fe897d10c650fa865d10122853c6e4c690430ff668044c58f032ee6500ad00c9893402410c05f8f1b30f2432cafb8f6307b65e7a865cf1b131a410ca0e897f17662ec434686932b7a260c428884b21313c6eab3941d12fe3c6c4c289012ffa260abcfd41d12fe559c4c289012ffa260a78dd567131a410ca0e897f1e3620043ff8fad13053c6ed009043131a3b2c4968f03283a25fc9f7940b2e8263cc5d98bb125d64d44ade89811d8e260c3ca876111be1e5cb5d990323723c6ca01979f2c1a407c865881eb403559ca0e897f3136260ace2d9c51301559e2688988a0875f2c4c3974131e601e4821898d2ace07e40f78981129a627c817925d0796262274dd6311d365992ab3cf03130e500c4c5904300f20a0cab384d11311559eab38e6b3401410e8218986ac9f0864b2782171d4e0e22893c0791e060a0c4c59127094e5c5cb398f20a0870cfc4c4593bac3a2612d00c987283a25fca6b8bb3176207a4ab3898331361e3cc308989130a0f5cb96556787962622735c987093e083475e925c9d9726340fc81ef229225344c05251835a06c4a6c524b8c96063472958c9b1922622729c2851ca5389e763894d1c4d41f667b898727a641f49255a3f850a02fcd1f92509d7363d4a465a078496681c4c0534d90a64d3273fce7f1d723b2c4cb5287850a4a1acd8d9b11319692e4c090d717de2f64d1a93093466692acd8c94d3361546ea8d80bf1311546ea8d897f02fe39ac60c8f0317b2546c5cf8fa32e82559c4bf9493339a501cbdd99f12bd225341428079340253f4c9d827d05365024b5995dd093e129414a82a52b4a410c4be8fab3332450490686af0d62129c6bb9637131234dc8e68153027e4984108825b1cf2260c65296d32b26236446895db249242ccb0e8315063632f4a1398bb25fe4fac8f9857320d6209c7799820a3e745f4adf97011b12228421991f320cd47364c18e6b18323c0c5ec951b173e3e8cba0956712fe524cce694072f7667c4af4894d050a01e4d0094fd327609f414d94092d665774821897d3332450425396371efa1ac435796d311a226247d5894d241a3c0cb0e8ca527ea47347f7906b104e3bcc77793929fdf42cc35886af2da6234446c8d371f5625349068d0d1fde35dc3ab87ff2d9233e4c9b8ee69fdf41bcb148fef1dde4e4cd2187c51ebe3d4c999886b10de4c849968fdd20aa5ea2ab3cf032a360a1403c894d2ace39cc737827104d65d22ab3c1f932756806a8d8f03050a01e44c5814d094e4cdc7398e6f04d609c4ba4551b93123c0c14280792a360bf417c93f129fa129cd00898aaa37262405f961c9cd7253435697cb1e0601e4142989f04ea53f2737ce6f1cd6081a977cf032f9539ce73992eeb0a7614c198951aa5f7343485992fb3239639ec7098e72acd4c3e75a991cac3b58744c45a4b9ffe692a766cecd261e4c4c980907e9dcf3b9cc8e558b80560734ac551c39e06261c9aa9403058e4fc2a8fcf0303ea547a977ce79040d5c5e0fa9716a00340049e18f0317b1401680292ef23862f649844e1d850a3874cfc806d1f1a43ba7fad70b2e294dceb85980512fd561ebc595871d695c7e8be95a6b23b613cc8e55a7a84e3434ad34f039e0625fc5ce8989017e134426584cf131a23e4b8f898117da470c3509373129a3fd44c3964122e664ec1e5898b1a6e260c991987b2dfa47845c58c190caa0a1ca799969315e541cce692d134625fec1ed995f1ec65b0c46c911705fa0be471e8f6d02964174c3a81db03ba3e7c844838f00de3e3473492dd20e55feebdd8987079662bc4c5996921660a1c6868d7919f22614bfd962f2af2613c9f599851af2262c67c89872e0a3db4a80814b005261d4b0581db03ba45f47cf95bf21125c0403796891b115c7e4c4898d1e0625fc47c84cf0996134405f8b9d13064c8cc3d96fd23c22e2c6868c190caa193c14394f32e3e68f477d95f7067e34dcb46898719ee25348d1912117de3eb4cc896d303f263d49fb87551af22364a6c8cbd114a)))) (q (q (ReplayFast.packedGroup 6 0x4c247d1949317394c9ea0399f1264d520ea41907eb45b2e7c9779a2cb0172e7c9778bd91f453c0e78197caa583263435a92c0aeff5dfc4c64f419e822632bfad7f513196406c80898cb00f25344c65267a4ce2632b03d60713195026a04898cab1356244c65323a6462632b32d665131963bec77898cabeb57d44c658f5b1ea2632baed75d13195c86b90898cac6358c44c654c7a98e26329fed3fd1319419e833898ca0df41bc4c6534190062632717c80113195c8e357898cae2f1ac44c64f638d6a2632c7bca3d131948264c686b5100248227a0d1f513025f2c4a587fb1e8263dcc0d577f93065dfc4c452c5af963c0c4c581f7258944964c582c522494dce3289372b01b0a14be554fda9fa6032c5ac02b316943ee7819a23224541d683a898ca67b4cf487d51cb848e01cc8e555f7af962614bfa8987079602fc03c828525de57dc7b193372e2e07dcc644f639ec65dfc4c14f63af962614bfa898709a20f6c05f95f707963d8c142898b2e46450c5cf88d91c5e4bbcac5900327a234dcb0e8983194a0be49f897292bf24d04137980730164e0c8695341a5de2f647d1940726824bcc6bb898b2f9626144c384d1079632f467c8c1934be5eec4c08bed34065b54a8d93c3240e40bc97d95e7326e66ba717d7cb2fea261c1ed95f707964bbc1428e2f32060e6c83698b124ae26048a0894d242607e4af88e5f099e39449e7838f28a60b7425f90831fb15fd6afb95670ff61ffc4008d0d2f96262469b8f03050a02fc5ec97f5099e132c9538eb9130a32f41ed8983194a3eb49918ecb173e400c5c593411f46501c0bf92f327f24cdc67b9a0f2fce623c0bf97cb050a3c0c13786ad20f24e0c4c0910130ea640c8ce9a572c25623e60c8e5304fa697cbdd8b17052a2fb4a0494eb2daa43c4903931d311e42a4ad395bf1f2e3b44a0d80731cbe08446c492692e653b4665e8989017e26146529427050a05fc765827d052a30644c187971da23c0c99b8cf71a6e62a446888d91dd6576c9dd94172bd244bcb7b846f2cd6556c68a959f1d9a55fc6c48d792566635c20a9485258a6322a0bccbd284e26149e8817f07b60a1478194172832596ca1c973305ae5e74c7092271b12345417c92512566567cbf88f692afe605496257e782fe0f6c26584cf2f960a14bf3914913023b1c7139a5f229a61d483c5a0f93124a9c3fd97cb1d722614bfa95f713064c8c9e8958b07b63c0c51e87ff298e64047ba89812a62640c8869a5f1eda3da49fa9075341e0b54c708e9f07214fe676589890ff6260c9918a3d1002262c9fc960d2a7a1d8446f88b71e4a260c46f876102fe5f2c4c480bf050a3c0c768879720f23f7490291991ca609f43108eeb1de63bbc47a8fab2652635c90d911d10964cca792d4c71e463c94957888b229162a688098a9225e5f8c6bc965b1d6d40065c593c320025fa4801578fa9325e3c3ee961eaad73eac399992a9d733ae495397cb147a3b2ccd8956b02fe394aab5d5671d964a9c3fd97cb131202fc75c8a3d3362524c40097f50ffe64043cd956b173e67344a6921334be50245f68d3723b2426c1ed95671d96524cce697cb1e062f64984940718323eec65d897d0a462c5cbdd879b1da225341428d0d23165a1ca32902b03323bccc548b8b2b16329413e94ff131635e487896d51f563bf499b988f263a4e544c192fd19ee509c8d888e327d63ad4aa7917d2b7e55fa8eccb1712fa559c76592a70ff65f2c4c480bf1d7228f4cd8949310025fd43ff99010f3655ac5cf99cd129a484c7689a5f28122fb460c8f0317b24c24a0397bb33e2132c26782851a6e34348c5968728ca0664775910131522e2cac591d9131635e487881d1039e526499b988f263a260c6528cf72bba46c4ac98eb5309e4f4c9f595bf2afe567c68a979d2cd6509cb7b8cbb2976614cb8e97bf34ae0f1c92c85eb31a13ae695397f5100226044c49a5f13061e3c75c52a793061ffc40097f51f5a25fa72fd7cb00e6084472f8e51254d64064a6906f2425424ecc886af24254b967d18983280e671c9729003212664048b88b02a2fb45f497652fd930626148d88cbb194a3434b6a92fd300242ccc63554f930a32944c187dd0fb6553cbc78f34aacf5f2ca0e897f0506559cd008989130602fc4c5814f131a3c0c82194d717662ec434681e90d263b2cb7e91e10caa194c327866d04fa531c76484cb2eea47ac3c7968731ea238c80490c52f4e3e0c4be9099253a66f28f5d41d12fe47ac5d98bb103d2535c82195673402262cae4986b2a0e26241418983131a478433696391d9602fc4c691e109960a0cb7e865504fa3b24329864f298e053c781928729ea450cb1792f70f2a261480482d707b643141cf832f078e486492c94292c9e60f2b1cd6fd183258e47818bd92682195465290071d9602fc265827d1d92194c32794c70cd6500c67b8d3731e65c14ba0965b029e35e47d1940b27de44243468693130a32f4cc782d707b6445c8f0864f0ca65bf460c8d0d029e0a0c3ca96d320125cf47b990c534660e7cbdd96ef2daa0d3475a9a0b1b12647288bd143222e238c0d0910507b626347c1839f065e0f1c84c925901b6482a882d72d218a0e9424e8981220a2534b2c8e7f25263e341c4520b9e063b2c90691412a39665e76599972419472e8e58207228207e4905586b9312) (ReplayFast.packedGroup 6 0x567c6c48d15288a682cc7493811a1a3f3487999a128793e8e7818bd918322e2ca7993091d962604be58fdf162e3ffccf89a4b2ac25774cfb95932b0e559c4c49a5f173a43c4b768f0f236659ac80693072f024cf4abf8d372bfd3b2e4c199f723ea3c0c5ec8ecb2f96262405f8fa325d20a1460c980711f245248ef97232e2e191c32a865333225b4cbd688d9202e2e2ca6c94c70996133c4c58d791eee532c8808d0d2806053c90595e1197a51ecbf89985293233dcccb94f500da450465280e91d0206d4b828f692586679c8038b03173a086c934998f33e65fbc96d90fd17da5024c27942720fa5e749838d152fae5c046c497ed22593b2e76599f6a24f262426892c504de09d4893898b029e5fd4be5958b25666414893898b029e5fd4a8592c4b20b2604c82914b096a43ec88682db224a262c0a797cb29ea4b34a9351259ed24e0489282c52cfe4504b0c9428a58b5f2c0bf92c512fa394c893898b029e5fd4bb952c593124bbc893898b029e5fd4be5958b02fe4acc4c1828d09a2697c4c09807258a261423e93d129c25dcc9829149241a482cccb96092e2e450403691231f560a54b69820f281a48f49228f6927ea236474391251142508c9ab982b2e1a419c7be961f2e5a15a488f9850a9c3262c0a797f52f964e04036920aa58b697c4c0980713165f2c893814f051a665c4c59a5f1302601c2689127029e5fd4962914124194b16be5898b029e4b14a709381259a53d2a70c983281a58ba893c987224e67daa06d7cb13164404a0698b5224542ce67c898721665382ab0c98117de558270fd7cb2202237c70f59f7af96261c4c199f7005663e4941902f313a4a144c25283a506546cbe58989238602fc4c383cb31f2260c46f970b1e0601e4b18925d2bce4d1c88c921f32764664b8a989b1e461984798862526564cbc32e98fd0e0e222cc4f58fd92fe697cc7e89811d9e3b4cbd495e0b1f35f2c941951b1316470c4c4570baf964a0ca8d970b2a3663e4be5898700f226241e596312282547ca49828d1e0667dc015972129fa4a0cb3293f11d120dec8dd570b9316470c4c458f99312260cc7c90792f96524c0fc970b051a09f49a089832f96524cc7c9079130e697c4bf993b31354d064c095e12e2e5c8c9a08f6b300e424c4c64f6bada63dac4bf97152c523bbc4139842ae17260cb85817f23c225facfbc98333ee5c2c0bf91df11f225facfbd9f713064d544c588df2f96262405f898722225874a8d989b315a0f2cc30909b00f225f4d1f957312fa626c3ca909d332167deb0e97cb131202fc4c3911107964d544c5898311be4a0c14680792a3625fccfb897f2c3a5f2c4c3807913120f2c05f911113064d544c592832a3655acbe5898700f226241e5897f2c3a02fc9aa898b2506546c712986d06f646eaab5d3f12ad663bc7b4837f257967deb1895e731f255ac74481f920f23ddc71291bb33ee426c4be9a3f205155ae9f897cb017e0a34c7c907934be2604cfb98f92e2e5f2c05f897d347e25f4c7c97cb2ad65784a4393412da6456c7b597151dde4eca83cc8df20f21c1c8839074a0535f2c05f828d31f240a4c7c81f912fa15cccd8990104fa163490150299302697c83c9074b0db3ddc05f828d30da0be474489852cca63e481481f92c52697ccfb827d130225f47d59a3f25ad5876be5898713120f2c05f93551316546c4c1993b2c3a388c71298c9250a2612c9dd7cb2ad21e3cc9d561daf96261c4c480bf26aa262c4c1961d2a8e260c9aa898b313625fc94193f12f96261c03c8989079625f4d1f95b5017e4444146951b32563eac14d8981300e6494c03898b2332576c7fa989b12fa5f2c1e588df00f205240a18f69257a3e3490797232dba40bcb89837d1c6e3ea486885a10b3e43748ad520f829225fc90791af1e963e649ad963b205d6496c9292852bee2632c95c98b313625fc8cc95db1fea5c549f897cb00f20f2cada80bf11be64ac26784cb077641e4b9387070e064ae4afc81510292050c7b48f731c3a51a44c2936b2c6157e678197cb051a01e4afc82112c4a263414282752e5266c2b12d58b2c4a396ca988f60ac3b58749428984adbb3d2cb1895e0aa8f5f2c4c3807913120f2cada935513163c0c941828d2a36260cc569547022a5b74b8a989b1fea133c265897f1cd60be494289849cd74fc47b48e6b2496050cbec4f4bac623d2cb5d5355a5065f2ca8d91c313114a0ebe5828d130e01e4a8d898300524a0c4c5814f094e26241e580bd26aa52cc07a82c91cba3ac478192870316081c75e8e8523063db472181ab08de5cb28c1d89d2c5e2612941c9892f96261ca8d8983079602f4941898311be5f2c9e8962f13094a0e4bf989b2ad21e3c94183db1309546e4c4833f130d6276c4e951b13015b66b6c956726395b9e97798b5029e588c67b8ea91ed244dc89793152dce596cbb38d892e0a5e748c19700a907091c1034e1d9c4602dc70e561fac3e5f2accbd7f51e06665ab28ced31d9e5942989d31329056496c92898ca5cb2e7c97253738c964dcaa11c28528455c86b908e9b1319524e05f8988ab6b0a14ada4f4b9e96524a893d1272f95546ebe5951b131953d614294f4aa8f07dcaa352c39e064b0ad11cf0334456276781989caf373c0cbcd5005a00a46a2798d1191e623f72a49d347101e579a7d1cf0317b2)) (q (ReplayFast.packedGroup 6 0x1344cfb98f725d6581c9919126ac0f5834b03897ca4cf36249338ecb28ca5a1c5cf817f1716400ca0e9001300a387c26584cf2806053c90590f1194a4b94cf8978f01ce33dcccb8ed7319265e4b8294eb32395786be584d12c32343495996511302411c60c97172e4607e4cfb8f0317b2583458b9a35261263dc142980725d657846bc91411d9625fc5cf94dd2f0a4ab4cf897bb28ca23dc4c192c5283a6014abc9403029e4b0c6c48ca52bba564c73a8cf7332e5c1469b9766aca35f2cb288ca5130632f495996191a1a26048238c1903f21344cfb8f0317b2583458b9a35261263dc1429567300e2fb497595e11af2132c2679141278659444c192b309a263129e1cd891d964c8c4bf8b9f1716400ca0e94dd2806053c96190f127864ab49939427300a33dcccb99cb1dae3bdcbc597052f3a5b548d98d15260e5c04c7d933caca32604b06897d1eee41bcb288f77130a0be416e83db31c25f2c65e8ca51302411c60c8f0317b2583458b9a3526122fb40fc84cf09962614c2999c72f765b54802900734061344cfb98f7050a4bac6bc906f2e2e5c8c4c196d32c3234344be9567300e48349e6817f22822e2c9629001300a500c0a792c31b125acc67b999733963b2ca13978b2412481cb828b9f260e43c4b80931d2df24452959d7cb13021344cfb98f7300e01b490558c5b18a25fc9599952ac3334dcb0c58c5af962604c7b95e122825c5cb9196d333ee4bac4c58285300e63148a191012ade053ccc2999729ea448cb475619af9613444c099f731ee4bac6bc898b17da583458b9a35200a411c60c8ca5200e5c5cb9189832da607e47818bd9261225f41429567300e3b2cb0c9323202e25fc5cf97c92eea05fc8a08b8b20065074800912729b26014a8e92c3280643c495684cb099e36247d58073339633dc98e8ed72e0a53acac998bb284e3c3c65e96f710c223dc3b9852327fa46fc3ea58bbb3ee62ec7b9979d27d64034adf560daf965834bfa80b131ee4bbcbb9917aac1b5fd4765897eab7f56fcb8057f589a22622c7bc98909a267dcc7b97f502a2260c0a7960ca22b445499e90db19ed46ce8d990b2a40f481c8544ef7adaa2f6477b9a51240e5c7ace5d9cb2cb54036806991b130d50765cf9785171625fc5cf941d2f994bbe4c18ecb12fe4bbc5ec9a2d301667dcbe58fa71db23b4c7bb9a410f2a34348fa977f31ea531c4c08bef3466400cc068985197a57d486b93d1262a4f0c0a79373303207c49bf8d89266e52ac65292f134065b5469b8cf72e0a41e4977981b081248ea83cd7671af241e4c2a5767aece596c98753d1af9626249e8984c9f4f3e9ccfb8ecf2b82262a904cca52e3d5706ae092089d9f67dc76791f513014dce765897f2f964dccc5a88d09ee762ec8d94ecf9d9625fc97790d71f4e26247678f7317b268b4c0599f72f9647d4bbf8e2f24123d8c5f79a3320064d448a09149227e4f0c146814f194a35e489396d11d8e3434c0c92f31b1233dca7594832c424d9cb17897f25de5f2c652828d17b2400c9e18b8b21ae2e7c88098b51c3e5c140748b0325b65b6469b95932b0e6474bb3817f225d58beb178985197a4f44c0f96d525824d3c69b965d1e163e3475a95e3323a3da475491372eca5494a0c5621829e0a34b10951ca90701cca414fa79d9625fc9778bd9345a602c5cf99f72f963e9cbd288d12202237c472898b1af2449c5c590031c3e62d46c4828d029e501c0168029194a4bcc8fa948d119e26045f78985197a435cb1193c319ee6064d0196d5131234dcce896e72f963b2c4bf92ef2bb6261414680b305523ed41ef923702ba055cbe9967d021e406c95a910d27e95b9e58b90f12db2561ca1391b327d644341ed96e733ee47d44c092ef2f9656dc7a0902323965c14b2d90f72e015b9e686971f2dce56fc7129701242e01ccb825217a91a2614cfb91f51302485c88697caa42f4fd47b497cb25de053cb118cf7197a5b54ac38fa7119e34dcaed828d242e46ac7e6983b0b323eca7e6ccbd130a3b2c4bf92ef33ee5c7c7e682dd2b7e5bbcc7097011d3e366c7b696d6b3a35f2c765897f25de0a344be80b305523ed41ef923733a23f1406d967ca1ef5e7487b4f6d911607e48a45217930a3da49fa82dd242d5f4e4c2807300da5f4c7b657a5af4a576cb698f750f1e26144c487972ad23b2c4bf99f72f9647d483a983b1302452488693d11d8e3f341ed8f692bc60b7404596ef2a62639ac5ad7cb22022394c5a5351b3ee41d49a84ecb9d962604b7e81ef2b495bf614297caab4b5694b7e8982ab4b56948f08982ab4b3c0c765898133ee5f2c32386550c9e194ca6395a51e062f6460c8647171653cc9848ecb13025f2c32a8fdf162e3ffccf89a4b2ac25774cfb864f0ca6531cbba897d21ae559c5f788f9221657049a8955329da260c652898933225ff48cc9593017e697c7808cbd1a6e64ec26584cf173a509c67b975d2b125e2c428879d16064da48d9971f19a65f14bc095bf2bfe3e5caa18ff32f364c4c9c392e6ab4b262ca01979b19ee2624a6c84cb099e0a4cad28f0317b230645c594f326123b2c4c097cb1fbe2c5c7ff99f134965584aee99f7194a564cac3956713062624d2f8b9d21e25bb478791b31af259ac80693071316053cd11910d1f4632f465d92cd0f1e6614a7a978f2e0a34dcadf957f2e02) (q (ReplayFast.packedGroup 2 0x67de4c484d1131267dc9779a5eb3ef262426899f71302601c8a4898109a267dcc7b98072f9656f44c557cb93065f2c268898133ee63dc9758d792bc23ddc837834d1c4a5c8cb8b965122524accb0c8d0d208e30640fc80bf1e062f64b068b17346a4c244be82852ace601c5f68d3724ce2604af08f772ca2) (ReplayFast.packedGroup 0 0x67dc4bf8ffb1d95)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400088404000000000000000000000008040000008010000820200000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400088404000000000000000000000008040000008010000820200000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.H1 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400088404000000000000000000000008040000008010000820200000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [45, 53, 59, 76, 87, 114, 123, 218, 226, 231, 235, 250] 0x400088404000000000000000000000008040000008010000820200000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 38 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 57 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 61 ≠ false
    have hv : Q7.OrbitH7.ext p d 61 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 113 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 48) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 48 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
    exact (j8.mp hpred)

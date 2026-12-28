import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xf21dc39837) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1da2c4568ab) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0x2023846e8d9)) (.fork (leaf 0x1b22e44c889) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x1de33c5788f)) (.fork (leaf 0x1f62fc5e8bb) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600a804) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x19a2b44680d) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x2102202402803004)) (.fork (leaf 0x3603c0600b115c2b054030) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1822844f891) (leaf 0x126645274))) (.fork (.fork (leaf 0xe21a433865) (leaf 0xbfd782ee)) (leaf 0x1a631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1c234467891)) (.fork (leaf 0x12622c41803) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x3f43f87e0fb1e43a86d07a)) (.fork (leaf 0x15e2ac4782f) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1de3a4738a7)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x11762726c))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x1ee3cc6b8d3)) (leaf 0x17a2ec5a83d)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1f23646b8d5)) (.fork (leaf 0x13a2644a893) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x7e0dc17827)) (.fork (leaf 0x17e2e45b837) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x2023c4748b1)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0xced96242)) (leaf 0x1a232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 86 [85, 88, 118] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 93 [94, 95, 125] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [12, 14, 2, 26, 42, 74] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 88 [87, 86, 84, 96, 120, 24] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(prev h 4 4 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(low h 125 [126, 127, 121, 117, 109, 61] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 91 [92, 95, 27] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(inc h 8 6 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1be33c4784f)) (.fork (leaf 0x106a0b) (leaf 0x12781e))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1da3a4728a5)) (.fork (leaf 0x17a2744d88d) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1021842e859) (leaf 0x17a2ec568ab)) (.fork (leaf 0x1762ac4d83b) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1ee3646b897)) (.fork (leaf 0x14224446889) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1e62dc59893) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1da3945686d)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x13d84a))) (.fork (.fork (leaf 0xe21b43582d) (leaf 0xc758723e)) (leaf 0x1ca334648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x3a43c86d0d61a834c61052)) (.fork (leaf 0x19623c45883) (leaf 0xeddd43a6))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x2023f460881)) (.fork (leaf 0x1622bc56831) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1de39c53867)) (.fork (leaf 0x1be27c4b81f) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xea19422825) (leaf 0xb6d66234)) (leaf 0x17e2ec5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1c23746689d)) (.fork (leaf 0x1ae27c4c897) (leaf 0x107607262))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x1a233c2884f)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1f63cc59873)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0xd55a3344)) (leaf 0x1da374668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(conC h 2 (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 78 [77, 70, 94] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 93 [85, 77, 29] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(inc h 6 5 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 105 [106, 107, 109, 97, 121, 41] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 17 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 18] (by decide)),(inc h 1 7 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 10 5 (by decide))⟩,(up h 102 [101, 110, 118] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1de37c688cf)) (.fork (leaf 0x1ee1dc39867) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x15a2944682d) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1e6394718a3)) (.fork (leaf 0x1762744d81b) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x17e2ec5583b) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1ee3646b8d3)) (.fork (leaf 0x19e27c4788b) (leaf 0x12e82c))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0x14620c11803)) (.fork (leaf 0x1762d459893) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1f23a4728a9)) (.fork (leaf 0x14e29451883) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xde1ac3184b) (leaf 0xc357f2fc)) (leaf 0x388690ca18c31061842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1a233448851)) (.fork (leaf 0x19224444809) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x2023fc7d8df)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1de39c718a7)) (.fork (leaf 0x14227c4781f) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xca18c22825) (leaf 0xb2d5e2ba)) (leaf 0x17a2d45683d)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1aa2d44c895) (leaf 0x131832))) (.fork (.fork (leaf 0xbe16c2581b) (leaf 0xba15426845)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1722a453889) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xee1d439863) (leaf 0xd259d338)) (leaf 0x1d236464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 93 [95, 85, 29] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 107 [108, 105, 123] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 37] (by decide)),(prev h 5 4 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(prev h 0 6 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 13] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [29, 14, 94] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 57 [58, 59, 49] (by decide)),(prev h 9 6 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1a233c668c9)) (.fork (leaf 0x1021f43685d) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x109147) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1622bc5388f) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x13a2544681d) (leaf 0x114621440))) (.fork (.fork (leaf 0xd619431823) (leaf 0x1da394668c5)) (leaf 0x2f85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1be35c63857)) (.fork (leaf 0x13625449883) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x13a26c0e81b)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1de39c5786f)) (.fork (leaf 0x1ca2d452825) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0xcad8e240)) (leaf 0x1ce33c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1ba35469855)) (.fork (leaf 0x19a2744688b) (leaf 0xf15db256))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x7)) (.fork (leaf 0x1822c4568a9) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0xbbd702de)) (leaf 0x17e2dc4f83f)))) (.fork (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1c237c6789f)) (.fork (leaf 0x1422644b889) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x2023e440879)) (.fork (leaf 0x1822e45a8a9) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x3543a8570ac1562884502a) (leaf 0x13de74282))) (.fork (.fork (leaf 0xea1cc32855) (leaf 0xd8daa248)) (leaf 0x1da374688cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(inc h 7 5 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(prev h 3 3 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [29, 15, 63] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(low h 85 [86, 87, 81, 69, 117, 21] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 58 [57, 50, 42] (by decide)),(inc h 11 5 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xfe1dc39857) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1f23d4728b5)) (.fork (leaf 0x17a2b45582d) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x1ce394718c3)) (.fork (leaf 0x17627c4e89b) (leaf 0x10de14426))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0x17e2dc4f897)) (.fork (leaf 0x17a2ec5583b) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x15e27c4888f) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x16e2d459893) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1d239c54869)) (.fork (leaf 0x1422744c821) (leaf 0x128649276))) (.fork (.fork (leaf 0x1d21e434867) (leaf 0x11e80c)) (leaf 0x1c631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1e2344668c9)) (.fork (leaf 0x18624c41803) (leaf 0x129822))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x2023f47d8ed)) (.fork (leaf 0x17e2bc4782f) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1ee3a473867)) (.fork (leaf 0x14227c4d897) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x2c4388390660c818c21022) (leaf 0xb0d5a2b2)) (leaf 0x1822f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1b235c64859)) (.fork (leaf 0x1aa2744a893) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1ee2e45b837) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1f63d4798d3)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x1de1bc3382f) (leaf 0xd0d9a244)) (leaf 0x1b232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 93 [94, 85, 29] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(low h 49 [50, 51, 57, 33, 17, 113] (by decide)),(prev h 0 2 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 91 [92, 123, 27] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 55 [51, 23, 119] (by decide)),(inc h 9 3 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x104a07) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1ee3cc5b877)) (.fork (leaf 0x1622bc5588f) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1da39452865)) (.fork (leaf 0x17a2844e88d) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xce19431843) (leaf 0x1ea3cc5a8b3)) (leaf 0x3e85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1be35c69857)) (.fork (leaf 0x1a228448889) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x13e25c0f817)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1e23bc678af)) (.fork (leaf 0x16a2b4548a5) (leaf 0x13065927a))) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x120810)) (leaf 0x1ca33462845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1ba3646a8d3)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x12b826))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x2023c470881)) (.fork (leaf 0x1822c457891) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x1398c2))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0xb8d6a236)) (leaf 0x17e2ec4f83f)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1fa3746689d)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xea1cc32863)) (.fork (leaf 0x1822e45b8a9) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1762b4558a3) (leaf 0x13be70280))) (.fork (.fork (leaf 0xf21d439865) (leaf 0x124818)) (leaf 0x1ba344668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 123 [121, 91, 59] (by decide))⟩,⟨(up h 87 [88, 85, 71] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 107 [105, 111, 43] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 106 [105, 108, 110] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(inc h 2 4 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x108a0f) (leaf 0x1de33c6588f)) (.fork (leaf 0xfe1dc33837) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x1f23dc798b7)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1e639c71863)) (.fork (leaf 0x17626c4581b) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1762cc5583b) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1be3646b897)) (.fork (leaf 0x12223c46889) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0x15222414809)) (.fork (leaf 0x1762dc598a3) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1662ac51883) (leaf 0x12c651278))) (.fork (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x11f80e)) (leaf 0x1aa334628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1e6354698c3)) (.fork (leaf 0x11e23445883) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x2023fc7c881)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1ce38c63867)) (.fork (leaf 0x1be2fc4f89b) (leaf 0x138840))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0xb4d62234)) (leaf 0x1822fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1b23544c859)) (.fork (leaf 0x13e2644b893) (leaf 0x105e04406))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xba16c2684b)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x10213d) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1d22a452889) (leaf 0x1408d0))) (.fork (.fork (leaf 0x1e61dc39863) (leaf 0xd45a1246)) (leaf 0x19e3346584b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 3 (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 113 [115, 121, 49] (by decide))⟩,⟨(up h 77 [69, 93, 13] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 93 [89, 85, 29] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(up h 128 [127, 124, 64] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 79 [77, 95, 111] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(inc h 1 3 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 29 0 0 (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 57 [59, 49, 121] (by decide)),(inc h 10 3 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1a233c66851)) (.fork (leaf 0x1021fc3783f) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1de2c45788f) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x115623444))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x1ee39c6b8c7)) (leaf 0x1822f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1ee35c4b857)) (.fork (leaf 0x16626c49883) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x1422741081d)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x2023c4778e9)) (.fork (leaf 0x16e2a4538a3) (leaf 0x133e604be))) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0x121892)) (leaf 0x1ce35c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1ba3646a855)) (.fork (leaf 0x19a2b44888d) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xea1742a845) (leaf 0x5a034)) (.fork (leaf 0x1822c456831) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1d239c728c9)) (.fork (leaf 0x1c22844f89d) (leaf 0x124e42274))) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0xbdd742e6)) (leaf 0x2023045c8b1)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1722644a889) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x10215d) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1722d454839) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1131ab) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0x12589a)) (leaf 0x1ba3346284d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 58] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(prev h 3 7 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(bitC h 45 0 0 (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(bitC h 20 1 3 (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 102 [98, 110, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xf21dc2b837) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1da2b4558a5) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x13e2744d893) (leaf 0x10d613424))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x1ba3544e895)) (.fork (leaf 0x17a2ec5589b) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x15e2444788b) (leaf 0x12d82a))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x2402803004003004)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1822844e899) (leaf 0x13b846))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0xc0d7a2f2)) (leaf 0x19631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1a233c48851)) (.fork (leaf 0x18622c41803) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x110a1f)) (.fork (leaf 0x17e2bc5382f) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x1ea3cc728e3)) (leaf 0x1fa2f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1b235c6a859)) (.fork (leaf 0x1aa2644a893) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x1622b41882d)) (.fork (leaf 0x1ee2e45b897) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1ee3d4798d3)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x13666527e))) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x122814)) (leaf 0x1d232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 93 [94, 85, 77] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(prev h 4 6 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 91 [92, 75, 123] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1d239462865)) (.fork (leaf 0x1ba2844e895) (leaf 0x13583a))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x1f62ec4d83b) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1be35c698c7)) (.fork (leaf 0x1a224446889) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x13a2540e815)) (.fork (leaf 0x1e62ec598a3) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1da3345686d)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0xc7d8830e)) (leaf 0x1ca354668c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1141d3)) (.fork (leaf 0x19626c45883) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x2023e470881)) (.fork (leaf 0x1e22c4578a9) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1ce31c53867)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0xb7d68236)) (leaf 0x17e2ec5789f)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1ba3546689d)) (.fork (leaf 0x16e27c4b893) (leaf 0x132834))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x20238440861)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1e638c59873)) (.fork (leaf 0x1762bc568ab) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xd5da4346)) (leaf 0x1da3346584d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 93 [77, 125, 29] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(prev h 6 6 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(bitC h 40 1 3 (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(inc h 2 2 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 10 6 (by decide))⟩,(up h 102 [101, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x19e32c6388f)) (.fork (leaf 0x1ee1dc39857) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1ea3945a875)) (.fork (leaf 0x17a2b44682d) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1e639c718c3)) (.fork (leaf 0x17627c4d88b) (leaf 0x110619268))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x1da394568a5)) (.fork (leaf 0x1f62fc5d83b) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1b235c69857)) (.fork (leaf 0x19e2bc4f88f) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x12222408809)) (.fork (leaf 0x1e62d4598a3) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1d239454869)) (.fork (leaf 0x1c629451883) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xc4581300)) (leaf 0x1aa324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x19226444809) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1ee39c718c7)) (.fork (leaf 0x13e26c4b88f) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x1ca19431825) (leaf 0x11a804)) (leaf 0x17a2d44e83d)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1f23646a899)) (.fork (leaf 0x16a2744a815) (leaf 0x105603262))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xbe15c27847)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1f63dc79873)) (.fork (leaf 0x1622a452889) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1e61d439833) (leaf 0x123816)) (leaf 0x19e334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 59 [57, 43, 123] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 93 [95, 125, 29] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 107 [108, 105, 43] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(prev h 5 6 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 57 [58, 25, 121] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1e2344678cd)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x128820))) (.fork (.fork (leaf 0xb212422809) (leaf 0x2023e4748b9)) (.fork (leaf 0x1622bc5382f) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0xda0f41680d) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1ba2744a81d) (leaf 0x114e22442))) (.fork (.fork (leaf 0xe619431843) (leaf 0x1be35c678c7)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1be35c4b857)) (.fork (leaf 0x1a625449883) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xbe16c0f81b)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x1de33c5786f)) (.fork (leaf 0x10e1a5) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xe21bc35867) (leaf 0xcbd9031e)) (leaf 0x1ae33c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x15a2744888d) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x5602c)) (.fork (leaf 0x1622b454831) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1e23a4738e5)) (.fork (leaf 0x14227c4e891) (leaf 0x13a844))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0xbcd722e2)) (leaf 0x118a2f)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1be35c6789f)) (.fork (leaf 0x1b22644b889) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x2023fc4087f)) (.fork (leaf 0x1822e45a839) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x10d1ab) (leaf 0x13e675282))) (.fork (.fork (leaf 0xf21d432855) (leaf 0xd9dac248)) (leaf 0x1da3446684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 54] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [31, 25, 13] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(bitC h 17 1 0 (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 51] (by decide)),(prev h 7 7 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(prev h 3 5 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 92 [90, 96, 28] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [27, 23, 63] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(bitC h 20 1 0 (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 58 [60, 50, 42] (by decide)),(inc h 11 7 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1be344678c7)) (.fork (leaf 0xee1cc33857) (leaf 0x12681c))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1622b45282d) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1ce39471863)) (.fork (leaf 0x1762744d893) (leaf 0x10e615428))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1f62f45d83b) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x19e2bc4888f) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0x11620c05803)) (.fork (leaf 0x16e2d459833) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1c22844e891) (leaf 0x12964b276))) (.fork (.fork (leaf 0xde1b43584b) (leaf 0xc2d7e23c)) (leaf 0x1c632c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x1c234466891)) (.fork (leaf 0x13224444809) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x2023f4768dd)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1d239c63867)) (.fork (leaf 0x1be2844f897) (leaf 0x1378be))) (.fork (.fork (leaf 0x1ca1b432863) (leaf 0xb1d5c2b6)) (leaf 0x1822f45689d)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1c23646a8c9)) (.fork (leaf 0x16a2744c895) (leaf 0x103e00260))) (.fork (.fork (leaf 0xbe1742d81b) (leaf 0x1722dc1c837)) (.fork (leaf 0x1ee2fc5b837) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1ea3cc718d3)) (.fork (leaf 0x15229c52889) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x108a0f) (leaf 0xd1d9c244)) (leaf 0x1b234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 93 [94, 125, 29] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 37] (by decide)),(inc h 5 3 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 114] (by decide)),(prev h 0 4 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 13] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 91 [95, 123, 27] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 121 [122, 113, 105] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(conC h 3 (by decide)),(inc h 9 5 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1021f43a85d) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x101147) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1622bc5582f) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x17a2844e81d) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x1f63cc5d8b3)) (leaf 0x3e85f0bc1762c84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1ae34c63857)) (.fork (leaf 0x340580a012223846010) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1de39c678af)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0xc9d8c240)) (leaf 0x1ce324638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1b235469855)) (.fork (leaf 0x19a2444688b) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x5)) (.fork (leaf 0x1622bc48831) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xce18c23827) (leaf 0xb9d6c236)) (leaf 0x1fe2fc5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x16e27c4b817) (leaf 0x10960b414))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xee1cc33863)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1762bc558a3) (leaf 0x141852))) (.fork (.fork (leaf 0xfa1d439865) (leaf 0xd7da8248)) (leaf 0x1a23346288d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 87 [88, 85, 23] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(inc h 7 3 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 106 [105, 108, 42] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 51 [49, 35, 19] (by decide)),(inc h 2 6 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [29, 23, 63] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 58 [57, 62, 50] (by decide)),(inc h 11 3 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1be33c6388f)) (.fork (leaf 0xee19c2b837) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x103145) (leaf 0x1f23dc738b7)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x1da39471865)) (.fork (leaf 0x17a2744d895) (leaf 0x11161b268))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1f62ec5983b) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x16224447889) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x108133) (leaf 0x1da394668ad)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xc658523e)) (leaf 0x1ca354628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x1e635c698c3)) (.fork (leaf 0x15623445883) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x2023fc70881)) (.fork (leaf 0x1622bc56891) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x1be27c4b88f) (leaf 0x11de34270))) (.fork (.fork (leaf 0x1ca1b432845) (leaf 0xb5d64234)) (leaf 0x1822fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1101d9)) (.fork (leaf 0x1ae2644b893) (leaf 0x106e06262))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xbe16c2784b)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1f63cc71873)) (.fork (leaf 0x1d22c454889) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x1e61cc31833) (leaf 0xd4da2342)) (leaf 0x19a32c6288d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 93 [89, 125, 29] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 24 0 3 (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 6 3 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 114] (by decide)),(inc h 1 5 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(bitC h 43 1 1 (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 57 [49, 25, 121] (by decide)),(prev h 10 4 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1e2344678c9)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x15e2ac5382f) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1d239c718c7)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x1368bc))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x1b235c6a8d3)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1a62cc49883) (leaf 0x1308b0))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xda19416825)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x2023c4778b1)) (.fork (leaf 0x16e2bc548a7) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0xcdd94242)) (leaf 0x1ce33c63847))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1ba3544a855)) (.fork (leaf 0x15a2744680d) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x6a054)) (.fork (leaf 0x1622b448831) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1d239c72869)) (.fork (leaf 0x1822844f899) (leaf 0x125643484))) (.fork (.fork (leaf 0x1ce1dc33827) (leaf 0x11d88a)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x2023846f8d9)) (.fork (leaf 0x1722844c889) (leaf 0x10c611266))) (.fork (.fork (leaf 0x10c15d) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1722d44c839) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x27c2f83f04007e0e81b01e) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1622b4558a5) (leaf 0x13f677282))) (.fork (.fork (leaf 0xf21dc39867) (leaf 0xdbdb024a)) (leaf 0x1da3344684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(inc h 8 4 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 51 [59, 19, 115] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(bitC h 45 0 5 (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 31 [32, 29, 27, 15, 63, 95] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 86 [85, 88, 82] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 59 [60, 57, 51] (by decide)),(inc h 12 4 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xf21dc33857) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1622b45582d) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x2023846c8a1)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x10d613266))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x17a2d44e895)) (.fork (leaf 0x17a2ec5983b) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0x10b115) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x13e2444788b) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x610a212422843084)) (.fork (leaf 0x1101b1) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1c22844f891) (leaf 0x126e46274))) (.fork (.fork (leaf 0xf21a433865) (leaf 0xc05792f0)) (leaf 0x1c631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1e234467891)) (.fork (leaf 0x14622c41803) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x10ea1b)) (.fork (leaf 0x1de2bc5582f) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1de3a473867)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x11762744c))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x1d239c728e3)) (leaf 0x17a2ec5689d)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1b235c6a899)) (.fork (leaf 0x16a2644a893) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xde19c17827)) (.fork (leaf 0x1722dc53897) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x16e2bc538a3) (leaf 0x13f84e))) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0xcf597242)) (leaf 0x1b232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 86 [85, 88, 22] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 93 [94, 89, 29] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 5 (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(bitC h 23 1 1 (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(prev h 4 5 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(inc h 8 7 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1de33c4784f)) (.fork (leaf 0x1021e43a859) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1da3a472865)) (.fork (leaf 0x17a2844e895) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x17e2ec578ab)) (.fork (leaf 0x1f62ec5583b) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1b235c4b857)) (.fork (leaf 0x16224446889) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xba1540e815)) (.fork (leaf 0x1e62dc59833) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x16a2b4528a3) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xfa1b435865) (leaf 0xc758730c)) (leaf 0x1ca354648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x10f1d3)) (.fork (leaf 0x15626c45883) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x2023e478881)) (.fork (leaf 0x1822c4578a9) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1ee39c63867)) (.fork (leaf 0x17e27c4781f) (leaf 0x11f637270))) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0x11b806)) (leaf 0x1fe2fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x10760740c))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x1b23542c855)) (.fork (leaf 0x1722dc5a899) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1e638c69873)) (.fork (leaf 0x15e2b4558a3) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xd5da4246)) (leaf 0x1da3346588d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,⟨(up h 93 [85, 125, 29] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 89 [91, 121, 25] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(prev h 6 5 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(bitC h 40 1 1 (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 10 6 (by decide))⟩,(up h 102 [101, 118, 70] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1de3446788f)) (.fork (leaf 0xee1cc2b837) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1da2b45282d) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1e639471863)) (.fork (leaf 0x17627c4d893) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1f62fc5d89b) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1b235c69897)) (.fork (leaf 0x19e2bc4788b) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x18620c21803)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1d239464869)) (.fork (leaf 0x15629451883) (leaf 0x13c848))) (.fork (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xc3d802fe)) (leaf 0x19a324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1ae354698c3)) (.fork (leaf 0x15226444809) (leaf 0xeadce252))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x2023fc7b8df)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1de39c71867)) (.fork (leaf 0x1be2844f81f) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0xb355f2bc)) (leaf 0x1fa2f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1b235464859)) (.fork (leaf 0x1aa2d44e895) (leaf 0x1318b2))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xea1942a845)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0x1f63dc798d3)) (.fork (leaf 0x1d22a453889) (leaf 0x13866927e))) (.fork (.fork (leaf 0x1e61d439863) (leaf 0xd2d9e33a)) (leaf 0x3a06c0d019231862048))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 93 [95, 77, 125] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(prev h 5 5 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(prev h 0 7 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 57 [58, 49, 121] (by decide)),(prev h 9 7 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1c2344678cd)) (.fork (leaf 0x1021f43683d) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xb212423809) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1de2c4578a7) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x17a2744a81d) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x1ea3946a8c5)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1ee37c6b857)) (.fork (leaf 0x16625449883) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1fe3bc678af)) (.fork (leaf 0x3482d0560a814a28842024) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x10216d) (leaf 0xcb58f240)) (leaf 0x1ce35c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1aa34c62895)) (.fork (leaf 0x19a2b44688b) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x87)) (.fork (leaf 0x1e22c4568a9) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x14227c4e899) (leaf 0x12363f272))) (.fork (.fork (leaf 0xee1bc33827) (leaf 0xbc5712e0)) (leaf 0x1fe2fc5789f)))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1722644b889) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x2023f44087d)) (.fork (leaf 0x1822e45a899) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x3543a85d0ae1582ac5102a) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x1ea1d439855) (leaf 0xd95ab248)) (leaf 0x1da3446688d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 62 [64, 54, 30] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 66, 18] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(bitC h 53 0 0 (by decide)),(inc h 7 6 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 19] (by decide)),(prev h 3 4 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(low h 85 [86, 87, 81, 93, 117, 21] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 58 [57, 42, 122] (by decide)),(inc h 11 6 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xfe1dc39837) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1da2b45582d) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1ce394718a3)) (.fork (leaf 0x13e2744d81b) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1be17c2d857) (leaf 0x1be35c4f897)) (.fork (leaf 0x1f62f45d89b) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x19e27c4888f) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1822844e891) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xde1b435863) (leaf 0x11e88c)) (leaf 0x1a632c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302601c02003405004) (leaf 0x1a233464851)) (.fork (leaf 0x18628c41803) (leaf 0x1298a2))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x2023f47d8dd)) (.fork (leaf 0x1de2bc4782f) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1d239c638a7)) (.fork (leaf 0x14227c4b88f) (leaf 0x13783e))) (.fork (.fork (leaf 0x10a163) (leaf 0xb155b2b4)) (leaf 0x1822f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1b235c4c859)) (.fork (leaf 0x1aa2d44a893) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0xee1cc1b833)) (.fork (leaf 0x17e2dc53837) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1f63d479873)) (.fork (leaf 0x1ce2dc53827) (leaf 0x13766727e))) (.fork (.fork (leaf 0xfe1bc2782f) (leaf 0xd159b244)) (leaf 0x1d232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 111] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 93 [94, 77, 125] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 49] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 38, 70] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(bitC h 48 0 4 (by decide)),(prev h 0 3 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 91 [95, 83, 27] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 55 [63, 39, 23] (by decide)),(inc h 9 4 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1021f43a86d) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1de2c4578ab) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1ca31452865)) (.fork (leaf 0x1422744681d) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xce19431823) (leaf 0x1ee3cc5b8b3)) (leaf 0x3e85f0bc1762a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1ae34c63897)) (.fork (leaf 0x1a22c448889) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xee15c1b817)) (.fork (leaf 0x1722d452895) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x120890)) (leaf 0x19e324638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1b235469895)) (.fork (leaf 0x13a2444688b) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x20238460881)) (.fork (leaf 0x1e22c457891) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x12163b272))) (.fork (.fork (leaf 0x1ce1dc33863) (leaf 0xb956b236)) (leaf 0x17e2dc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x10960b264))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xde1ac33863)) (.fork (leaf 0x1822e45b899) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1762b45588b) (leaf 0x13be704de))) (.fork (.fork (leaf 0xf21d439855) (leaf 0x124898)) (leaf 0x1da344668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 87 [88, 85, 119] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 51 [49, 59, 115] (by decide)),(inc h 2 5 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [29, 23, 15] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x19e32c4784f)) (.fork (leaf 0xfe1dc2b837) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x1f23dc738d7)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1da394718a5)) (.fork (leaf 0x1422744d895) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x10aa13) (leaf 0x1de39c578a7)) (.fork (leaf 0x1f62ec5989b) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1be3646b857)) (.fork (leaf 0x14224447889) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xee17c2b817) (leaf 0x19222424809)) (.fork (leaf 0x1762dc59893) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x2642c81d0360680cc11012) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1c62ac51883) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x11f88e)) (leaf 0x1ca334628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x1e635469893)) (.fork (leaf 0x13623445883) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x2023fc78881)) (.fork (leaf 0x1622bc568a9) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1ce38c53867)) (.fork (leaf 0x1be27c4d81f) (leaf 0x1388c0))) (.fork (.fork (leaf 0xda19422825) (leaf 0xb5563234)) (leaf 0x1822fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x3b03e0700d91ac3504c058)) (.fork (leaf 0x16e2644b893) (leaf 0x106605262))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xda1ac2684b)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1f63cc718d3)) (.fork (leaf 0x1722c454889) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x1e61dc39833) (leaf 0xd4da2246)) (leaf 0x1ba334658c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 114 [113, 118, 82] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 93 [89, 77, 125] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 11] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 25 [26, 27, 29, 17, 9, 89] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 18] (by decide)),(inc h 1 4 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(low h 108 [107, 106, 112, 124, 76, 44] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 121 [125, 113, 105] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 57 [59, 25, 121] (by decide)),(inc h 10 4 (by decide))⟩,(up h 102 [101, 98, 110] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1c2344678c9)) (.fork (leaf 0x1021fc2f83f) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1de2c45782f) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1de3a4738e3)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x13683c))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x1a233c668cb)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1a626c49883) (leaf 0x130830))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x14227c1081f)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x2023c4778d1)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x13466127c))) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0xcd593242)) (leaf 0x1ce35c678c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1b235462895)) (.fork (leaf 0x19a2b44e88d) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x5d03a)) (.fork (leaf 0x1e22c456891) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1d239c728a9)) (.fork (leaf 0x14227c4e821) (leaf 0x125643274))) (.fork (.fork (leaf 0x1ce1bc33827) (leaf 0x11d80a)) (leaf 0x2023045c8a1)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1b22644a889) (leaf 0x133836))) (.fork (.fork (leaf 0x10615d) (leaf 0x1da3345688d)) (.fork (leaf 0x1f22e45a899) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1171ab) (leaf 0x13ee764ea))) (.fork (.fork (leaf 0x105175) (leaf 0xdb5af24a)) (leaf 0x1da3746684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(inc h 8 3 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 51 [55, 19, 115] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(bitC h 45 0 2 (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(bitC h 20 1 5 (by decide)),(prev h 40 6 (by decide))⟩⟩,⟨⟨(bitC h 57 0 2 (by decide)),(inc h 12 3 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xfe1dc39867) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x1f23d4728d5)) (.fork (leaf 0x15a2ac5282d) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0x1e639c728e3)) (.fork (leaf 0x13e2744d88b) (leaf 0x10de14266))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0x1ea3545a895)) (.fork (leaf 0x1f62f45d8ab) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x19e2444788b) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x640a813024043084)) (.fork (leaf 0x16e2d4598a3) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1d239c64869)) (.fork (leaf 0x1c22844e899) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x1d21c434867) (leaf 0xc157b2f4)) (leaf 0x1a631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1c2344668c9)) (.fork (leaf 0x14624c41803) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1141fb)) (.fork (leaf 0x15e29c4782f) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1c61cc35863) (leaf 0x1ee3cc738e3)) (leaf 0x1fa2f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1f23646b8c9)) (.fork (leaf 0x16a2744a893) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x1622bc1882f)) (.fork (leaf 0x1722dc4b837) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1ee3d479873)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x1de1bc3582f) (leaf 0x122894)) (leaf 0x1a232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 93 [94, 85, 125] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(prev h 4 7 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(bitC h 60 1 3 (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 113] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 91 [92, 75, 27] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 55 [53, 23, 119] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x102a03) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1622bc558a7) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1d239452865)) (.fork (leaf 0x1422744a81d) (leaf 0x1358ba))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x3e85f0bb1642a84d03a) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1be35c69897)) (.fork (leaf 0x16228448889) (leaf 0x12f82e))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xbe15c0f817)) (.fork (leaf 0x1e62ec59893) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0xc8589310)) (leaf 0x1aa33462845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1181d3)) (.fork (leaf 0x1962ac45883) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x2023e460881)) (.fork (leaf 0x1622bc54831) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x139842))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0xb8569236)) (leaf 0x1fe2fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1ba3546685d)) (.fork (leaf 0x1ae27c4b893) (leaf 0x1328b4))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xda1ac32863)) (.fork (leaf 0x1722dc5a839) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1e634c59873)) (.fork (leaf 0x15e2b45588b) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0xd65a5348)) (leaf 0x19a32c4684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(low h 93 [95, 89, 85, 77, 125, 29] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(prev h 6 7 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(bitC h 40 1 5 (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(inc h 2 3 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 10 7 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1be33c6584f)) (.fork (leaf 0xfe1dc33857) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1da2f45682d) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1e639c718a3)) (.fork (leaf 0x17627c4d81b) (leaf 0x110619430))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1f62ec598ab) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x19e27c4780f) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xee17c2b847) (leaf 0x1322240c809)) (.fork (leaf 0x1e62d459893) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1e23b4728cd)) (.fork (leaf 0x15629c51883) (leaf 0x12be50278))) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xc4d82302)) (leaf 0x1ca324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1ae35469893)) (.fork (leaf 0x1922a444809) (leaf 0x12a824))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x2023fc7e881)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1ee39c71867)) (.fork (leaf 0x1be27c4d897) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xea1b432825) (leaf 0xb4561234)) (leaf 0x17a2b44e83d)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1f23646a859)) (.fork (leaf 0x1aa2d44a815) (leaf 0x105e04262))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xee19c2b847)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x2782f03e04007a0d01601c) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1722a452889) (leaf 0x140850))) (.fork (.fork (leaf 0xee1cc31833) (leaf 0x123896)) (leaf 0x19e3346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 93 [89, 85, 125] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 59] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(prev h 5 7 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 18] (by decide)),(inc h 1 2 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 30 [32, 26, 22, 14, 62, 94] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 57 [59, 49, 25] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1a233c66891)) (.fork (leaf 0x1021fc3785f) (leaf 0x1288a0))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x2023e46c8b9)) (.fork (leaf 0x1de2fc588af) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x17a2744681d) (leaf 0x11562326a))) (.fork (.fork (leaf 0xe619431823) (leaf 0x1de39c678c7)) (leaf 0x1822f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1ae31c4b857)) (.fork (leaf 0x1a625c49883) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x13e26c0f81b)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x114a27)) (.fork (leaf 0x15e2a4538a3) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x121812)) (leaf 0x1ce33c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1ba3646a895)) (.fork (leaf 0x19a2744888d) (leaf 0x12c828))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x5702e)) (.fork (leaf 0x1822c456891) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1822844f89d) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xde19c23827) (leaf 0xbd5732e4)) (leaf 0x2023045e8b1)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1422644a889) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x2b83703e0600ba1502601c) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x17e0fc1b82f) (leaf 0x1f23d4798e5)) (.fork (leaf 0x10f1ab) (leaf 0x13e6754e8))) (.fork (.fork (leaf 0xfa1d432855) (leaf 0x12581a)) (leaf 0x1a23344684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [31, 25, 93] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 19] (by decide)),(prev h 3 6 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(low h 46 [48, 42, 38, 62, 14, 110] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [27, 23, 95] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(bitC h 20 1 1 (by decide)),(prev h 40 5 (by decide))⟩⟩,⟨⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1a233c6388f)) (.fork (leaf 0xee1cc33837) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x17a2b45282d) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1e6394718c3)) (.fork (leaf 0x1762744d88b) (leaf 0x134838))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x14227c4e89b)) (.fork (leaf 0x1f62fc5d8ab) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1be3646b8d3)) (.fork (leaf 0x15e27c4788b) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x12620c09803)) (.fork (leaf 0x1762d4598a3) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1f23a4728c9)) (.fork (leaf 0x14227448821) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xda1ac3184b) (leaf 0xc357f23c)) (leaf 0x1c634c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1e234466891)) (.fork (leaf 0x15224444809) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1d239c53867)) (.fork (leaf 0x14227c4b81f) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1ca1d432863) (leaf 0xb255d2b8)) (leaf 0x17a2d45689d)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x1c23646a859)) (.fork (leaf 0x1aa2744c895) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xba16c2581b) (leaf 0x20230440841)) (.fork (leaf 0x16e29c4b837) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1622a453889) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x1021c436831) (leaf 0xd1d9c336)) (leaf 0x1d234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 86 [82, 94, 22] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 93 [95, 85, 125] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 37] (by decide)),(inc h 5 4 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 114] (by decide)),(prev h 0 5 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 13] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 56 [54, 64, 24] (by decide)),(prev h 9 5 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1021f43a83d) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x104147) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x17e2c4578a7) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1ba2844e81d) (leaf 0x11462126a))) (.fork (.fork (leaf 0xd619431843) (leaf 0x1ba354668c5)) (leaf 0x3e85f0bc1762c85503a)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1ae34c4b857)) (.fork (leaf 0x12e25449883) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xba16c0e81b)) (.fork (leaf 0x1ea2d452895) (leaf 0x14d8ea)))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1de39c6786f)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x13e84c))) (.fork (.fork (leaf 0xda1942682d) (leaf 0xca58d240)) (leaf 0x1ae33c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1ba35469895)) (.fork (leaf 0x15a2744688b) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x85)) (.fork (leaf 0x1e22c457831) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x12263d272))) (.fork (.fork (leaf 0x1ce19c31847) (leaf 0xba56d236)) (leaf 0x1fe2fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1c237c6b89f)) (.fork (leaf 0x13225c4a889) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x2023c440871)) (.fork (leaf 0x1f22e45b899) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x17e0fc1d82f) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1762bc5588b) (leaf 0x13d673282))) (.fork (.fork (leaf 0xfa1d439855) (leaf 0xd85a9248)) (leaf 0x1a23346284d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 90 [82, 74, 122] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(inc h 7 4 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 106 [105, 110, 74] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 51 [49, 35, 115] (by decide)),(inc h 2 7 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [29, 23, 95] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 58 [57, 62, 42] (by decide)),(inc h 11 4 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1de33c6388f)) (.fork (leaf 0x1ee1dc33857) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x109145) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1ca38c52865)) (.fork (leaf 0x1ba2744d895) (leaf 0x11161b434))) (.fork (.fork (leaf 0x1021842f859) (leaf 0x1622bc568ab)) (.fork (leaf 0x1f62ec5589b) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1b235c63857)) (.fork (leaf 0x1a224447889) (leaf 0xfc5f125c))) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0x13a2340e80d)) (.fork (leaf 0x1e62dc598a3) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1da3946686d)) (.fork (leaf 0x15a2a4528a3) (leaf 0x12de54278))) (.fork (.fork (leaf 0xe21b435865) (leaf 0xc6d8623e)) (leaf 0x1aa334648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10410f) (leaf 0x1e635c69893)) (.fork (leaf 0x15623c45883) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x2023fc60881)) (.fork (leaf 0x1e22c4578ad) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1ee3bc73867)) (.fork (leaf 0x13e25c4781f) (leaf 0x11e635270))) (.fork (.fork (leaf 0x1ca1b432825) (leaf 0xb6565234)) (leaf 0x17e2ec5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1c23746a8cd)) (.fork (leaf 0x16e27c4c897) (leaf 0x106e0640a))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xde1ac2784b)) (.fork (leaf 0x1822e45b8b5) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1f63cc69873)) (.fork (leaf 0x1d22e454889) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0xd55a3246)) (leaf 0x19a32c6284d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 93 [85, 77, 125] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 21 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(inc h 6 4 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 1 (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 50 [54, 18, 114] (by decide)),(inc h 1 6 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 24 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 10 5 (by decide))⟩,(up h 102 [101, 98, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340680b) (leaf 0x1a233c64851)) (.fork (leaf 0x2022043c841) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x3f43f87e0fb1d43685d07a)) (.fork (leaf 0x17e2bc5582f) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x1ea3cc6a8d3)) (leaf 0x1fa2f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x15a29416825)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x2023c4768b1)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0xce595242)) (leaf 0x19231c62889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1aa3144a855)) (.fork (leaf 0x19a2744680d) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x79072)) (.fork (leaf 0x1e22c456831) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1c22844f899) (leaf 0x125e44274))) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0xbf57723a)) (leaf 0x18e31461883)))) (.fork (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x2023846f8a1)) (.fork (leaf 0x1b22844c889) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1f22e45a839) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x10413f) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1622b45588d) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xf21dc39857) (leaf 0xdbdb035e)) (leaf 0x3b06e0d019a3104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 38, 70] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(low h 125 [126, 127, 117, 109, 93, 61] (by decide))⟩,⟨(up h 87 [85, 95, 23] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(inc h 8 5 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(inc h 4 3 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 92 [90, 124, 28] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 30 0 1 (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 59 [60, 57, 43] (by decide)),(prev h 12 4 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xa1636d8b2b0da509fe3a78a7884f7031c077817884f3193458f864e84e720cc41a8a8a84e328944d686d10d421a7c12681750f6e259a137c53d161e14ea136ca750c362c7c30c40df81be05d2135c13302f109a64138b3b1049099e3d289ff125d09960e08a7a847b08f453e41bd837a29ea131c69d144a1b42130c19b0849096e0bc824b0f5e20b203fc07f09ae29f212cc5c50c99095e15b82b302ed0956378824a84a720a459b882c849b245448b8174849720dc4188178848f11e441b8804848b0c9c1f342438672090620783de847722fc11d423d8252221c11dc8c302f108de1968347142608da11cc41307bd08de3d18979126108d6429885702e904a653e88830252221a119c3f30d6508c678b8f2683b307646b9422f83b235c2115c1d91add08a60ec8d6c83430684641422583423202111c1a118fd08860d08c7c843f068463d41a5834a31d210ec1a518e5086e0d28c70843306946374217834a31b20d4c1a918a9084e0d48c52842306a4628420f8352313a106c1a91899082e0058c44841306e45f9420783722fc2102c1b917dd080e0dc8bec83ff019c5e641b183622ef20fec1b1177506d60da8bae83a706d45d641a7973e074c0d38b9083f7074c5c641f794e208aa082ca6d020907d651187bb12cd07ce32b8b010ca907c62df865483df16042c18a8a83c71e844bc87d283c336143de8d8683b3359c0008d68836f1b7c37086e30dca05e4426884f151506be5e28bc7035b135453c41a99892060462541a598d2172c63541a398ae2afc62c41a198ee061c63c40d9986e30d455c8c0c80d30364610400b801630c4610819f001606ac0dc8c3100d22f8c5f98c05001606e40338c3100d230cc60c8c1b181a30045f881d917bd067e5fb8ab717f101a66108bd515522f5a005c1e100d206e45fa81ab17ce06dc5e981b11786068c0d081a5035206b40cf800b1e4a3c8c5a9400b80162d820cfc19f16dd06b60d68b78835306a45c341a5834a2e5a0d0c1a1174d068e0d78bb480d306e40d58067036206d46048c0b17f22fcc5f18be517ae2f3c5de8baf03c6069c0d18b8f17222e2c5bf806916f9078e5cf8555173507860dc81ab00ce307460f8c0d03ae30145f98be503b32f345e28aa5178d075e6068bf715622fe20e9c1d316f605ec5be41d383462dfa0dccbe903062faa0d5c067036e2f42033c1b903a606ac0d381a317422e8c5cd8b8f17222e2c5bf806716f9074e0da8bb0837306c45df41b7836e06d40d78bb2836f06c45e041b59752000c5d541b1976e05fc5dc41af834206ac5d241a1834a06845ca41a5835206945c241a9835a06a45bb41ad835a06bc7918f2116a106be0058b5e835b067c5b641ab8342069c5c941a1834a06845c141a5835206945ba41a9835206ac7908f1f169d06ae0058b5c8353067c5b541a78342068c5c041a1834a06845b941a5834a069c78f8f1d1699069e0058b5a834b067c5b441a383422dc40d181a51e363c645a441a580162d5a0d1c19f16c906860d081a31e3a3c6c5a541a380162d620d0cb67033f29c45b1400b94da2d52004c00915ea002a0cec00915e6002a0cdc00915e2002a0ccc00915de002a0c7c00915ca002a003c009159e002a002c0051536001a0c3c0051532001a0c1c005152e001a001c005152a001a000c0011526000a0c0c0011522000a0bfc001151e000a0bdc001151a000a0bcca7314de2a1a0bbca7114da2a120baca6f14e62a0a0b9ca6d14e22a020b8c00b14ce00220b2c00b14ca00220b1c00b14c600220b0c00b14c200220afc00b14be00220aeca530015056e528800a82b3292c00541559492002a0a9ca370015053651a800a829728cc00541499382002a0a1c9bd001504de481800a826b23fc00541338fa2001a097c7cf000d04b63e6800682571f2c00341298f92001a093c7c7000d04963e2800682471f0c00341218f82001a08fc7bf000d04763c7800282371e2c00141138f0e000a088c781000504363bd800a82171de400541098bbe001a07ac5dd000d03ce2ed800681e3176400340ef8bae001a076c5d5000d03ae2e9800681d3174400340e78b9e001a072c5cd000d03862cc800281bf165400140dd8b22000a069c501000d034627f8006818f13f400340bf89f6001a05cc4f9000d02d627b8006815f13d400340a389e6001a050c4f1000d027e2778006813b12f4001409b8972000a04cc4b70005025e25a8002811f12ac003408d894e001a045c4a5000d0216251800680f312840034073893e001a038c49d000d01be24d800680db118c001406b88ba000a034c45b0005019e22c800280cb001c22b800480c7001c22a800480c3001c229800480bf001c228800480bb001c227800480b7001c226800480b3000c225800080af000c224800080ab000c223800080a7000c222800080a3000c2218000809f000c2208000809b10e4004404b885e0022021c42d001100fe1908008807b0c74004403b8466001201bc20d000100d6103800880670494002403182460012017c121000900b607a8000805703bc000402981da0002013c09f0009009604e80048047026c002402180e2000200fc06d000100760358000803701a4000401980ca001200bc02d0001005600080170005004e00080150005004600080130005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x26cc47c8a54852f0a5c53d43df87be29fa1f2c3e514fd12e635b8a78896f1ad453c44b58d7629e2003c0070ef90a0e1418a7c800300043c844b3833628e221ac0050fa506760ce843489631cb453d44af8e5229ea256c88914f912ae4428a7c8953221c53e44a7800612b2191c18101ed0a2e1458a7c831f063c1914289851229f2252c1870bc1128e0bf80748283050453a413b827629d209ec13d14e904fe09f8a74894306042ce449f8c4229d224ec61b14e9126e0ce8a4e893327b453f449793e229fa240c72f14f511f63598a7888eb27bc53f445f93d629fa1f0c3e114fd070e0e18a7a887b05fc25f42858e6229ea108c72714f50816004843c836b1b84142419f933a0e5c4974047808e120453a40a9842202a461f8c350af630da054c45f040a30840cf82051842117c05481b518262fec101842d035e07f40e9844703f62e2454f8b8a833f3034608819f036902a65fb80a917f111be0f381c488d329ec3948b230e5904e609c8a74817729fc512869d076102de05d80b702e5119e39e84d30a81119665d86611979118e198817283e3196c0f84447888e2e72102c205185110e621c8eea88c310e4774445f840a30aa0d7c1af179110b62168bd888bb29f43d288e71105116e53c84d108b329e437186b688af343c3738d1088ab29e454582410dca1ada229ce2b118a38b2228c47f100d113e336818502f200140bb444d9a9a1dc46a5444b9a3a343c5668d108893375c41c8dd8884b13b404986d0856b092c2128178848327f44fc8a8a84170b5c56c4207848229fa0ffca7b039606fa0ebc197032a05ca0dcc5c90c9906ae0bd8468835329e435d8b170d6d069653c8a010347169c35941a1805a00dc0b940698b821b8436a4067856a0ac4544400b834611240d081a50362319c0d4820703fe002c03381ab0372311461a8c4717ee075c0348bf9186e146c5e34069979a2f940348bf9186e15245eb406997e62f7c5f88c07183201a461641ff83fe300410580d91829081e10580d9040e3064617800b188d11266428c8e8347329465184491922068c64944498362318c10e82250427321464641b1842611241028c2f0362081c60d4449988608146148c21188230dc55d8c34840b06c460b8c1503ae06d60d38bfc8363069c0ff8c02834f0814224844b036206d422381a6889706bc5e54449885a2f6a223cb99092e2e6a222cd59000e356a221cd93000a3652220c7d91b4510fe72d88fb1cb910ee75e899f1d7510e677383971dc910de783819d1e11082678780091e21081e0ff8c07041210b40d58be283ff081c21b81af03fd10de2168bde886729e450084318b5e1aca217c5c90ebe1b62216cbd509da2f5a215cdd11bca379c6eb8dd91b962b846e142638b921d7c131442994fe280434589f0884b1e7c404442391c6237c5454421872e271c1f2441f8dc61b84125441b90862a2a20bc825105e122c1fd8179107a2a2a20ac12f02f110464178829024a102e245817887f720ec1fd440794f216bc53c8a010ea21ae2202c4cd0d79100635c8a7887f721040bc43f9872a0fde282850702e90fce267817f10b6136416a43d794f2280c35a43879d3e0e1c75043d594f203a407286b4811f29e4047817901da03cc35a43d38ca20f1c047817887a329f41e58b3f11110f3e4998b3312690f361e086f304e50f2e4408a7c87931ac453c43c78c9a039c32843c18dee1bec12543b78ed6170c32643b39c5638b418688d714f90ec653f89e9167e27c21d2c3e314fd0e76151803b05510e6e07280ed0c9d0e5e50a8a78872b15a41be83938aea05e21c5c345068605ca1c2c3a107522a221bfc84b10a205e21bec569014215921bdc88314f90dc61f8832d07cd0db62c5858d15150da64bd897712ea25e40bc85850b0e2a2a1b3ce9f12fa3a821b2c8d311b205e21b1c39915bd070653d81eb03810d86264853c86bf19ec33b8a8a86b700c40bb435394f61d0c1a94357849605e43c9880686ab29ec3b0869d0e590d4e53d85e50a121d9414b43518496200a1a7ccc119ad0d362a685570a850d2e26f86d68693171c194434795fe15ba19fca7b0bca1cc219bc88b14f90c9e3dd89ad04d10ba619382e8866b044408d880086671dac27286a105310a4650c8290837f06fc53d4329944a0934190c96b166e25ba18fc3b915110c762f4831b8b4a167218cc51f0a4a15a218bc09f016a15aa0cccecf03323b4218acac9037d09ae057826a862329ec0f2828e861f0cb41f2430d9c560ae4716430b82f21e7c44542718b9209c2180cdfd1c250bee733818f1cd10bc677882f085e70ce41ef42d3865a0f82150c2d3054225b215dc2bb1df50bc615d8ef8850f0a1c53e42ef92ee25d454542eb943e285c54542e987e20f9206fc11d01bd0b9e37086da85c728f450f876714a90b8616c8967130a287c54542db94ea1874076861a85a70b4c53a42d992d22d1c4b642a1854229d216ac505097d0b4e07a80f10c310b36347859c850f0a1c5698288859305e412587d50f262012163c82f160220b2160c80116761ffa15dcef503363bda157c5c912cd0a963b5829885430394073861885371a9c3528174853328942e486d0851b217c14642978e562cb43984295906a266440142938aca2c3c2b3414b850a1b440a5829194422a2a147ca7b031a06f2146c85d02e9) (ReplayFast.packedGroup 6 0x113410982f1044907060e08a7a87030e0454441c183960702330c6e302f1197e16b8adc8bcf29ec0ff8a7508f226742d7826d03a206fa2f1c5e30bce05d2325ccef1a0519264018b2f1009191e265843c8c8b16bc4964327892a0c9a31cc6e30dad18c62d4847c8c531b8c27186d68c4f23d427584950ac9188e263843c8c4302cc17282d68c3f11b40d5461d8b7a186e37086d881d7042407586d8861715bc5858568811720040458808847b29f411e823b09a20c2a30cc4770aea150a30bc23b02f21e7c2564363874e0d8a30aca7d0f4a284c1bd461388f62674400460b91ca11ec305460f8aea09ea305c4d30e9e14f20cfc7a50b5e067a304c5c909d628bc368458b8e86162a303c47d01721002301c573099a1502300c58f0b69175e2eb82a28bff29f4509845c8bfb1fc43f48936816302b405881728bf7064c0c885628bf328942cb841f049617de2e086d88beb06342c945f389da02442b245f18e76162e2f2873285670fc42c5421594fa0854159828a8bc326bc1de88248bbf284c53c45dd935a06e22edc471035517662f785ed02e9175e27680950ac90f4e3cb87ab00010486412882902420f4a2eac5eb0bd205d22e9c4730355174605180c70ad5173e50987a512610c6e2f4831a8b9b133c2b9854085cf170417345b982f2092c3d8882e8b6b24dc49a87a10b6716b40bc412b926a04ac49745b1883e092c2cfc5ad096d1676484890b02e9166e3cd80008b3329f426884b901a612a22cbc4df0dc6165636d8b1d0dad164e05985808b23062407b458f92f225ec0bc458b872e117a231c32f08c50ba61748a7e805300ac01483de8b1329fc20983df0b0f064c0c8817282d7059c0b58256822b0454191458582ce05ac0bb458387e20f9a2c0c1e5039607122bfc51308790bd617a88e714f9158e127825102e5157e487891102e915763458a788ab7243c3da80008ab3047408989668aab38dc71c830d1c3e380470545519d023a52111ce771ca6088a2a7ce2f1c81152e7038e208a93381c70d44f39bba37c2227cdb31b8d08666d98dcc83fb07f410c44459a2a34aa221cd151a6111066758cfe887733ac682421f843e335a055c0ab196510e664b8cb2886f02ac656442d992e32b2213c427088a3402213c427088633b2213c21f0882336210fc20d0876330a106c0ab043e32ba055c217041a326203ac17f015601ec0c580748693199c0be844e859b17b448581810b8a169c16642d590be131c0bf869709ce0b5218ec05500a20d22100c18112221a9418e40838402020a17cc42705f1041e2138106834f069c27941d3834e30940e984371879085e0d38217085a309a0ccc199087113be0cc84ee888f111c27745399d3a3ab229bce9b1d5914d674e8eaa8a673a6c75545319cfa3a32297ce7d1d1514b6725822a8a4738a471e451f9c4e38f228ece291c75146e7138e3a8a3337f470a45119ba637a2282cdd51bd1140e6ea8dea8a0307846df41d99a6e076227fcd3903b113f66868d2089f7342c69044f99a1a348a27bcce119ed002e0058cce89eb002c66644f3984a085a0d3c4f3034e2ffa279cbfb1825082677f8208844b3bf4104421d9dfe3c0a109cefd1e0502a60548cb683f702a465a400b8152002c65c41b183f6326a054c4f30426089410e80a903623192279c1fb194113c60fd8c9c84133c0410442bb9de60aea21ccee3087113be770843888c33b7c230444d9dba11820ccceb90331111e75b819888373ad420d443f9d66106a117ceb1045d08ae72c822a8453395c11442fb9caa0bec21f8e6085f70bec73641e19b060782110cd810441086e6bf821a843335ec10c41d99a920762107cd47041d080e6a2820283fb35040fe444599d2110e66a8441997e10ee655821f841a325210bcc3b03a5083621b843b043e085c62d8c39041910ee6428c86886f308c216cbfb181d06be5c581ae84632e240d742098462082421b8f0c8413082478a4231846210b421b8f0a885b0824789419983323b3421d8ec28333066476b441b88363b2c21d8ec08837066476a422f845e3b2421d8ebe845f0664769422b845610fc732422b85f639c2114c229087e398a114c2fb1cdd088e111843f1cbd088e17d8e6a83c3088c11481e11b2108a62218d9e844711046d642218442088c0f08d8e8447110c6ce4221888236aa10dc21b044207846c642218886366a10dc4411b51086610c821b03c2362a10dc4431b3108662208da683b3076410c844d1aad08662228d64841f08bc107844d1aa9083e2228d62840708ac101844d1aa5080e2228d6083fb08a40fe844d1aa107f62228d5e83f707ec11180a918be086a0fdcc851915074e0e982210432083c62e41d3990a32220d7c203085a06bc0fe81d303f6111a20bc5b114f1105676289af1d8d104648885a70d2a12821fdc6df0dc61b9437084170f6205e4245882907f6106a08fc24b02f2201c08f882a80e724ec49e8411104a01cc20a40f78302045407b44dd91f60b5a195c181065603f407b430f94fe0fc4187431b83020c6a1b6c17f012601d21b4c97512ee0db41b444d782fe01ec03a41178302045c07b43618a1a0d82171c17f05a9002600482e289ab08e453f41e3800a078a121c24314fd131661b857b186913061548ad7055512fe1568aa7054d12f653c86bb160e1ae225dc7730012))) (q (ReplayFast.packedGroup 6 0x5cc11382a2803304e400c813e8f1f29f40ba87850f320dea024ca75075e04e4022804904dd1bf66728cee8913017c24483948df31bf437c81788ab317244d685588f1b29e4342878b8dc606a23c4c1790b1e1ec44b6478794ea072c09c44ab8f6e1bb2254c4ab165e12a23c2c85910b605d23c1ca250e6f27fc39b428794fa095c1434781892a26b4412477f85ca0b5a3beca250b921b623bdca7d05ca0a1a3bccc370af630d23bbcbf70a162fe2387ca7d1c060c3438747278b1e241c190435594f61a7453d83550ec22c843934775920e163c49a477394f607940e1476f86ce3a9a3b6c74f09391da60d78231041a0d3c23247518576113417887508da71b4c59286d0834f1d8434d81a68e931f543eb81748d1b1a3453c4143828605244b744f58e7629e2005c23109ea1da465387630e92002a3b4c1fb00151d8e3828c908ebb39cc4868e748463315c20b8c58835f06bc23f82308eaf39444758e4e8ea33c141044749836202a230bc61714f91b2653d80a503d61b223a2c46519251c8653e84d111b20f2a378ca7f081a0ba2365ca790dc6116404f86d6807b00fc01e82a8838329ec05281c080fb01f410a81768d7713b427582a680ff01fc4b746b98f3624ba357ca790b5a12dc08489308d4715d423b86190c8b2c0c29f463989be18e2318c5770af22a2a30dc57309be15ba1afc35f16060e022f3c17909160e522cfc57309be15aa203c30511f6092c35a85b88807201c404847f133e04e2171c4e505c50ffe3a7847b04dd0e0653c86e10b3d0d7e53c86e10b5a1002136ca75133a16bc13642f58aee1d2c2a242cb8e961d4c13940ef88fa03bc25c426194f21d3c31841d194f20f5430d412189d60a4a026c645009a280453c404d94f602cc3a2804d0e5a07fc0de81bf14f2179c12481e7092a29e40e8823f14ea02cc4d6812111f6188416b82f50b320b2c35c8a7c824326b424a8721024216e458f8260863f1edc0ba42cb8cb609862df864e80e703a4327404d8c8a01345008a78809b08fc3a2807314f602cc0ff8a7508f2092441b86b50c4229f432489a305ae0bd414a86cb037a0e64245804d04a60c7c0cd808991f207bc478835f094d01de044807680ff04944b34073847e29ec059874503fe29d41248645037e1a8c53c826111f60bfc183807314f61d1405981bf03fe29d435182490c8a23ec184807f0d46074422d8179047e092435181d108b6092c3ab86a303a2116c125830705fe07240e78399134a192423986f107020e7c35d8403080d01fe3a482cb060e0bfc3518399134a01fc0e886af0c0e05e4483812a80e701cc5128597093216e44d78399134a18041cf86bb07eb0ffc3a842618d460744059862105ae29f417a845b0d7101fe53e8a790392073c1c0839f0d76019c20183f5050e098403f86e706951d5e4d786b28ea30fa41f346f194f2074435784330de2099a3a2c6450e8a280453c474d94f6072c13245f9899611f2039c731144a23ec2cb85f90b7201cc2488951034e0ca2203ca79080e0d64373826105861ec40f14749935e1acc24a8721049519e6125867902f107ce32d85bd03e51ae612586b88bf317e412946759bea384471186748e8b29ec127825103ae1914512890709311ce612581790f42202239bc90709311cc651285f68d6f1adc40446cb906e1b2a395c40f07cd021e04380768e431c84395834a8e5f0e7c544472d94f607940de472b8146031c2b347298cb605e2392c18102e91c8605a809f0acd1c6e7498ea28e2f29e437184d106951c3e705870b9c3e38ca1a5ca79096e2c4c25c41d38496107c1a541a789ca1b4206cc1a701b2074a357c1cb0d5e29e2383cdb71b950ade272817480fb29f403e82b7050d1c1665d816f19790b1671582c51c5919562df896f01ea195237fc213044901c60dc85c900e11bde65d866d19791bd66738cee8de71ac414c46f18996157a377c6ef0db50d9671583651c591bbe057809f09510cde06980b9095102fe19b80bf06f506d62de81b48ddb1e6400046eb8312062c0b946e98f4a267c04546cf90522cd441546cd891620a2365c479134a1922364ca7b03960992351ca790dc21a8a360ccbb0cce32f21c1cd750f5235da1c0c38307011afe3d289388d77073c0e48a888c8b29fc32286bb14f629fc0cb81950ac51aee1ef824908120ffc18f823e80e301c432a431f80b6017453d80b304961ad416b82df05da0bd40ff8a7508f2200c4d286bb14f606fc0e4831f07311aee24685c9135a197432746b591f6122c12946758a4615542968e470a5e08a433a46b189da0a8a340c6df0d011916124823f14f229fc35a83df082628c420483ff07c229ec05983970bee07fc53a864514f602cc0ff8a750bee0b9417a8a7d0d62172436c86e30d71191616b88fb05fe165c0bc85b9135e06fc0e781c907322a241cf89a50f4225e432246b982f20ad43cf86b795f6201a35aca7f14f606540cb85628d63107c12586b10dad1ace47d849510511ac653e84d1015e12a22fbc6e10bed1abe2d78a748d4f132c0ba46a394f207440e584010b5229d234fc4a102e91a0e07884008d031b94545467f9c4638da03bc077094519f653d81eb03790a3e0f3828e8cf7092c0bc87af105d19e63d088048cef1274042849e8ceb14cc73d866f0ce73a1c338ce971d4d19be223843f0576) (q (ReplayFast.packedGroup 6 0x5d210bc779042d232e1968362919311c440347038eaa1c0c27e48c792da2ce44b746098ed61822462c047008a201a3cbc41d0f2d230653d873d08d122fe53d869308d122e66f2842b1bae37644228db7107e1be4441c2031a3234ba43ec70f05f5106620b81388657116443e428b8506009c145420f94fa134c45c411982320caa101c4190405076620c84f91a12076468e81fb1a661444107830110ba146c6e784f11bca14cc6fc88830a0107f620c81fc917b106410744ff883213fa45dc41903b122e653e8a0306f50c1e15182a7060e019a416c6e10dc605e2018c2a9054e23ec3de882e805f00c4017813e8a733a3c1108e970a7214041b38ea683cb29e4269882c830b29ec0f281bc808301040c2813a916f1dac2e484df0da522d62e18410804b0ab401282a2916728942e3807e9163094c24585b8915f142439e8732915b114c70b46f59a3a112c22b86f4915729e420f84bc8f83099418a87c09153123c4474653891a194a452ca7b0ee62ab439648a3892a1d941e348459bae21146ec46278ed6189a450c967168625a230bc05f00c6185a328c48d0cba194244ec4e70ac9226e3b881c291331a5434b817486ff375c1bf8dd8912f171c2504895812a0c2415144199a7a1d5469d40a9883202a44498cb0815302a46644893997632f45638ca6912329e4500847c911f143c2ed488b8abe1a7a444ca790d26280c26984170e7a11f2443c5af0f4a24b45a1892e8137026c0708174910b24c4598893482db144c28a817482d305b40b48a88887b132421e482d94f2280c3a786951059220e7078ea71c463a5c71b88210fc92206649843914ea33146638705194e10b243fca7b0166072c18aca7b062a0992147c28f14f521f6077817890f728c4206896690f3289434585f70cc21b62438c49510e121de37186e1080d21d67198e3508a6385c2a446138f36184a438c76b037121be26785730a8521b619d833d103521ae47a812090d3095c26044fd94f606fc55981c289f313f427c8d0f1a22341c5668cfa90cf0e2c1ef4865940224ba2ebca791402181a05ac53f016a14f22d8cc210eee0362298c2ef15162824498408989160222297c4130bad0e0e2d88a78845708ac1c1421b845614ba101c203043506c60d88cc8883302a46654383883214c2110c4191d110786110838303c23702431c2211b7921761108dba84533924114481b8182206a3aac75514f1206602e88188ebb015c3ae45998b3229e2421c8e510851ebe07c87ae8ceb29ec3b286748913017424444ab8faa12aa39bc73714fd1e0e3c18a7e86bf0d7c53c46b3860a1aca35ac3050d6915fe284875b0aee15a22adc85d0ab50e2634884cb0afd0e1e74f8ea1070e0e223f7c7ef14f512a62548a7c89b3062c060836c89871a4426c84c30afd21861cb89cb074921463468719037902060d68a6d010110e61188438909f02f416b484d86760cf40b9445f8d26117a425c07902f1210e269883a9083092c41ec477100d20ee3d28a13111920b62d1847c904729fc42a8a230e6d20867238228903f1254326481b818605ca40cc58f0b5a24c240bc5a70941205603f81788ca719743294657811a01bc32b48138ee206f2408c18d0e551fee53c87fb08f913c6278852e843f083410f834f0e0a329a24dce3305f7126c72182fa901f150457b85428e531974394480b8d361a640ba4571872615c23b7c76f087d153e6eb8ae11bb1088e2a782228fff125441446d58dae2c6436a47fd8d1213a431147fb964a0f223fcccfb08ae340c68c476d94ea11ec3b647f78182158a339c43f083219ca397c5bf135a193c591865287470e8c397444b9a3e112c67d8d028feb104c1b847ef83862ab40de47ed920e1fa62c7896e87130e2454446f99a1e1be4688413b94ea072c09d47e78122128a3f2c4191d0d040653c80fd020229d439d847c8fc31ef425f47df85522b5415340ff81fa03fc498435b827e00641ad47dd92e22c6c4b547d3812a0aa23e8c7b111a610d23e7c73d0f9b134c29e47cb92622c5449b47c98d3a28944fa47c791b2163c0bbc003057e05da3e2ca0308f91f0e276809504c507d64d681f48d7305d42af86b88f831dc436c47b38f6629e23dfca7901fe280423e47b9882e04f23a0c73b0e8204ea3d9c69308651ebe08783228f5b2024045812d02f11d3653d80b30e991e9e53f818d047105f665d8cbd02fa06140bb4797812a0a8a1c9c573072500ce09c803302751e5624a85688be31d942f847938126135a169ca7f07e20b4a2e9c5150bd612442e9475d8abe166a3abc8e111d22a2a337c7a90e92000220ac4151d3214e43b7866e8ceb1424142452d882a1d5c3ae8de71bf2378433a4501882a19ba278c7570a59088e3ae8757044508be20a822e85f71d5c17d4231846213c20fec38303f9086e1c1821a84430e0c11041fb870614020d8c23103f506be11881b0815706bc11880aa815308c40544427846206bc2134437835e08c421b421f846206bc10f420d846206bc1064217846206bc10b40d9846206bc06c44f7801613da223c415088d066620a819889df1054277441b882a106a21fc415087d14c63ae85308a5f1d7429742298eae08a2115c7571c9a08aa24dc75d1cf110663ae8e7a862714342878174840b23a424d41f988320eec18981f904091e4608c8322844f) (ReplayFast.packedGroup 6 0x2a0e3cf8831100d2a062cb85f702f10f5653c8a0307aa25bc078810907ad01a6584806894ef28c451288cc94e711241014a718f821d5425c463189da0aa2037c08d00de193a222c6310a8907f622281fc824b1ec40928970824f1ec4417812d024e2232537cc0d192629d46108779043d16ce4bc87b112e10f3e2d983ce94db0c243e941a194fe25142c48193034129ae53f818d119929a6032805f00c61e2246ec30911b9299e1108e96902f071c0e243fb8d0223c41fd417d83fa05f4222ca4308891a1e34388169373375c6ec8845137129963db878080d701ac2a14a21944214f2531c7bd0545212e29e884b0a8129862d882170382303252fca7b016607fa526cdcb14a9084628b80b304210b0e1848a4c857b38ac71682bd05862a22033c067098128466e18449142129760358174824b04bc0924a5b9a6622f2258c6850e7a12c21a3c5e707260d1a52cccc51341295e1a48cbc94ab37844db4045808a04ea529c1ef0b1d2946216834e949f06b430a4a4d81220a8a4b2c8e512c929164108e33148912962e0897b0b5a1b842524a4b816e1f9a524c34f19e10e761ce82a303ef1ef40fb4a478456291617d853894870d3c220420b861202f410549eb89be27aa520c46105e128fe1c984ed0add28e6220893c946f387c51acde1136e382a4f8c9ff13e128ce17589f48cab01c432a41838b1e25b20beccbb197a05f40c189ec8407385c68386f51a6622f442e8d031a3214146e78d2f1bca080c4ca8db70a3228466e5852c89071f9476d848293a734bc1014815869e33c468144839d2e3a9c21f84828eef1cf43bb46719036071232ac6551029140629987e50ce214024b2c24b13a51d0623b8802886b08ec33d817904962cd43cf843483e71d7c0f9419b9c1a387c43a89651c6505a639a873f0e822a2c0cd8168902f171c40b49c382da05d424881aa878312e425b8755138509561e08254941728445058a8a89cf139c1c44a2b82da0df2377c6e30ddd28a622784f2944f230c25447a38f4624e2218ca79142610c2373cd0f0dce3442130ca790e9e09842ccc59902f115ae47a84eb0ad5079e0f380bd0379288e4f98a228cfb29ec05e867c8d371e941e544e98d3613a2147c0bd051d281e58e8a069413329c5044a23940e179a510c0790a81287e3458a78943729e426981a48347134c50981a289d313a421e4a1991f60c242f34a09886e28224c8c4d31321285647287a51001226e53c8a1309a616b407783d70eaa1cf444d8072941b23e447882ee93ef032c4fb46ff8332118437f42bf9c560afc7164a09869e1d1410f4a0780be018c4f245e78b3e179a502c05f0bcd27de064813882ef38ac71682c502ee0d924f9c05d00c22792171c4c905c527c63d2837a93df1d540e1493f80ba01842d687748f3b1e8c49f46678f3a1edc00043c98cce1cba092c125105d0f1e53c805d00ca0f1c3b881c3105a1d541e449ed8cce19b40bc49eb80c601841c9856f15fe167a4f4c7b7105527962c7897106421ec42e0817893b3170419049d38c9211dc15a49cf91ca29e4269826f08ee03bc39989610f3e20bc091888c93930e6c1e4807381e601ca19bc129066e05e24c6c8e50f1d203e407854308fe04e234bc98d02f11a5634a86970f1d26f64de8a7a83b729ec0e381db0385271e71582bd1c59270e20b813e9163092c45849c189ca0b9a4dfc5f703a520be4158aff105d26f60e381dd0385176e24885da93771a2417149b9907e05e24b3c1dd04c925961868e008d871b1436189668dff0aec17886fe92970214327444d889a0bc21f4c3e907da2a223bbc4d30c16264c09c453992ca14e210fc94b0eee087a0eccded12ca076220ac965082914b66f689650a591da64a587770ed114064b2850089e737b427945199bda1462180cded060102ae3bb80aa884f1ddc4a58426886f1ddc21b420d8eee083206cc77701b10d3e4a5834e89ef252c27b400b9296002c6708cf88577259415d42f192ca0bc24dbcded1be926964a58cdc9343252c66d49959bda37e24c9c8e508fe14f24c8c8e50c2926363d885b915fe20aa4c5c761072626261a3856a930f11dc25343cd86261ff212ac3cd04aa09ca4c2ca7f07ca2b2c1f049838a120e4c2a3497d8252257a4b5c12904f511a6346818d08d1198637086608ea303f4191448392ca13bc3a8445f8dd6164a221c4830c3d0ebe221820286bb29fc500845e86b329d407e83af02710a0e1ac835d0505043e08780f9064525a62a78dc292cb3bb45188eee88973424225496194f220c441b824b099a1cce4af854488eb17643b2873285670fc453f839705662d1c23a45458a822be42a2468382121a0a13dc6ab08ce14f403c827a92bf11f413d84b892bb03f408a495194fa1e7c47e494b99a21a34669494794fe0fc41f0494594fe104c466ca7f119a0f7a464c8e5119124ee3d8893a920b125448249418fca3a5a49fc979126d24f622281fc80eb024c03a493b892620aa3e5c9790f9524c63d8882a925b0aac55582ac923329ec0f380bd0379244e0f381cb014a0712482c8fb060a26b43d887dd025e209a481c417126124063bb8c210ef2083210bc777042d0f8e20983e291ff21746e748fd94fa239426983ca91ef0fc419682d315960f92477c2e511bb029c16b48db82e6024c15148cd95d20e92348c68f0d22)))) (q (q (ReplayFast.packedGroup 6 0x1a141c6410d849e09442c489070fb2199c20985fb07ce08fc2ef87a5031e0a042c1827714f2068c40c8ac90d0a134c421873d0626092c4b282ad08fa12e42a2899b12420b1c0a9810d026e1f740ae8a8a85031c0c53c40bf94f62a1c24a83c7017e133c2b98281111a29e426c80af0ac606041fb8603108a15ba1e3c24f04a2162448384130bf60f9c3ec85df0f4a0f1c2c1827714f22064421824b080e0ab441743c78e0629e21c6c73d03510e0e249888e85e329d443f876507ae29e213ec4cb0815063e48388fb080e1acc4bd85bf092a1d94004896f0c9e0e6c50b8663157e24e2035c16d0bb205d445184430097092c34b4035806200d453c89af070629d201aca7911ca0ef41dd83b50826177c4d78a750e060bc4421806b0e06210c26985df0e7a1a1423e84b901de034c1de824b082e23941dd83b50f4a26bc3ec823f071a17ec359880908a2201c201872b0f2224843dc8477006a012c2b184350126019a035ca7b031a20443d381db05020fac1f7827d092a136454482ff05ae1f642b1850b0f22105c15685e1105601ac47c88d505961732035c2ff092a134c17888e510561d7441c824b031e226c1e3857b00d62262156c7bd113e0ab22ffc3090fa500c601889af14ea29e41c1c3830fb20b343338a85155907be09188d702f207bc03c89970c910f5e50984d10bfe1a5425480af01a212542b785670a2e13721c1ca7b14be06540cb856287031344513427b892a1f545674031992606bc6538cb1135e303410b842d078229e4509870309a6210c13d8a791086134c1788a1311ca1e944d783bd081a0f5c39e86850346116c3fd838107062b5c11f87ad1192201c48d892108ee10d40bc803107a613b40ba83130c8d0f5e20683bd1086134c1788a13135e29ec3ec8ad30d160e34127825103ae0f5c55e83830d662b54156427b8b921fb439e868503461fec25c827b087b23944d7823f159909ee342884311ca1f543a48313087a09ec362812311411fb667d8c93035e02a467a8d070dea002c27c8ce519de1fe43ef81e10b923a3c2698a1311ca1e944d78a7b1a4e13ac3ec8adb0d16289411f838d049e09440eb83d715b21fb256dcce519de0d9c22b8eaf19f638fc76d823f15be093c1288daf1b86075c22489471cfe080a56cc38310792b5e542874895ab1ef441743d78d16134c47286e308b603441eb8755082e06fc285880e95a71be40cb81950ac52af643584d3142629ec3ec824f04a2075c27e87550ff616b411d824b15792b461278a4b0ac52b3e3a485d9076d08a612582290b712b363428a130f4a134c39e835f0ff61e344b2824b1236201c5038477065508a6245825283ab38cc11440a5814a0752564c99712ea24da563c8631b9d2b0e246882a9583134c39e80ee954f16f43708aa6957f266c1394abd891a1b3a247c75f0bde123c0dc469f8bb21a7a250cb0d0db5106620c84a09187133c461888c95230c0445e8a90957713b415547d388261f4a55cc1750b3a169c4974ab783ae072c0e24ab58d0a198425e4ab38136291a558c4d30e7a1fea556c5d9155a05d2557c19304852ab6249875f03712aae34286610d79152e410822b0a9508962e4807e8427084c1124aa98b9227c2503ca0714d1132653d86850ebe0a121bdc4c906f52a9e36d8b0d0c392a963fc89d29547198c3328a8a9543239423887ce953f2bb41f041a394f21a3c39e81a2953b1cf433a41d58396075254dc0d908592a666e78a979bca22f2422c7550ee2070a37cc40d07bd1aee52a86bb108a113c37c893c90d712543b5886a947329e467284571471295e2ec888a93e328bc3dd88a09377389471b49a58432112452a42099d460822256cb07095913a628684e8932b295c65d417d82fa113a4b5c34f0d5332ec4f68cbc8bb729f4354896a89ff1f5c28385da83c313fc0f048bb917607820fdc4ff03f50aee45d81fa84270aec1094519932a14624d0c9951c2122f64ca8e0e836306c44d240a9815226923efcd3511790f0666389a084c304a4130427b8d5209ea1a5c34b078100c63ef803090cf219c53f499193e229f2333c9090ccd244e0c6891291ef23dc53f43e387c629fa020c04114e9185e0328616915317bc454481980c22062337c05700b219ba3aec0530eb912c62588a7a8d0f242c34347af898e26ea381c99114f91a6634687028ba71f5c2e9431b867a1eba0cdc6991216171c18d4105882e041204dc19b0e1d01b6036809a948b105c3c845ff85ca17fa2a5ce0b1c4a38dc2a58a448c3f0df41254485890a187a463c8e50f9e11c434845bb92f616ec4634a959a4a274a527ca2f0ebe293a1d7cd19075d2a4e1f883e09523146c71184f11c6e2084547ce8f1cfe0d9c2804a8d869e10ea543ca8714f5291e4108a468dff10fc11786fe950f063448c44eb945e13ac3b58a4f8b921b4a385c70b045126fe09f8a9d027926de4df882e910322044d046bb9bc626da34ac5ff11b9102e1c484c309da092c41780310f7a09dc15184a911f6234c2058828896314243b084b08b3329e4094869501de16622d8c39307ee150a230c5b1042e1b2460643ed897e0ab435d88fb05250bc64c88ae3108508760498a4f094508260cc822f0576118410e82f104110eb6509847c81ab035409d419d875a0fb40ce41d583d607120cec2ed03aa0672542c4e50711) (q (ReplayFast.packedGroup 6 0x113c178825d94de0afa10cc5610da1057653c85c90432284c3d2825d0b2e057212ec5c90da21b642fb80a3083e0f1a10cca7b049e09440eb8a770da21b642fb80a3116105763c0822912aa20620a6c36714f2115c67d8d071a3a296c42e8ce51362172474783c119de1fe44e98db708563744281851902ba28c470b8a790a9e097429682a3004a086427682bf0db605341a7415d94f2115c67d8d071a3a296c42e8ce519de1fe44e98db708563744281851906ce385c2e48e8f0da21b642fb88a101460dfc29682190f6225ac15f414d8dc6265203fc76b047e092453c806b0efa1b7c1c480d513ae26c42e489e312de053414c807f10f2277c53a841f091a193c042866b0976108c3ec824f04a2094c403815d10e60d3208fc0a301d5035611f8249071229fc42d89af1d5e215470b806b144a3b6408f84491b8636bc1c48a7f135e3abc42a8e1700d6289476c85c913b601fc3b580d4823f0ec4126876b0fae11246e18daf14f21df406a841f1275035653c845719f6324c0d780a919ca33cc6838d1d001613ec6938a5b03c2144442e8dcf1bca146453d8e3f0b92329c6588a7510f21bdc2468a590c9e33bc33687f913a636dc6e58a551342388c2918555104208ac29c8a8f05f60e9c04d84f3089e0afc1a7842d01b2085c6108c0d01aa2372035c23f077a09ec261840d15d60f7c346811f09ce29e454e84c30712047c13b840d136a01ac25487d914f212543af89b50bc220bc47d8837106214bc2cb817889531d7c08985d9013217244b186d084ef09ec2618aeb04ee1a3420683de84ef139c53c827d04f60e24261811f0bda17bc11a840d06121d7c29787d915d610341f283970af61f8413b84a88af70e5c53c89b50e7a116c125882e89531e9453c84a911f914be53c85bd0dc21b6c27683790545139e13d84c315d61be40cb81950ac501ae429806a84f70e244da811f10b6216413d85d9092a0edc4548784899f222409c44c3871226d408f8a7f04f6216c42c85d9092a0edc4e184710f0909ee42d827a8703239423882c0823f0e2408f838113ce1a342068aeb07bd0e0608f8a7f0d1629e20bec17d1c66019402f8364823f047c53d8aeb15a60e2442a8a790ed60e043ec44a986be1e9453c84d311ca1c844698ad902f1124e67787f8823f047c73f838914fe215471f8b3f1db2349c64981af194e32c4054800b1d5e0ef411f8dc31b5e124c53d87a510aa216442d8b3f017a1f6453c84d30b920de41ba8a2514e20b0c20f856311921c92249cc2101b210b41e08cf509f20aec224851119f6341c37a8a5b10ba373c6f28519092a1dac3d28e1714f233941af8cef0ff2274c6db8dcb14aa2684711851f0aaa13c441087e5082a3a0c17d809b09e6113c15f834f0dee0de41ba8a250b2e2a042c783ed03a61f42148c7b112e5047e575838914ea0d8c11f87d9049e29e43d288e514fe216442d8b3f10aa29ec4da84d3092602f4059876b0a16206c4f58619030212543c2847111920bd4137811f106620d43a982910c39124e26987a50b9228941c08a710ee2107c13288c90eaa286c0ba4381936a0e0443b877c88171a7424c43d78612029c16b40eb92de01fc0758178871300c41c443c78b721234129438994fe287c3c142bf99f628e20bece3310ea0afc0be84f287030de414c83750d61083e472820e864f137c36d431184de11dc34b40a583ae0292178c24f02b909f654e8a7a843b2b0453c41ef8cda193a0a9c24b1585049e23b806f0a7503fe4f485d881a71d7c3428aa680d7125447a806b0c4e0edc0b64031872200c40f783bf078a26bc53c80d3024e29d443f87bb11ea139c134848b092216742558175030216ec3ec824f0bf6158c33d80b10f2602fa069c3c5135e049c11f8a7914ea21fc3428413078a26bc12782510bf616241f3890711ca1f643338251049e29e450987a501a6017441b86b504fa20bc40387bd08da1c9446d40d382a603dc07f84170b1e1344069883a82a7093c2b180b10f260872093ca790e06104c50987a50fb2093c12885fb0b12160c483881914f2134c4728153024e0c443b98393055b142c3aa854481a7034c25b40ff81fe03da140c56301620db2108c907144a27cc42089e483df00c40f78031077e29e453a87d9049e094421e815c83df29e4381884314ea324c53c8705181a085c21c8a59077e1f6421e87ec831f1f543eb8ab882bb29ec0eb8a5e806300c41c8415391ca12ac53c85090e7a1a8c46387cf0b9a18043f189ce826f13942b2410d91ea0c9a05fca130701023e3dd88f50f0101ae3b285ed0bb205b444e40358e7e09ca018c031006a02fc01a803114ea21fc2ef87a5135e1f6412782510bf6199c2c4890700d60bc417288dd14f20b3434284c3092a1d940b685d906fa193447d85cb05ae18840588211050a0c8c51d8735141a03fa035c24f04a2162448384130bf60f9c12487d90cce29d443f85df0f4a063c047858314f20b3440c822900d623d413e408f892a29d443f8a7904921f6433382cd0d0a023c34a84cb00d5023e16687d90cce08fc2ef806b09960b34333816d0c2a12a4471808f0eca104c3de889f055a14bc15188f9101a13b41c4856f0bb2228c0f7408f905620c4125808f0e5d02fe47284130bbe1e944d787d915be17ec1f38667017e23942ef87a5021a133c4468a7901a6) (ReplayFast.packedGroup 6 0x163a022ca750756011224cc693140212623c1ca790d2629e42d7873b0bad102e53f8a2508151cde0d687b2825b048c09688268e4b1a043428594886310c453c46f5872e28044c246db94f6142446046c5994e29d4648846514a11ad63458a788d6326b445046a79c6a0bea34ac7c514f110ce2198a788ccf16bc43244338d261cec21946478f7a1ed41514641882e16bc09f463f8d2605d42af85a70d3d189e3b086d28a5b181c3418178836f14b442381b6804f1d540e5853c8047009c01182a88c2b33bc68486f48c1326b4554433b867a0cec0584267933e099a2f0c47b133a18922efc8e5118517361df8339073116f62d386a681e324bc49b80f1056902766e188630139152e2a5824f016d16ee41b883c863b0c740ba45a9814216522d2c05f08ee260a2cdc9bf14e9162e486832d0931162647283608af70c941df839881ab36bc06a45698f6e166a2b3ca2509be1b722acca79140212da2a7c835135220aa2a5c30905ad14be28b80b3052d14b63408849036d03864ce80e08a47239423d853a8a1f1d942c544f3849a225a265c3010a3510c6265843089cf1a0435e44c38e521962257ca030479127e50984ae81e729e42d4849f01e612f2257c99d110d12b62b4837d085512ae2b68b110acd0b06472847b058112a64ce85a51222099a240c7430a120a5a230c23d047612b2227c76314b110f6757843e885725d44bb8a52877b1a4c39d83bc878f20dc35a43c5922a12aa1dec4af162212021c8cab114f10e2653f890701750d8e68c87de869f25c458e896c869b20dc41742f190ba2a6204ecdcf01390b7e02e85ad155509ee23b85750a7d027670b809c8423143c550417d8ec2179a03fc2df05fe0b5a035c06b0fb229e44d7807f077e10f203fc06b077e01fa0a7ca7b0396297c059868d0f8101fe53a806b0e0a324c0a78a61087229646728cef14f2115c67d81af015233d468386f5001613e46938a5b03c23a3c03f8eaf078a00c41088edb04f639fc1b386871c7e08fc0be84ff04690afe59e88fc84f7084476d8d2714ea01ac3828c93029e298421c8a5919f606bc0548cf51a0e1bd452d8a7919ca33bc3fc89d310c6002c27c81e1078a370c6e7850307860ee47578d0314f60cb471f823f049e094412e8daf03ae112445c8db7137a19f416983e10a32372c5378e0107d2295415f88bd1c16271c06a8e250a3a38dc2a5425d84a20bc2108c14f14f200c403f868709fe1e120a7ca7f04ba215476c806b069a29fc53c868b04ba216c59f807f14ea01ac1d3868709a608fc3d288e50e92053c13d8210869b39fc1b38ce514ea1c146498461087229646778a7908ae33ec0d780a919e6341c68e800b09f6349c52d81e11c7e3a3c75783c502fa08fa1a5cde50a3109ee371834a84bb29fc5128a790d161cda101c2ff05ad063e28589ea81d724f422b8a78813b36bc2248db71bca1464508407f80d618f40ab83c5077e29ec649836713e2080c03f868d10a21fbc606850b042e10e411f867d1202027203fca7b00d60efc0ab82030c7a0f144f883670c8218fc316814f1d1e3abc53a8d270e0a33ec64981af0152002c12e8a7919ca115c5098cf309f6341c68e8a5b03c238fc3a68c0d06be085c21c8a5919de03ac53c84d314260d7c1d3823f049e0d2c37187d904a21e94472896503ae084448e807e81d739fc11f817d04f61e943eb8b3b1db61e14138885b144a1df44f188b30146063c07587e3069901160228a74869b0e4c253427b86ce3a3c0be87a511ca3b6c14c877d0146084212ec9f106ce3a3c53f8ed9144a0a643be890712de27cc0518a750e0a324c3a68c0d042e10e452c89b91d5e097473f87d91246259411f42778662206a12ecdc319f6324c0d780a919ea341c37a800b09f2349c52d81e10a2229e46728cef0ff2274c4318dcf1bca146422b8e3f1c2e29ec296817d1b96082c12e8db8840700c43c18a7f0d1629e20becdc319f636bc539407f919a248c518896e80d701fc035868514f103863d2880080d701ac4d8887080d72b7c1c4807f14f21a2c53f868d13621724035806d023a044c43d83df072101ae1c4806b00fe29e42758a750d1a297c1b38ca71926303410b842d035e32c411f809d9a4e0f0467d8c93035e02a467a8d070dea296c53c8ce519de1fe44e988631b86373c70b868b14fe340c76d800b09f2078453a8e3f01c202746d788e5089236dc45c817d04ee28c4101855914b9080e53d868d09fa1a640e587cc80ff08fc03f806b1362080a10cc32d06c5080e53c88e50fb22b320bec45719f6341c68e8a5b10ba14146e78de50a32385c76d8eaf1d1e0f0467787f90406274c73f8db7061e372c7008a55117a382c7118e1f0a4615540be8a46823f1b4408f86d882bb1b0437b804a80ff1dac03f414d872e0d7a06acdc3089228a203fc23f1c7e01fc76d8a7908ae33ec64981af015233946798d071a3a002c27d8d2714b6078406a806b194e32c453a8daf10ba05341248a7b136217243ec8391049e09440ae81d707be28c410c414d9842182406c8e17085a0f0467787f913a636dc2158eaf04ee0c144658e7f029909de6938a7908ae33ec64981af015233946798d071a3a296c42e800b09f607846e885030a3238fc6e184491b9629544d08e230a461554410822b1c7e349c53a8eaf0a720bec04d84f304a2))) (q (ReplayFast.packedGroup 6 0x11ec07d841701fa127453c899f0eb6266408084c702ea00043db802f105e07c43e240fb935a0c8c2e58181103e045c08a8a25034e03ea025ca75074e152c07e883d073204fc2e58145103d012600c870d0e3a02cc3ec81bb0a2e06cc1f08947072e29e453e821d0f6a2394269896114ea180c351847d02f2105c024804a820329e42a282f508fa15e41204001849a05d43db80010fd620ba07dc6d10db20934361817480971e7c2014019816603043ec81bb0a2e06cc07d85170032012a07dc3e1128e0e5c53c8a7d0e7a1ed447286030d46158c53c873d09a6264c53a88e501fa0d643bb899f0d0a087415a404b94f21a4c2f8402f94f203ec07e85d303021e1423d8743107a15ec0178a790d26174c0c0847b0e8600242b985750aee15e402584c70a4a09340ba82950f6e0cd41ab824113460394170404b94f21a4c20b8101096a27144e6882c805f151429f81ad099a131c143824d02ea000c3db82a10fe220ba00cca75003203f4420401994ea0e9c41e81bb0492085405982cf0a2e06cc00c813f108229d43ec81810ea2172c0178765115212540a387850c9a0f2432782870e1219b40d685450ae6012a10ac0b30376145c53c86850e7a210c0598a790e7a145c0d982150f6a134c53a8993074e133a10aca79059e1f640dd81b30fee22a43428a7d056608540c0835b051619bc3d7817486b70d6c287484387c220ec1cb8a7d11ca134c351897d08cd0d6e53a83a701fa0d6c3a8466f922a1edc33748418182158a416c125105920fe2668544907b26bc1cc483b952629fa1f8c3f104891b0e3db86c285930fc420983e685431edc15082c88edb29d42f4876c8c2311ec24e404984de184402440e994f21cec21840e581ca03a241cc1750e920e0a03eca7d07e201f2413cb31100503a607484009023115c49e445d9b96295422e8dd8901f12c453c480d864a0e62113c41d044d200647d82d68ff329d44628809133e04e2122c40d04890bce20682f28fcf1b6405186d08f6b02cc062860a8abb1d3c26985af0aba2242291c60b0e9e134c587852281c311cc070435d94fe241c1ae426d94ea11ec13647938b2e17dc0e986968f1b0634249ca7919ca124a103c68d0d26081a2e1c5c30ebe198425044b394261b94468898f09651da653c8a0309a612e23b3ca7d05ca0a1a132c7710ebe09923adc99f135e0e62376ca310b921b4a314c62904951b362668a7903520954507899b04091aee53f81d705a5029605282508ccf0e5c4e883e48b9b267c2e64585933a199a002c0050b091ad60418a7e8d5b2cc440345f3874e15ea1e1c3b907862a22181c30305ba0b5a2e3ca79099a1e322dbc83704a50bf62e484c281070ce4127825103ae1be2040c0f10102020c17e454b82e6118c3a84487906e1b320d5c487035512a63a486ec88bb295435d883f1bad109653f8a9f07490f66518840d11410f4653a85d509390e763af833e85370efc19c839884b3107446d421f892a26b412c4009935600220b3c4c70a89002647c8008826b1e4c40441078f7a1eec496410394ea040c0b3859a820b085c2db40bf8ed2087c53a401b865a24341a283dd068602c400d80bf0fb2158c0bf856902ea12a453a81ff05361ab44ea8a3d147610943d289ff159206b403d899114f2069446f85a70e6a14c205fc0bf02f60e2c1a2834301620f74196890d047e289435a8134817f05ec1c5801b068a0d0c058832d0f4a27fc48681ad00f629e44c8845d1032137432f82d70fb20c240838491017e092c129401b868a0d0c058832d0f4a27fc19c83dd07b2243442a89e713ae08fc124839d02f60e2c09a81ad0f6a006c53c86af093e041c2a5830902090e761a2834301620cb41ee8785095229d40ff85c6820f0f74196817b071629e424f8a7503fe006c0d682490fae1e944ff83d9121a124428a810704920d141a18339065a23ec08282d6820f094c419824b020e0df41e8875b0ece17f447182ee820f034405784aa820b0e741c780cd019e08b40198139020e041209ac7a513fe2b243f387f909220db425184ed0fae1e940ff87610a2a1b5c2f9856f09ba23e409a80c70116266c3408a788ff329d424f8a788b8f0b3453c44258946171c3b084248d5b27fc3e4425f91f6097c13442f78eaa1cf40df41b1836232ec05481af192632445628cbc81e329f447382f68117022c07845db8d5a176a230c46114f9100e35b840289e7014427945a580ba1692079c0f314e9054e02e815285bf019416f4737956a29e227ac4f50e6d099e1d382668ad324242b443bd877a29ea287c5090a1d12062408a7a870717bc1c147f3953a29ea3f0caaf14fd1be637c8a7e841f083c53e40bf817e29f21a0c34103221e42250c4a10db10f1642c83c489d3215c27444dd91d613722e8c0930fc2128a2a0c5410eaa203a18bc5d1062e15623f6c25712591f8613a82a88c470904519454d9132188c263854d0a891b164838a010c01108651884208b6f282436245a18b6e168434f47d1849e094437547cd906e129a2ebca791402175c296824b130d1f163f9824b0fe202d22b6c39302f213842b647c18d26280424b47b994f228041af445988b229e23dac07b0ac511be375846e8edb29d42d1876c8f67092c41747a98d4605e23c9caf910091166266845885131ea414443ab8e7a14fc2a08477099a) (q (ReplayFast.packedGroup 6 0x29f43d28a13057e1c0a27bc42714b513ce27b84f28b671b8c2d940ab88e602aa3a0cde711791ce66f389a08a33379c28c46ed9bca268236bc8631ba1035e42e80d68d5721746e841b1836233ca34ac1b119e9002e0d8800a815302a4679468f815233d221dc0a9001502fe05f843a888302fc2204439817e33c210bc217087108c610b823081b3036421c45db933a1a5217ec5e505f90aae49682aa89531aac2ed405980b212a22e1c68f0b850b861c582e08b8b245c2e2469b8d3629f2009c19700250d6e02b835a847308e453f46af8f8229fa24cc4130dd90b8e24c8a7e82a7016c0a9419394fe104c0c983a482c3216c17140e38ee213b4071856e80a32444028415f82be058212fc9af04bd15a63ea856887071f5c1c146958b5e163c3d28a13127100de2f28729006d16c6483840a8b47217c3fe44f389f213ca281c1cb062913ce28188ba88e70364118442799f6115c1e440558d0a01542f485a309e50b8653f890d05c10fd64948e7e835706ac1fa87850bde13fa1fac1a30355087e2f68765043d06ae53d81ab0302279c128824f0fee075c0df875514350e8e034879283570e8c3c281ab13ae279c59f88590ed61f6411f825d11ca11c45418a7909a607442d8402791ca11c401343a38f0a06ac4eb89e313ce2cfc42d885910fe29ec1d183f507ee21fc3a488e508e21e94437823f1192092c53c84d30d5d0e8e43f89ad0fb2092409288e508e229e426983a287eb063408c8a7909a62394238826f0fee0bda1eaca7909a61a521d1c3d50b6106ae0d581e514e909fe1fa83a283571e1442d874910b20fdc0d540eb884e03aa0d5ca7508e6279c59f88e5047e2a0c13f8a790ed2134c2a380ef08fa031c4af89650c0a06aa2e2c5c503e91ab64d786908c1b17ec03d416f882e05bc30683a70b3502e647582d6813f027c05c86d68787092c35685b687470f0c1d183988d6f1adc3fc46fd86121dfa17ec9ad0ebe0bf236ec9ad15591b0e17288dc8d630f140ba454d8a9a05d2352ca7b0bb21fca34dca130d350c16182877e8d43385c38742cf80be016c3af85c9059d03ee07d8a7e8d230e9c1cc46719402241c36281791662206205ac47b016919be34287610b2d177e11a85de8cbf05fc2b14653877e2032328c55d14fd00562e486b0801f0054007801114fe0e2c24e43e786720f9a326c7570d45004e00980110ce10b8e35082e280f7093c2b180b100f60db22ddc8e50b7519163ad89368c87248c49288048c4b267433c46118fb20924301442594021092301c24b04a626b424685b8882b39fc74184148be327fc564446b8026004452541ab88d606aa2f3c6eb023205ca2a1c6450a85023e3ec8249011d0f462d385ce80a7194458c8652809f29d4029804f133a11cc1e845d59c56233c71645c790aa0f8207dc33901f512fe53e803085570aac25f84ed14621b42282cca708ca14fa281c61514b500ce01981390f8e240a249c8eb0cbd077e0ef8816885b0ed41dd8a8886571a8c10a427d872e28041f04105820a11020c8ca3110c1035e281850512d2373a006c00d184203644408586805b339430a400d805a1a3406b876b0d1a0034009817f032e064c13e8a7914f61fcc2cb85d9049210b43db856105ce1f643d940d78ac606440ca849314f229ec3f98881042e30341248a790e7a1dac21688fb0ac20a9437688ef11ba08fc53e88eb01ae134c3ec85a5065515c64d68870885b1254284876b085a1edc3d885d909ca0b9c2b8442d892a26b41344403842e10b2195c3e506560e5c418879f0722105c20142df8e7a134c50982de86570f941cb832a876f17b41db4493801e005424945b38dc2107c2d94587849e0944249427d992606bc34681d7092629e42c3827c83b31bf40ec45b7849616ce3a087388afb1e844bc8048805b15f4006802d0ac516862dd883708ee209a2bec5a114f215f44868c93035e142439e833906860e2c0eb849302fe171c26485d90b0e1edc1a7858f0492054a2d0ca7b032e0e2a2c3c6430c56329c65e853e8afb29e41a1838b03ae05fc53d82cd0e91124e0eb8a950b0e124a29fccb114b104de0b6813702e9143e52d87df0f1a3492028c05100aa016435285a081cf039c07a8320899f243448387a68987125447c89b304d10cfe53d8765067d127653f858704710a3e1478a7a81b7036c15143c99a0e34721c6cdc3089229321adc04f14f21cf434884c70b5a11f2167c5e509850406080869d059e145c05e87610f621ee42f343598baa222a17ac27b02f105f602d82f4803336bc42e8018820329fc16781bb0a2e030c06080bd07161ec40be81010d0a29e219aca790d260e32191c7471476081217ac05d14090bce1c9814c803339fc6e184491b9e144400c42e1944a10a20b0c1610afa10aa16cc2f314fd0b3e12489ad092a09a2159c97b0b7e0b62150ca7f07be17241ec428b94fe10341ef4287847229fa10ac6c50ae605320f8c48b0b6d053639e883e825f04bc09a41478c2229d20a2c9070b65045e39e85c6822b05e433084e30db904060a683e081f729fc20783de809729e43498400809324dc58b8932806f16bc312402f933e180200ccde51521005e01b801702e50006000832f0662206a000c0b3059e030400b87d90376145c0d980190e3a1c8c38a870d09fe0124004823f049e1fdc12481810096) (ReplayFast.packedGroup 6 0x14241df87d904a221341cc860f133e1e84418813488bb1ddc2b1444f834229d4378824900461f6434986a505e62804487879b0f6e2064125882f13590f3e41887ab10550a6e17987810496142439e84d311ca1f3c510832b0fc626b434b41a18046068451284950e7a142417987610f020a5c12585c90c5a1c9c23b8575094d0686011873d0a121d8414b869305e6289424a873d0b9226b4316890713ca29a44f983210aea249c2eb403d8b921c9a011c23f181a08c40118c210c8a113c3478d25007a3394279861514b636bc06b82f314fe1ed41cb868505b238fc757829b0492267c3ec85871b862b1c6db84490696372c39c8a550aaa208411588490d4105ce509879d0b1e0f3a01ec23f004614243428e3f0e7a34940b980230a121a1422b8c0d184219142278e3f1a4a00f4118843b0d1e13e46d782bb049211246e185111d5e1de46108edb1c2e29d46498705049e240421c82510896068452d8cfb154a339447f8a431b6e0d2c22e893d0e7222020b9c39d06ce39fc6068c210c8a113c7578e8f0ef229d46498705120210e4606823108761a3c27c8daf0576112c52d80d71db6092404e8ce50fbd020639e84d311ca0b7c4254023804608fa01ec73d0739008e284830914fe1f641248251049e132404a800f082617ec05b817315a20e9416b85d10046010c01e80808993125439e89ad0ebe1324316814d094a213c125860308ee154c25341d986ce39fc6d78e8f1c2e370c22481d89103155406a8ab287a30f440ba487b941e2a2a179c50900c20bca2aace170aa9205e6498c0d042e339467745558aaa1bb471147399c2e147c28d8e23061a380442046ed8dda205c39c45bb91ca16ec5104877941a12b2408c81101a9213e125893102f104de47d81368f070c24427477b9b862b1c43b441984a620ac47d8a6282f71d8409b403994ea05ec01c84190f090d6642d8a84851329f417284f50ef60a22056c77f015a158a04bc907133a10cc3c180970b1e0d62144c4f50512161243bc449152d15ee141857a8b6316c453f46f1877e0c94348454794fe28942a3444f889e085a04dc09b05f51a8676d8a7d0d420bec11085390de2105243ac68f005a143a193c6e3064d14064108edb0a0107661868eaf1db6076225dc8190b1e092c25d87d90d2d181e12481ab0236181c0ba412b8e7626742d7812a8eb31cd43ac86df000d21ce4cf829a8c0f2a1453e412b910a04ac29645bb8b761e6418943d192160f421acc9390f421e6c303835890e3267410a43578e920d5c0ba45a9944a1e4a0a6c6850dc616a40a647df951a1f7a429c1791502214c40c486f9d5e092411f80188f0301743c047c199621f02432ca2f0bed218e2be8733099a1802179c06305e5217e02e80610c0121763498a7e880b1984202460781ca181c0bc44db8dc6136c2ca485788ae0d8a429ca310f45214668183630031212610e8964880b10140bc484794aa1ce2102c73d147627f410244af94fa2154257484594922a92420cdb71081210e5248a8c875725d43ab83aa90831b5c3a0482d933a1e0c36247dd865a1f72309c59300ea06242b143af94860eba05cc517062602e430947dd8bf60b222dcc75b0b71051e53a85af028d1ed653f840d06720f92357c5ad1109151e53f89070d5d031e0778547018e0f0a3cac05d00c21e0603286708e8b163c49c455b8faa156a37dc7650f290e2648387b5071110de6538747086e1d12366c74709890ec61d881ab13e913166538c21181a1de421b84c48c8b30343bc80aa83070ce40c144af895e29f22feca75074e040a2b4c73d02cd15662138ce70c29045e08b8a78814314ec05086d483e717940f94541933e15ea1a8ca790d260f5200fc1ad003e0bdc13740b5816a0d42261c7e70e4d12ee356864485971dc43b081bc856727bc22c411b823629ec53c85690d26277c36d411b8566046c0ca81970ac5046e4d689150f6e15a44ef81ab13a2044408d89d713ce12ec53e882f0f020dc447d862114f22064418824b07260b2c26689770df606a42ac85fd00920bdc20b899f09850ace20682b28987142c2a042af944a0aba159c7b7135a0acc48a85690faa130c4ef89d713ce20bc3ee824b12ee0b2e53c82cb0d9900565128014884b0e5c212460f897211f430785448ab71e6c2ad43958a120e52413c8e51321131661084c50e89026e70b809a8a330d2c40b85188a0b085c2828c928e8f329c3a34741952e1d0440bc9691b950ebe1d78706901b29e453e84d3140611dc2388598900b11c43a8437b94fa216c1bd47fd8ee21d940de42a988260aa23fcca7f082629aa3f8c18d0fe91d1652487450871051e53a899d028d0f062f688b4861715bc1858aba842f085c52c83c11126100a3f5ca7b017a07ac0de47df94f2115c44147a3872e28041d240f381e6181c0bc858f0f451f2e3d087ca8f8f30843bc84368f8329643b180d887ff0b9447583fe8d7f267435f47b593fe06ac3e44627849e094412487d9120e189c4ac895712a6243437c849d14f21a3458489b68da31d3c1364083810629fa313c907121a1be44838a7f12ae256c3688a7b14f2189c2fd425f892a097a368c68d120e29fc4ad8957031a1dac36847b38ebe1b423c6cd0306c51dde3df83408ea3263453e40d981b229641e0889315351d1e2398cb1078214146498a9a857f))))) (q (q (q (ReplayFast.packedGroup 6 0x8c03d80c70092157417284f5049216bc4838a010af622144a689430fb20d34416415f94fa0f1435f894f040210c40ba407d809216bc39d807b120e280406386930be61614442879b129e08040b6833e809314240248a7d101e008c03d8a75018e0b941eb815f120e280403e841d0d26078c19e836f067602b440087d9078e0e3c2b18093054e05ac15c859b0332105c33888850a5a1c0418b41e380f6203c0af804914fa031c1df802304920b941eb8a3b147a241c500807d083a0e644cf87d9127e15f43b28495135a0e4c4c484ed0832095412584cd0669012603d873d00920b341e2816c809301ec03e80c70f4a057c3b2829700920cf41e2865f0bb1012653a83bf059a17bc3c289070d260e644cf826700920f144a485d90b7a0b8c0bf845c82bf29d437880c7847e14240af8a7d00fa008c36180c70e7601ec349890705120ae40cc85af1402012c3dc86c7131506663d8883103c5057e063899d0f4a0b02081c73b09a623942d28260818f008c0638a7d05ca0924166815f0a2e040a0afc4b10046031c53e81a100f60b9451d8a3d092a1d944838a250b920c84256887710021cd40af87590c5a14ba081c16d10021f6453240c780f6031c48387a5140220644d683c5120e1a4c39e84d311ca1a943f985a507e618f43c440c780f6241c03e8693004617f4124810300f60f14141807b078a1e945008199004601ec17281a10fb2031a081ca7d0fb21d944d68103144a172450389e505f719842b34283859a05b20ccc69311ca0dec352410380060f1c0a987bd0fd9031e53a83a714021a4c39e84d311ca22243b480c713ee14ac40086fa80fb066403d810314fa008c27a85af14020b941eb807d133a0a0c51e8a3b0ba60bec0cc810314fa01ec011807d05ca13d42bd42fb85f6144c02a86b885f71cec4ce85af14021d8414b84c909ca2624500866f120e10ac49a42838b5e28041aa83bd0a261324141865285e336bc6e1844905e1040e03d8103033108be3818859078220e20ccc23f00f6115c67d8c93035e10ec27d86930046349470b8daf0576066453e8e03061a08bc73f87610cde1cc41bf8e3f0342308412480d91b861a3c28884270602296c28d88ff09e22a5c7118e3710421f9417d807b0d26092408d83330d490bee76c8eaf082a0bec387838d1b6e2a946728cee845f29d4378807c833301ec5128a7500fa1a4c50185f3120e0e243d28a3d147620642f8875f0c720d64124824b078a120203ec07b00fa1cec34985090739040e02a83590ba61ac203ec23f00fa0d9c7478e3f07a229f41868e171c0619bc03d86930ec21cc41bf80230492370c6d78d25192606bc0d08c2101b21a3c2138a5b11fe2a5c7118e37104239fc3f28e971d4e115c67d843b09f60aec28883010a3608ac2998eaf087e06641098a41045e3a8c7498e8305f61c3c1c68db7154a3394677407d87a229f41868e171c0619bc03d86930ec21cc41bf80230492370c6d78d25192606bc0d08c2101b21a3c2138a5b11fe2a5c7118e3708ae33ec21d84fb05761444180851b1c7e20841158a75144a0e9c0818eaf0fb211b453e82e5065a01f4356843288db3b6429c82fb0e1e0e346db8aa519ca33ba1e8c07b0d261d843988a2506b2124403d8a7506b21a4c3b0802304920f141e8807b004629d41d381ab00360e6401843d1896217641e889db0e7a0a1428a84950b9226b4236869e87a30f141ac8a030ec22894349858b08161ab43ec8917049a0f443c94491920e0e243d28a3d147617c412483c503a612062ec868702ea1d240b684910886094c14b8a8111e21cd42598a8a88db05bc32c43d182da110a03dc07b0d0a1cec284839c848f26742ce82470bb5021e6db838c80f708fc03d8087001e1f842b141d994fe17ec4a240879b5e29fc03d8339192606bc21d8d2519f6115c27d82bb0492370c2248511010e39fc71f86f919ca00340548db7084e0e3452d88ff0696155439c821b10420f440438a7f00f621cc3ec8a7f081a0ce41f2839703b10f4675786a083b319bc313885f12c9068605386fc810f01ec2f98a7480f708fc124807b14fa380c0d08c93035e10ec0118d2508ae38fc17283d71842036434781d880f708fc0d0802307a212543ec800f14fe09242fd824f0ac601ec11c80b10126021c486838f06da23940d687a51426206434d846d04961c8406880af0bfe0aa447d84aa88db1e94228825311f6200415480cf00650f463ec8d25049238fc0d08e8f04a23abc472866f0f4a284c53f83d1121a0e2c40c817f049612544d682cd100e213c417846d063d0f463b086850cde1e941b38e7f090228c42fb81d31012201c4cd89970eb61e4c114882f00f211b404288f911e21edc3ac872505de13941e8409d992606bc76d8a7f001a21d404e44818892370c6d78c93035e10ec22b8cfb09f60aec2888edb14fe0f7c672800d015213dc04e444f8e42024c15441a194fe068453e8a75004617f41d3832d061e23dc3428a310ec20924172807d107a1f64219c0030f25068653f81a1128a17ea0d0ca75074e29fc196839900d5008e011844f0342131c21941a18046113c240844f05e6008c0d0823f0de215043ec876d0ba605d41268a010f3616bc1238744890328042d784c90ec21202264c99d0bd217ac35c444f889e131c0bf81a100461a4c39e823f1402) (q (ReplayFast.packedGroup 6 0xbcc00280130f02092c50084950a12013c48687d904a6137435180968027008c53a80190c26013c002850900261254179824900120cc439e8693121a022c51d8a250ac601e426c817102c60594040408b944a0bcc124800906621cf4349890d092e27f44fc8078810306b422a40798fb2158c26c81ad0a8a11142ba89a7109e17044c083208033008c00286930cde1d8439880190c42092447d87d90496125412940199c7e004c76c8a750a121c14649830d0032125439e80050d261d84398866f0046004c000823f04920024125854714761f6412988f109ba28042db899712521a040254019847e3abc0d78c0d042e1a3c2138495000a1a4c3b087310cde33ec21d845709f628940118e171b5e09240fd829b1c0600641b18d031492240405e80c70496094c26e86a30d2e26b2009ca75000a013c4868023068a0cb41a183dd092a092440d80130b0201e43104013847e1cf400280230492046c02783450686206c19684950a120bcc3c0824b002613743ec856304f60f0c0bf858f08e20c72009c2530fb10016011804f14fe0cb424a8343068a243400282491036004c24f8a7d0c1a01e43bf4013804629fc0278345065a001439d819b0026125428487610c3624344ce857d05f901e63ec88fb0cde0382009c20b0f06158c18488eb032e11ac3ec847b035a02e429e40078fb2094a002c23f0046013c53f8249068a0d0c53a8509065a125448680810bea02943b0866f0122008c2fa804f068619bc3b08345103601fc0e58685065a243447d8563100223e447884dd0efe1f640cb807700260bb41c78a7d03da284c3d280051592022c41b899b118a1adc403868102d2105c03c8085000e14c2048c56509ca03843a482cc8103008c0278a7f049211246d78dc3068a0d0c71f8c93035e10ec284868508ae0cb424a83671cfe3a3c4868c0d102e1cf410b868f09f2112c0fd85110ec20bcc0488eaf013a020464981af0876303410b868f09f236bc53f8817089607ec1a2834310360cb476d890d1c2e13743ec85630d46025c1cb8a13032629f47018cfb061a2142040c17d0102094c3ec40e184a607c404081970ac502061258081094a1e8c51880e6812f163c44280810b5a1a5c4d640919036158c048819709461f640d685450352154c20f82528103163c357824a800b163c3008885005e2cc4320800510a5013e02784950492045c4ce847b0e7626b401b82cf00ca1f64427407d933e0e62027c23f012e29d4011804f049203bc2c9818b0312158a027c0970046013c124807d0fb202cc00487610cde241c34980e903e20f1c478877f14fa0e243d285f114761a043be407d8fb2324c0d7807d18420364347842708ae33ec3bc8c0d0872340c1b18023009e29d428480970d26092421d84fb1b5e07ec33787810ec2241c5008e3f1c2e020447d80e111ca137453e8e030fee0c34074805f00060d1c27680f3004629d4284804f012e1a4c3378761049203a42ba85690f02280448380e1010213743fb8181023620e2079c1bb1db221bc087886881df1f6402782f30f02125439e8009120e280434980230a12020407088f111d2094412786eb09ba1fdc07b87bf082e1494442840112f2175c08582ee81d328943c9875b0d8903862d085b7166212ea03ec023017a07ac04b890714021a4c53a8509009e2894124878311d61f64128824f01c2008c284804f092a2adc2d0807c81c3151c2d887230e2a1c3434387310d96092c07081a114fa1e143d2808b090a1d6c49d867081c3013c2d0807d0929025e3ec802314fe1e9c04b83df146226b42e482cd054222a40d3831e818f172416681a70e91025e0ca81970ac502060f882f3042a1e042dc407d8e7a241c5008693022e1ee40af8862809f013c53e8a130102008c00080ef0e461c74386807d018e241c0ce8a750b5e2674079407d804603bc391804f14fa1a1c03e823f026e194430388e50fae038203ec04f14fa008c077871d0e1a284c22d80810e461a1c3d2823f00fa03a404b40f38cee03ca09bca750d2201aa077c04f14fa0e243428a1301021e9411f807d033603a438b80978ba61d24123404f812e008c02780810e461c343098146812f008c02787f114fe2804349808100020d743bf861314ea174c3ec873b0b5e0f1c04b40d1873e0ee41cc404f8102008c00080d101de013c01180d1074e20f40778a250d0a020400087d90efe0f1c0d1404f94ea066c2d7873d0046051c02787230e22151c0d0877f092a046c09b41a38ec21e4a077c02314fe20ec0ca81970ac50346040802300020c12040c509010102d653e87030422068c3c240818102008c3fc8a010d261cf4000826d047e093c12886eb0fb21fe44ae856306da06b4077889112c224a44958134810314243ec823f010208fc124824f04a21f64342802300021aec51280b50d5a0bcc3b087310f2608a426e85a0816b29d44ce80b4810329f416f860b09a623943d2846714ea1a6c35680d10f5a0204378891d140d06762c087d0816b08fc23d8249144a1cec3498023016a1a4c398871105b502d605a84dd0ec2074c24a825282bf1d6c42740c78ff2008a03ec023000229fc03f8a750396067403e8a7f032a065c2b1407d919a071420481dd04fd01ee3d882688093280c0f284d30ea1008e02485af0e7601ec4838a01018e1a4c03e804f02be) (ReplayFast.packedGroup 6 0x39fc6728cef154a0a5e71f810a81bb037432b42938686206a144c5c90ed60bea141c56105490a06649804884ff026406f427b913206941fb40a1899a1b8c05042738ed61f9a138c6d114e909b6486859d07be28c40d3424d861a26ea120c30d0a39057e4a08e1f1d4e126c120815e848f0d9c74789411d4e147424d84f101d209320eac67f03aa091a133c97b13b1016653e81ab00b109863af85c9135a047a12cc65b0b5617942f042558ef230846068cef00461b32126c6ff04833a0c120410f9c16387c410851d045614cc0874247843604aa120ce8f06ce1c6a117c6ab0e81063e3b8818e842b142410a42218aea082a10ac76113d5082e24587cc813f0e4c2a28087013e0bd209bca7d1c060c3409b41699c3e05a2104c0a90169081660687c68023179c008825882573a3c0954193952e04ca003c3830326001a100c47f078507be0bc856d09c2142c409829283d708fc47285a10fb1079e3b589ad120e28944f289eb09be142c283831504e1078e4d685c904f107762e483690641073e741855106ce3a8a0e4ce8301ce067405282130ede025a0e2c7a5133a0b020e0c5c9135a1d7c53f83a514620f643db880b023e24341f040f39d0a039c1b380e901e506ee1c2842d073106ce48389ad0ed6289451141a38abe0f4a0cec36701c1066e2b9854483271edc12689ad055d06162e489ad092a1dac13c418384e620aa0bec48d03dd05c6118850481df208411580e914ce029475380ef042505be483816e803323d400c416f94061a2c51283b081ef370c6d788ff003603da0b5c0970425058e0e48966827f29ec0c4818481ef36dc39c855501ed034626e81f0809b23ec3bf402b802e00ac53a8a5f002e29ec0ca81970ac500ae12487d9002e04fc3f787710056127c19680d10d1606ac02640d1802e29ec09f87ef03ba07b4015849f065a03441f083e9016601fa09fc01714f606540cb8562807307c41d18228805729f43ec816b0056005c53d87ef0ee204fc345859703ba07b431080b3078e0bfc0df81cf02de05c2015ca7d02d6005c53d82d306ce0b647478e7f0fde07ac610823f0892058c09f8cfb08ae02e46938daf0576370c2888e0306023abc71f86210166297c172825119ca324401c80d9084e33bc52d8aa5021600ac14f84d710cd05c64ce86c482df0cb413f416b802e29ec0ca81970ac505a64a08ea7087e147424d84f11d0603a4749820882cb013c4414163835e11cc64881c11841057e20d808a827f29ec0c688a48117022c09f412b92820d9c095410b958e36dc39c8dcb09e2295429985550215051e224834a821f024424d810e825714cc095410f94ce043a0a1ca5b05e104fe0448212804703643b18022826f146c54b84f10cfe14cc41084828267146c33f84f10a0104ae048810f9d4e043c1094121849e17ec140410b812220840858212821f10fc044410b8ce60222083c0970425040e74180c68203370c224851081ef13c44108533128203ce0528ea7042603be21f809681d3088429a40e784423a62070c7e50a69031e3f28e98817f388c28f40bb9c4638e205cc43b09f5002e00584fa816b10ec27c40ab801613e2052ced9088d027676c84ee812f3b6422640919db6111a045cedb09dd022676d844c810f23ac16b40818d9e106200fc90d0305007600e801e806f1cec01b407995f2203203ac39d14f501664138a7c80af079c53d405580ae0162027c0bf0093085c21c4039835e3394054402b853a0b5a011c0ab14b1006e6d780868033121c33d40178002005c3b088f5092a048200bc00103420afa009ca2f10ca18a2003c5c51071001667d84570f1900060278001067229fc0028a7d06b208ba002c023000a00040598509009e0ce419281a10efe23ec3b08a7f0b3e1e0430840058026013c000833914fe001401187150e460c944368249067a0bcc39e850906de0dac51286870f02092c00b8495000d005e1998495107226b406389e88027013c0008339016a29fa003c00707da23ac15c86a3033219c2002c04f00020ce42a34001800a000453e80230026013c486801b002e280c3d28ac90a12280c3498a250ec20d6405d840b0e4628f451d885904921a1c2e4863f0e92110c4d683fb0ace279200bc0050002005c2e98a7d14061a4c024885b0205005e12480050046013c0008a7d1406004c0048a7503960cbc573801b0d262434512876106b202ec2058723147626b42e484950072196422f816f028610bc44b874907f5004e002800114fa1424269873d14061a4c10888e50f9e20341a8860f0f0a216c4a880dd02660ca2000c0050d26013c4868023002600045008495002e18843ec83c70255005e12485af14021424438858505e62674442820508f60cac3c0824b12ea25dc3ed808904a5000602780230662005c00080750ac500060118017009e00040028693121a2894124877f0fb223ec0f887611502241200bc04f0662008c00080130e76001424a80170492001c1ff81ad09b2158a003c50900121a4c3c18801000e158c2bf8833106a20c426c8241035a183a00bc4950046000400980050d26289402a8249047e11ec33785090ec2174c39881d3000e0ffc47584c70d460d5a003c801000d004e0118a750032004c08088fb018206cc002804f071e005c015813f02d6041c00a4013804629d400c86130492))) (q (ReplayFast.packedGroup 6 0x14408d8795120e20e43fa827a8013002407d8a7903be00620fcc6930ebe1cc20efc55b0d261cf428482d508e9055e2ad838307820a341e68838801303ec53c80190492002400c8a7901f601640ab8233081a0f9c1f782ad06721cf40fc85ff0562142445f81bb017a077a119c7d9003209242068a7901f601641f383390d261cf428484950eca093445782b7067229e40bf84c70466105c3c88562856f17643cd81350eb61acc41783cf147e191a0abca79049203ec00c840d07ce0e5c1c182630b92046c31381570c7d002608d82cd10721cf428484c70a8a241c02c8a01135a1a4c179839300120ccc2ba85770af21e840a287dd0d8a2b244eb899b0c4509ee0ab826283cf1254284879b026a1d6c359882f079e191c276898a82af02643e4401982ae03ec53c841300321e541b8805880331f6400c8a79049203ec0ab8a8714f6104c267811b0416016c266857304b61d540f3420b892a26b4301884f0496080c47884770b4215d410580810a1623a4334866b09da283417589890c5e0c8212dc5450a0e09ea101c9ad0c06213c26e85a0803329e413881570032103c07d8a7900b20dc43ca41ef981a382c7068e0301aa071449e8c93088100661248157150e03ec53c81ef00321f620f7c7d90492055c5438495081e29ec07d8a7906720f9c0ed8059055a0fbc13984cd0ae607bc28585450eaa070c3b881e901c60df447d82a9056206ea0f7c157067229e407d8059081e0f9c1f782ad0405006624a88f503de156c00c825b00be11dc2ba820b0c5618dc319841107f107be02d806303dd09ce53d840f06e20f9c1f782ad072e076c19c84950496080c139850b049629ec19c8495135e1d6c1cc87f705a216dc09a834106362be43d081310cf20e4c0e1800301c6095c154427390561acc3de892d056210b43fb807d0682105c267894d1269080e53d81db037a07a40d5c1bb05ba080a0abc0fb14f21a2c0ab876b0e61055e15b8157135a17244f8415782ae03ec15b8a250b9229e4345876b04e6092c0d5416991d61e0a0abc0fb056e28942e48249135a3a3c2248dc31a4e36bc67d8c0d046229e422b80b9057614440ab81710d1e109c52d88ff0696329c3458e7f00b2241c1b3816f028a1dac13987e91c061aa424682f103c6324c757840314922a9400d8e0b1c7e05a2160c4e30dc61b5215fca7d11ca12ba15bc0fb14f21a2c3dc8a7901f61dac3458249092a10344d68299144a13b40e980810fb10abe05e8059067210341f383eb060606ea156c3eb07fa0f9a0abc0fb14f209240a5415194f61a44127815702a209440de80c10a9506ae51285c90d16241c261832108ee1f64321414b8ed608d40d58a010cfa08d43b5868b0fb217340c7824b0b6e04d44748af911c21e843cd86790726082c334862d0c6a19ac27f88b5056e052a0d5c0150236172419987b110f20e4c23b820b0c5a13fc45a8174804f1d5453e84d311ca06ac50180270b310936418824b072620fa0b4c24d1042385c1868168853f11dc11040698d1628940348730846b1a2c3dc41d59d521bfa0e0c573099a165c3b882cb055a070a0c7c4590eaa0bdc0c781c280b329f4269805882e70e5c10e412394fa08ec09182350b8e170c1cb895081f703ec124810c826f39fc0ea412394fa134c472861701a6170c27484610f3220e207dc12314f203ec12488cd128a28c416985c90d0a1d7c3f385f70fb229f447284d3049626b439e831082471f6453c80fb04923034000817104621a3c09182af1c060b6475783671d1e39fc05a8e170892370c6d782bf0246092407d8a7900020b6475783671d1e39fc09b80bd061205cc47582d682e71d9424a8a79135a0e0c39e85a1053e07042d688a300e60e5c38c8400826f00044d682f302ba380c606823102e21a3c05a8ca71c2e11246e18daf040a131422581fb0a220c040b988ff1c7e04da15fcd25057614441808a5b11fe38fc09b42af99ca18520b9c85719ca2a32091ca7901f626b4166873d09a6239415787d50e920c4c1b0846714421f8c16f82f30726048c0b942af81f6092453c873d09a60b342dd88e5135a0b7c14f41238332048c48682a083830b641f181c0853f1cf428482f30d2e1f142db40fb853e29e453a80fb05a6148c53e42a78b921b4c24a88b70ac22724458429f81f60e9c196839910760a5e53e81c509aa01aa07dcd27049211246e18daf181a08c414b8e031d5e3394054829d053e082422582bb14b6144447f830101f6043214fc29714fa339414e8c0d046202a47578e031cfe349c12484491b8629e46d78cfb08ae02e415d851106020b642138a5b05e20904552801b1c16093410d812b053e182207dc0fb06ce3a3c73f84491c2e38fc09b429f9c2e0c34385429d981a33bc12a867d02e10a5e1248eaf052e013c0864297849229e414d829d0c11013e6938c0d0462071464982170d1e2a1c3bc8c210092112c52d82d91d1e3394027836714f211246e18d271b5e303411881c51926085c34780b50576144447f834b1cfe115c4418296853b29ec0e287a514262394269833903d601ac03e87d9142a20241c085b310620a743fd84b70eaa1484294869903861dc42b5429d8f4a284c2d385ad0bbe05e214dceaf05b20d9c74784491b86349c6d78c0d0462071464982170d1e02d415d85110ab2296c47f834b14f2) (q (ReplayFast.packedGroup 6 0xe443af842f010626b402185c90ebe143438f80710caa037c19b4043944212a413f826080331a143af838300860cb41f8801914ea0e9c25f839880870984284842f0b9226b423b848d0dca1b7c190806f0c9e05243ab8542807700ec0868248807f0bcc3d4403b94f2009c39e80090492016416689ad00762754284811b028a20e426383930a8900ee53c80270002016474782490012013c20988611c2e08e400783a5068601ec04f88950bfe0c2405b803b03ee08b417c803f04ea2b4201fc2d7008600fc078409f921a26b41b384491b86303411881710d1e02d473f8daf18421b342258e3f03f6144404f873d049a0bcc26988e50f9e288418887e30c01027e53e8e03061a0c042b887231d5e34940a1813280f714240134059804e29e412483830012013c39e824313be142403d824300b20ce4395820704e2104c39e88950bfe1ef413a87d915a21d740c083411072131c3df407b8eca125416689ad0236153403d8394809f013c304804f004e29e40ab82d8809f013c0138a790d0a00243af809f0b9226b40688a3d13ba275451d877d03ba25bc37286df075503461248a79004e000404f804f0ebe053475785710892370c6d78cfb181a08c453c84570172009c00081710d1e109c0fd85110706329c00487230bca34946498a5b080623fc1a589ad0b920d9c74784491b8639fc6d7826d0f1238fc37b88450215027e0138a79009e0924342873d00120ce421282d9081a277c4ee89d512c2027c3918052813f0ce4004840d14f2009c39e804f04921a142128961022e0b644ee89df0ebe0a141e083830f5e1d2441c816503ce05a4351405387821d7c342873d0f5e1a943a4875d07a6079c3de8a1901b6027a027c509004f002453c804f004e014c4e589e113ba028453d87f100b102862d6888502121a0c58184b680a729e4138805304920432029c0271232092402987d90012013c4ee8a79004e104c4f089cb031e082a029c0270012125453c804f00b227844e580530a16028420983e707de0ab419c891914f6076c02d8063099a15cc399875503861dc40f480e306fa06ec47d82b10551028613987d880a7104c1f383ef055a0ce453d81db037a07a40d5402794f2009c11a804e804f1f6412480d114ea11ec53c874f020a009c004804f13aa278453d811b0cfa02f4184808701420a541258803135a05543a789d513ba27844ef89cb024a05e43948053091a129c30285e310521634263815b09cd0346004804f004e034453c4125844a0fc453e84d3025104163ec800914f6009c53c804f02d227744f089cb0b42034453a874f0b0a16bc3d0840481a329ec0b489e1139613f43aa81cd038e11644ea85a10b6e00f419c807d07760aba013c86b14f209c43ec8a790012013c4e589e113aa29ec097837f1c2e277c6938daf08ae30341188cfb01720aec4ee819311ca23a457c88e1049229f47018e3f1b860c3428883010a3604942ba848b020a009c127825101a207c406088f90a96172c190815f0ed61b62082ceaf1cfe13c46728104824b385c0c988e514fa0c347018d271b5e29e422b8c0d046233ec05c82bb0012013c4e589e113aa04bc1bf82491b861444180824b1c7e2be47578779184227744ef8179024a39fc04786251926085c024868f154a340c2138db700360d8c36b822f0aaa382c4108e1f048e0ce43ad8696820b39fc53e830d1b86380c70b8779184229e422b8cfb009e349c6d78c0d046202a412a8427154a296c6db801b11fe155443e88211d06039c0ce819b0446152406a893d020a052a0cdce830aa2073c0ea419394f2002402789cb13c22754097819308ee0f0a0c9ca790012013c4e589e113aa04bc4ee89df02f204940b284710785049619683a7004e08641cc89af024905960bc87af07a605d42d389791109034624980d082bf06dc3408149094d009e0978a7b07e229f410784d311ca1e7c0af8619004e05e40e1877103a1057e53e88e509a6142c58782f700f214ea097c6390ee20aca07dc4cd0335023e2da81790f4204ba041c4991199013e0278a7904e1013e027876b010629e41698a7d09a60cb43f5828f09fa1d54466824907c21f645188397135a0a9a041cc0d0462013c67280a91a4e29ec3f5817109e636bc30a8a5b01ae29e4147829d154a36dc36b85190106182419c828a810739fc71f8daf010609247478dc306ce1124757810a809f013c169832d074e0a5c1cc404f811e36bc606823101f605c434780b5098a112c0fd8d2714b6035c73f8eaf1c7e385c16c8e8f06ce057c1248dc3009e112447f8a7d1c060d2c186819282bf0b646d78c0d046203ec0b8868f016a131422581fb1a4e296c06b8e7f1d5e1de46108e3f14f233ec55284571b6e1b5c28c873909e204ac4108555134a24f4672810481f729ec07d872d018603041c5823881f729e427584491d5e03ec53e815f0492013a0afc29b049103ee6938daf181a08c4610877900461a3c05a82bb19ca185452d80d7053a39fc71f8a7b14f2385c16c830d04923a3c6e1836711fe0d2c28d84f10a6603ec396800f05260a1a07dc3671d1e385c73f8779184236bc67d8aa508ae36dc00d855503de20840af40518fbe11943738c9302c9002653c800904e1006623d873d048a0fc41cb8a7d09a623942c481e50f1d002607d8a79003209240048a0100b2) (ReplayFast.packedGroup 6 0x38fc693800714fe36bc606823119f6115c34580b905761444180851b007a001c53f868b14f609c4002824f02a20cc440d806903821f64101403d82e21b34347844b154a296c3bd801b0cfe21f40778e8f064a01a415281c10fb20e6412584ed06ea020201dc24911d629ec3c18495135a001c53f8a0105ae137417b87fd0fb21acc4128319106227241c987b704b5009e53d824f02a209dc396401d849e179a00cc00514f6001c53f8271135a0064127801d0a16030c06086a30bce002200ec27114f6076c02b877918420014224800714fe349c6d78c0d04621cb412481bd05ee06fc65381710d9a370c0f481cd19ca0814347805109e618546db801b0a22296c36b85190aaa1ce43458eaf092a26b470b8a7f14020d9c71f801d1d1e03bc43e84d3078a286c13783f708e2183c3c281990a9a04b200ec271074e2804192841d02320e642b183b502fe136404981ad003a06944028067060e1ef412f402594fa1e1438140238b5a01cc200401984e200141d38a7b049e1dac4d6800714fe1254011850b017a030c060881b0d46186c2a5846301fa006400487d905a2172c1cc864f04f20ddc1b982a3004a13b41a481b5040204f2011c495000e29fc3458a0104920bdc22c835f0fb2080a00cc68b0fd628043788691031e1ee44d78a25028a05e2004c5c9144a089400487e8800b00140868248800b001402b8779184238fc73f8d27000e29fc6d78c0d04623abc0118e8f06ce241c1248dc308920064285804f194e05c426282050d1e112c05a81fb14b6144447f834b01ee33940284019849211246e180231d5e001402b8779184238fc69380071b5e3034118872d194e05c42628ce5040a1a3c22584f300a2296c00c4023800e29fc01180070f2a29fa011c907000a015c53d8027092a001c53f8a010076142c06180c1004615cc07d87550e961d4c0e1877101c60df447d8a0d007a089a011c271004e09242248dc31b5e303411880050076008c0b8868f016a015c262844b03f614446938a5b11fe0d2c65382050a1626b424a841d184238fc003824b00b209241258daf1b8623fc4d683671d5e385c3bc8e7f1a4e30343aa8ce500a236dc00d87390aaa13c441080e1014a084c04b843f1d4e031c741887d09a623943ec831080b3070c02c87d900fa1a5c20383790aea038c1514059849615f41c980e30fb2020201eca45110900ee12489ad06ce001402b84950892370c7578e170ef2308471f8e7f1a4e001c53f8daf181a08c439682f7194e05c42628ce5040a1a3c22584f300a2296c2888db7003623fc28c85550e72086c41080e1014a084c04b843f1d4e031c741887d09a607ac1e2825b0ae61f64427402394f61dcc1df87f7073204c42c840199b6e006428888ff0a310016275800714fe241c53d876b1d5e349c6d78457181a08c467d80b90576001c53f868b004e38fc50082491b8611242888023017a0c2433e82f702e21f6467287b908b21a3c14e8615000a2a9447f8147003200ec047807d06ea0de43794023800e29fc3458a0106be349c6d78457181a08c467d80b90576001c53f80270492370c22485110ed63abc70b868b1c7e39fc0118007144a29fa011c05914fe1a2c31c84290ef230846938daf08ae30341188cfb01720aec6e184490a222804011868f084e296c47f834b007a074c31c8495077e1f6403e808f0b6e11dc11088e911c218ec335863510521b640ad8680807b00f400c847704422a9432e828080b305c4262868f0896001455288ff1b6e006c0a3873906ce26b42aa84f1104203840528213012e10fc75380c71d0621f40f587d90b5100ee0b485a0804f001c53f87950492043412484491b8600ec02b877918423abc4868e3f1a4e29ec0038daf181a08c4013850b10da013c6538171086e0814347844b016a07ec52d851111fe0d2c00c8ce500a1009e124803b000e015c24a8a7f14021a2c0c78026809f11246e180570ef2308471f800714fe28046938daf181a08c43b980230eaa1a3c67280fb053a13cc30a851114b623fc1a5801900a20834649847b0b5e26743e587750e520882021c063001100ee0038a7f0d16243453d803b0a1602f406180c110da0b84512876b036626b43be85c902b623c436f896f023e0bbc0ac86a28077001c53f82490d16280417b8459092a009e3ec8202803339fc747836701ed00263458288800f00ec0038a79004e0024027801901a6010c4e58b2d13ba0164207821d0b0629f202cc5bf03e9010e53c8009004e001c01d804f00320a1c069401980021a1402189cb147a277c4ee89d500321fd410e8a7c8087251c0218a7c809f0cb401d404382e60f8201dca79004e001c004803b14f2001c2d68009121a0ce44bd85bf110a0644190403b84fa1a1401d89dd014100ee342823907be28c4370842e800f29e401380090076010c027806f0b46001c01d800914f2009c39e8043009e01bc1f8805880df1424013405994fa0afc26988e51441013e01d894514f20024013803b00860b4c53e821111ca134c196873d0ebe048c2468477144214ec38f808d0b9226b432c4043865a1cf400086850086272c51e89df13ba275400c82c914fa083c03c84d311ca08441ea85890f3214ec29e85990bb205d438980dc8087000419686850e7a0b4c4a288cd05b20f8453e8a31072e134c472821108b6)))) (q (q (ReplayFast.packedGroup 6 0x24341b5836f1032165c03482a280df018c38140279d1e208c3288a25120e0d9c70b8a75192638fc12486c910fe06bc6e18c2119f602a4104844904ce03641e4864b14b6001444182f10e0e006451a8e1f01762084013822b0076126c73f85fd02ed01a647d861080af0ea41d082bd070e015a033c06314fa17cc0e28a7480c7005c03180b3114a04fc0c5856280c702cc18287d90efe00ac53f8069144a23ec45b860280772504070803a80b3208451a8058804b0e0c012403b805e00ec0b540578936040c02b40599c3e126c115802280af03a402b402394ce14dc0118213012e0d9c0174057804600bc08340538f6e1b72000c001047d014634a80aa807b00f434a404f8cfe02ec7158e2d058a387c46c8995075e28d2025c689138101263b58597116e1a3453b4043811a15ba01fc05b008500f63a384730f8100ee753809c805f3a9c21e402d9d5e0242011ceaf0149006e1a580be80330c0405f400d9492112a003c02314f100160f08100800309240868a7904e200143468a790032001c0248a7d000a1a3453c82490032000401d8007005e00f46d78dc3181a08c40b8887511fe1cf412c800d1b6e006c2aa84490d1e02d401681fb01ae0d2c39c85ad159625ec1878e7f043638fc410803f1d5e04aa024ca13043900fe31383390dea221201ec5ad07061cf450080e506b6046c52b402f8492001401d8019000e29e400081f3001a006c6d78c0d046205c443a84490d1e02d401681fb01ae370c47f834b0e7236dc376868d0ebe18745188e1705be29f47018e0b1c3e07e418782df14fa0c3470b802f1d5e04da017c68d0ebe187419c842106bd001e002803b0bf6385c1248c0d14f200640008171000a00ec118868f0ab2143c0178e0105e229f44d6875f0b922394269803f06ca19fc0038e8f0892370c6d780b503f6144447f834b007a0d9c0e28e3f001a006c757810e807f29e400c873d024d001e12484491b8636bc606823114f2006400081710d1e02d42ac81fb0a22001401d850f11fe0d2c70b802f1c020bc405f8a7d11ca115c67d803d194e1cf43468367038a284c71f8c93001a11641c88ce5080636dc00d85551c163abc4108e1f04561ad4692803f01d2001c75380e71d060fd42db87d8807f126c04d82c501aa26540fe4039832e06542b1402f805e3a3c70b82490892370c6d78c0d046229e400c800102e21a3c05a855903f61444002803b0a1e23fc1a5830d0a36172401e873d0d1a0d9c01c80050076065c0ca85628073349471f8ce519de2a946db801b0aaa20841158eaf02161a8473f84d314260c3c23e8a31124e247c190402f9c2e09242248dc31b5e30341188a79003200040b8868f016a15640fd8511000a00ec28788ff06960c3428d803d0e7a1a3420682e91cfe189c19c83e5072e339401c8cef0d6a34945528db70036155410d8e3f10423abc35088e509a6127c284806b144200bc1cc403d8076092400c8a7902361424002873d007e11a44ea89cb009600f201fc03b000a0f6c01f8048809700143468a7900321cf44d682cd028a20e4263860e809329e41248019000a1a3439e83dd0a121b6c12689d513ba277c029403f807600140ca81970ac500ee53f8a790032000401d805d0f2a26b40fc8765092a01cc1cd803f0e7a0c9437a804a807f241c004403b8fb20064284803b049226b453c80190e7a001434682f30cea093441786970f6e15d40b385d8807b1f6400c8509083a29e400c8249135a1cf41798765092a093434b80810aea13b404a8988807729e400c800100761c8c2a3403b8b921d7c4d6881e807313343c5401994f6001400c8195032e158a013c82104563abc01381c91d1e17cc73f401994f6001400c81890316158a00cc24914f21f6453f89ad0ed6006200ece17061a19fa003c43f01150016002800714fe007453c8a7d13fe23943d2837b09a608441e08750803b001c53f8005009e00744838a2514f21cf42a38a3d0782172400a838303ba1edc31f831302cd00761248005003a0c2401e8a79000e29fc1e0838314021a7408b87b900760c2420e879714da0ae401c403b8f8626b42d882630982026415c81750e9206643db815302f100e63de89ad033205e43ec8152803b00140038a7f0a1229e41e08383003a239416f81610f0a015c01f401d807a385c18682491b8636bc60682310076324c10b868f016a30843bc8049089607ec22485111c060c0428d800514f2000465382f3120238fc0038a7f120e28942a385c9135a15c43918d2514b60bc433f88210456339400e801b10fa00e4111854901aa03ac37b80510d51015e0ba8749034501462c78290809f27ec4cd8322807b00140038a7f02ae29e201dc00514f214243a18259133a11ec1798037049a1e8409a87d880733abc0794005800a29e200ecc0d0039009e1b380ee803b1de40284005800a001c4838a7e80331a2c3be86e50dbe1cc42cb824b144a0a6424a85a9007211dc2ba84a711f2155c335864c800b00140868248800b385c00283671c7e349c53d80071b5e30341188449003223944758a7d1c060c343c18c210ef23abc1248dc304e226b424a803d004e329c0b886cd040a1a3c22580b503f6296c28882f10602090433f803b0186030400e8e8f01de21f400d8ce500a100f61388005074e370c7578c2114fa0c347018e1706ce) (q (ReplayFast.packedGroup 6 0x29ec342875f0672103433384b907961cfc057872480370d3c2ca826b0d3500662ec817f0132158c24c80290b92136c327884f0dd219b42cd400d9d1e0d9c006400f8002029c128824f061229f447288dd0076104c00785fb00821f4c017856300721e8c03b81ad019e0334486838f0f4a1a6c0cf80328023001453d80150ebe1772003c00314fa001c0108027000a29ec2ec800514f6217401e40078e06000e4d6800514f6006442e8001034200ac3b284950a12000c3ec873d04e2001c03288310f420f3c01186b3007e02b4263802d047e27dc4cf8134800f00540028a7b00021d9424a801b0e7a21740038527072616b403986bc800f00540028a7b000206843b284950a12006c39e885d1312001c0028a7b10ba1cf426680a30351001e003817880071f64000800514f6006442e827100b6017c001848d002206842848765007a0a7c2ba848913da18ac47d804d02a602b406580c90f7a050418580f904ad0066000800514f60054022875f0d0a26b42e481a1092a19bc10f864f009223ec02688f9015a00641a287d900861b743db882f02a6107c12587930736198c2108a1d006a1002021c00514f600543af85c9092a193c337804b09ca010c4274049800a29ec00a848f043e125413487b702f50116000800f0c19010600781210001004602d8010807f0014352403d8fe600160028000802f339453c8015194e06c2006c017001900960128a7e8077005c0ec400f802e003a01cc017074900be00b849c805b1efc53f4029802e00a2015c35314fd009e42d8a7e8043216453f401b940229fa00cc517018a29ea00bc2490236005c00c89df0036005c53d869d02fe1a9453c401b8ac6060453c87af14f620e200cc01714f61a7436d8a78802f29e40028000802b0004002801714f5004602f899d0055003642087070cfe28d44108e1f093608ac53380e9005a00bc044821280131f9c00e40058492002413880050166072c13285710032003453f80110ff200e453b861c8023002400282710ae2003453f80b3039609944d684950b92193c07a839b0022003453f800504e202cc0e58265001226b424a85710032172432786650cc603d41cd804d004e1f6413482530c3a25544198a1d145a21ec442401194fa173c48484cf0096176412e400d800a061413880b30396099400489ad092a1b842b880190b92193c1cd8187144a1e540a783a700761c2402084b5035a1d9a004c27100120e9c006801114fe0cb401c89130732251c53e802100d5004e53e8685135a172451787bb149e128400982c102a61b7c37282c7022a10d447688f3114e25fc505842304790046006868b016609c40e5824f04a211bc3ec8a2504ca17243f382830c0500360048005135a17241388571008a09c40048005030a043400a8e0114fa385c6538c2119262a6c2e480b3039609944d6803d0e8e15c41d38457007e0f141258e3f047e0034002827100120614086803f002a29f44d683a7049e0c943ec839904a2101c1bc801100d5003674787d90d2e05740be800d0b36339407e88430ac60d8c0bf85d91a4e140c12e8cfb0035011653f87f90072097402487d914ee17b40d3824b00a620ba004c005135a172413880b3039609940318609001229fc0228309047e244c3ec81a114fa127c50987a511ca093c128825d03ae1a14027824b0c060074228899f0f0e04ec20b817d109e05e440e82370541013e37187e70e4216545188630808b00144d685c904e202cc0e58265092a193c00a8a7d0f4a08fc0228271000a15c400c85c9002a29f405981cb04ca1b8c2688327062a1c240d4404584961f64027860280331a3438c8a5e802b001424a8571135a09c405981cb04ca01343ec8269090e299430180230f62198426f850900da140c2ca4009800a018c30489ad0b9209c405981cb04ca1a2c5128a01120e00543de800906120aac11f87d9034229f424f87a5010e1c843f4824b02fa1ba4228813a801300140318609135a28940a289071d1e0d9c73f85c904e202cc0e582651b86115c6538c21030a15c401f80090e8e00f4649837f0d5205f40288a9b001a01146d781fb1c7e144402c8a7d02de1c8c693850314b633ec47f88151106006412e40638d6a26b401f8059000a172413880b3039609944d684950c9e08fc01f824b14fa1e943ec804f0c21016631087d9080d013e34b84dd010a201a01dc06500ba1254451839b0e121cda011c495009a187c3ff401b88920bc46d78dc311fe329c00582bb0a22006c3a38a9b0c96013c44188210e0e08ac0118059146a38ac71682c51c3e23644ca8a430075016622484cb05e219fc02c403b807622b424d4057892a26b41148a65145500ee35388110a9100de7158e2d06ca234c0768736805711e401b40199b5e370c2248018804f063420987f10f46133c44240198e0e006200ec24b056a1924246894a8033385c423801b0032208400e80bb1c0228da010c00503090066278803a800b08fc672802b14fe1a2c22b80631c0229f400b8d271b5e009c71f83bf00c629f43d28daf002e02cc0b18ce5005629fc34584571406380469380671cfe01bc42a855d1c2e092403f8a751926370c364887f0e9a07fc0d78449184233ec3b881ed0152082406c83c90c96296c002888305e21c1c00c8a3509e2387c05d882100ae0e6419e85630042) (ReplayFast.packedGroup 4 0x54516872f15461cfc01b4009800e09443ec824f000629f4472800514f600244d687bb02a6002c03080d30b7e007c017400b8fb226b43dd8153000629f411d800b008206b434d400b8006001453d875f0025002624a800b000a29ec0018007001e1a1400a875f04a21f6411f8a7d11ca0034518861d135a06e40f185c9085e002420f899f10561edc2ec817f00620e2c1cc400d8016001453d8003000e003c34280150ebe1f641848a7d11ca26b40dc85c90bda193c00680150b92001453d86850ebe29f437784db0fce1b7421087b7121a0152006c00d00ba019430e82e70736198c50e8a2d09da1cdc151873f0f7a060a006c015135a001453d80030ebe172432781e300021f6411f8a7d11ca092c00e884f1056267c33687bd0b360b0c01485628017000c7008e170892370c0028d25000e08fc6d7800f08ae00546538cfb00160aec28884cb14f61a143af8e3f14fa00440f986c10c3a324c51881af19ca005c29f864b084e0d8c441800d0672199c10e40118006001c11f800f14fa239424a87d9002200644d9800514f61a142e48a2d085e1ecc20f809901fd00663ec800314fa001453d801500021d7c34280110bca26b400c81130a9e0474088800514f61a143af800314fa0f3c0a9882b0cc205e441984d10036000c53e84d1000a))) (q (ReplayFast.packedGroup 3 0x1d9424a839b10560854125400b800a29ec342800514f61cf40028a7b000e005410f89ad0eca12540018a7d0016000c53e800514f623c447c800d001e01040d683ac801f19bc00a800514f61d944d684950b92193c0018a7d097a22ac37086df0d2e20ac33587b7141617e42ec400d802a15c2005c05700e612f2004c32d093d001e0038a75000a29ec39d86850a1201d2003c001000629f40028a7b002a239411f87d9001238ac71688d90ebe001c1b281770496123437489ad0b9206e4167882b02fa17b43db859b0dba03e432f4007800a001c0018a7d0012114c0078a7b0d0a1d7c1d9861d092a01742ea800514f6) (q (ReplayFast.packedGroup 2 0x1d9424a800314fa00041cd800d06860d1400480b1021a087c02b8a130f4a137440088fb0ac60e3c0bf800f0f6e20ac125844f0cdd003e0028a7b002a087c000800f0bb2270c0208047019e04e2006c00704a2093c017800f0f6e0032007c015000a29ec24a83b702da010c36e400d800e002c002801514f6) (ReplayFast.packedGroup 1 0xa7904921f640028a7b0002217401e8001000a29ec2f68003004900064d6800b082e00540028a7b000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4a00400a00000808000a000000004000800088408000010040000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4a00400a00000808000a000000004000800088408000010040000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4a00400a00000808000a000000004000800088408000010040000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [42, 52, 75, 82, 87, 91, 107, 122, 157, 159, 175, 183, 205, 207, 218, 229, 231, 234] 0x4a00400a00000808000a000000004000800088408000010040000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j13.mp hpred)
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
  · change Q7.OrbitH7.ext p d 37 ≠ false
    have hv : Q7.OrbitH7.ext p d 37 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 36) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j17.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j14.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 45 ≠ false
    have hv : Q7.OrbitH7.ext p d 45 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 53 ≠ false
    have hv : Q7.OrbitH7.ext p d 53 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 61 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j16.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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

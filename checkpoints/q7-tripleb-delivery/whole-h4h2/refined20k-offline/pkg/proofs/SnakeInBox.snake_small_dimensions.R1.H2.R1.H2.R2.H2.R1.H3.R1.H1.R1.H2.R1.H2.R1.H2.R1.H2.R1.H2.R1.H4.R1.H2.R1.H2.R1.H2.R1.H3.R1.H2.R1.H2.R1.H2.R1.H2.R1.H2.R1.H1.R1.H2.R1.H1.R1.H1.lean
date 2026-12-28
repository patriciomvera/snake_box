import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1e2344678c9)) (.fork (leaf 0x1d61bc3582b) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x7)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x15ceb2294)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1f63b4758ab)) (.fork (leaf 0x19623445883) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0xc0d7a2f2)) (leaf 0x1ea2e45a8a5)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1fa3746a89d)) (.fork (leaf 0xfa1d439855) (leaf 0x10e615428))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x2023f44087d)) (.fork (leaf 0x1da2b45282d) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1722844c889) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xdd5b324a)) (leaf 0x17e2ec5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xde19c2782f) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1722c454889) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1de3ac738af)) (.fork (leaf 0x340580a012223846010) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0x122814)) (leaf 0x1f22e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x102a03) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x109151) (leaf 0x1ea3cc6a8d3)) (leaf 0x1822c457891))) (.fork (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1be2fc5089f) (leaf 0x14d693524))) (.fork (.fork (leaf 0xde1a433847) (leaf 0x129822)) (leaf 0x1ce35c678c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(forced h 2 0 (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 117 [118, 125, 85] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(prev h 4 6 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 12 7 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(bitC h 39 0 4 (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ba3646a8d3)) (.fork (leaf 0xfa1b42682d) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x18620c21803)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x19e2bc4888f) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xc7d8830e)) (leaf 0x16e2cc53837)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1da3a4728c5)) (.fork (leaf 0xee1cc33857) (leaf 0x11462126a))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x1de39c578a7)) (.fork (leaf 0x15e29c4782f) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1ba2844e88d) (leaf 0x148689510))) (.fork (.fork (leaf 0xea1a432863) (leaf 0xe35bf24e)) (leaf 0x1a631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1021c437831) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x20230440841)) (.fork (leaf 0x1d62ec578ab) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x16a2744a815) (leaf 0x13d673282))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x124818)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x20220430841) (leaf 0x12263d272))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xb7d68236)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x7a0ec1981b) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x14227c4e891) (leaf 0x148860))) (.fork (.fork (leaf 0xd219c32829) (leaf 0x12b8a6)) (leaf 0x1a233c6588f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 106 [105, 108, 110] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(prev h 6 6 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 58] (by decide)),(inc h 14 5 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(pinD h 11 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(inc h 2 2 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 13] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xfa1b43582d) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x610a212422843084)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1f63ac6586b)) (.fork (leaf 0x13a2344580d) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0xc4581300)) (leaf 0x17e2e45b8a7)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x2023846f8d9)) (.fork (leaf 0x108175) (leaf 0x11161b268))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x17e2dc4f897)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1762744d893) (leaf 0x145e84286))) (.fork (.fork (leaf 0xe619431823) (leaf 0xe05b924c)) (leaf 0x2023045f8b1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1ee3646b857)) (.fork (leaf 0x2dc3b83f0700de1a83304e) (leaf 0x106605262))) (.fork (.fork (leaf 0xae12423843) (leaf 0xde19c17827)) (.fork (leaf 0x15e2b45582b) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1aa2644a893) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x123816)) (leaf 0x1722d44c839)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1ee39c63867)) (.fork (leaf 0x1021fc3783f) (leaf 0x11e635270))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x11a804)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x2023e4748d9)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xde19c23827) (leaf 0x12a8a4)) (leaf 0x1d232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 70 [69, 78, 6] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(prev h 5 6 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(bitC h 57 0 3 (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 13 6 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 39, 119] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 19] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1aa34c4a855)) (.fork (leaf 0xfe1bc35867) (leaf 0x130830))) (.fork (.fork (leaf 0xc611c21803) (leaf 0xda1341680d)) (.fork (leaf 0x1111a7) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x16224447889) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xcbd9031e)) (leaf 0x3d85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1da39452865)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x1622bc568a9) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1f23dc738d7)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x14b68f28a))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0xe5dc4250)) (leaf 0x19e324638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1c23646a899)) (.fork (leaf 0x1e61dc39833) (leaf 0x10c611266))) (.fork (.fork (leaf 0xd216424809) (leaf 0xb215c2a853)) (.fork (leaf 0x15a2ac4682d) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1ee3cc69873)) (.fork (leaf 0x16e27c4b817) (leaf 0x1428d4))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x12589a)) (leaf 0x17a2d45689d)))) (.fork (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1e23a4738a9)) (.fork (leaf 0x15224444809) (leaf 0x125e44274))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xbcd722e2)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1422744c821) (leaf 0x1596ab292))) (.fork (.fork (leaf 0x1d21a432829) (leaf 0xf3de0258)) (leaf 0x3b86f0cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(prev h 7 7 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 44 3 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(inc h 15 3 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 3 5 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 48 3 (by decide))⟩⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(inc h 19 3 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1e234467891)) (.fork (leaf 0xe21b43582d) (leaf 0x12e82c))) (.fork (.fork (leaf 0x10613d) (leaf 0x5b036)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1da3ac5586b)) (.fork (leaf 0x1962ac45883) (leaf 0x12be50278))) (.fork (.fork (leaf 0xee17c2b847) (leaf 0xc2d7e23c)) (leaf 0x3d05e0b816a2c84a034)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1be35c6789f)) (.fork (leaf 0x1ea1d432855) (leaf 0x110619268))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1be33c4f88f)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1f23d4798e5)) (.fork (leaf 0x13e2744d893) (leaf 0x144e82286))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xdf5b724c)) (leaf 0x17e2dc4f83f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1de1bc2782f) (leaf 0x1318b2))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x14227c1081f)) (.fork (leaf 0x15e2b4558a3) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1de3ac678af)) (.fork (leaf 0x1a626c49883) (leaf 0x1408d0))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xd1d9c244)) (leaf 0x1822e45a839)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1d239c638a7)) (.fork (leaf 0x1021f42e83d) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xb615429843) (leaf 0xb1d5c2b6)) (leaf 0x1e22c457831))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x112a23)) (.fork (leaf 0x17e27c4d81f) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0xea5cd252)) (leaf 0x1b232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(bitC h 29 0 2 (by decide)),(filled h 26 (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 59] (by decide)),(inc h 5 3 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 13 4 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 9 5 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(prev h 0 4 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(inc h 16 5 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ba354698c5)) (.fork (leaf 0xe21bc3582f) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x19222424809)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1da3ac728ad)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x133e604be))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xc9d8c240)) (leaf 0x16e29c4b837)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1d239452865)) (.fork (leaf 0xfe1dc33837) (leaf 0x11562326a))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1de3ac578ab)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1ea3545a875)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x14968b514))) (.fork (.fork (leaf 0xea1a432825) (leaf 0xe45c124e)) (leaf 0x1ca324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282501a01c03005409004) (leaf 0x1c23646b899)) (.fork (leaf 0x1e61d439863) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xa212422809) (leaf 0xbe15c27847)) (.fork (leaf 0x1d62ec5588b) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1f63dc798d3)) (.fork (leaf 0x16e27c4b893) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xd8daa248)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1d239c728c9)) (.fork (leaf 0x14624c41803) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xb9d6c236)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x2023f4768dd)) (.fork (leaf 0x1822844f891) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x1d21c434865) (leaf 0xf1ddc256)) (leaf 0x19e32c6384f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 7 3 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(inc h 14 7 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 26, 74] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 11 5 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(inc h 2 6 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 13] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(inc h 18 6 (by decide))⟩,(up h 103 [101, 99, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1e635469893)) (.fork (leaf 0xfa1b43284d) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x15e2a4538a3) (leaf 0x160eba572)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x10f18d) (leaf 0x13065927a))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xc658523e)) (leaf 0x1722dc53837)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x2023846c8a1)) (.fork (leaf 0xf21dc33857) (leaf 0x1358ba))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x17a2d4568a5)) (.fork (leaf 0x17e2c45782f) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x17627c4d81b) (leaf 0x144858))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x12781e)) (leaf 0x3045f0bc1702c050040))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1ae31c4b857)) (.fork (leaf 0x10a16f) (leaf 0x132834))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1622b41882d)) (.fork (leaf 0x1d62b45588b) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x2023c4768b1)) (.fork (leaf 0x16a2744c895) (leaf 0x13be70280))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xd55a3246)) (leaf 0x17e2ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x2022043e879) (leaf 0x139842))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xb5d64234)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0xee5d5254)) (leaf 0x3a06c0d019231862048))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 6 3 (by decide))⟩,(up h 91 [92, 83, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 14 0 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 10 5 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 1 5 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 17 6 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x1ba35462855)) (.fork (leaf 0xfe1bc3582f) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xca12422843) (leaf 0x13e25c0f817)) (.fork (leaf 0x1d22a453889) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1e23bc738af)) (.fork (leaf 0x1a224446889) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xcdd94242)) (leaf 0x3d85f0b816e2c853096)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1021e43a859) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x1de39c678c7)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1be2844f897) (leaf 0x14c691520))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0xe75c7250)) (leaf 0x1ce35c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1f23646a899)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x10d613424))) (.fork (.fork (leaf 0xda17426845) (leaf 0x20238440861)) (.fork (leaf 0x1622b44682d) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1f63cc59873)) (.fork (leaf 0x1b22644b889) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0xdc5b124a)) (leaf 0x1822fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1f23a473869)) (.fork (leaf 0x1922a444809) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xee1642b853) (leaf 0x11d88a)) (leaf 0x1722d4598a5))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x2023f470881)) (.fork (leaf 0x14e29451883) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x107169) (leaf 0xf5de4258)) (leaf 0x378680cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(inc h 8 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 15 6 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(inc h 12 5 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 90 [89, 92, 82] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(bitC h 51 0 3 (by decide)),(inc h 19 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1c234467891)) (.fork (leaf 0xe21b435865) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x5602c)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x15d6b3564)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1da3ac658ab)) (.fork (leaf 0x15623c45883) (leaf 0x13c848))) (.fork (.fork (leaf 0x1ae1dc2b853) (leaf 0x11e80c)) (leaf 0x3d05e0b51642904a034)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1c237c6b89f)) (.fork (leaf 0xf21d432855) (leaf 0x1348b8))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1da2b44682d) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1b22e44c889) (leaf 0x1438d6))) (.fork (.fork (leaf 0xce19431843) (leaf 0x12681c)) (leaf 0x17e2dc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1de1bc3382f) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xca15424845) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1d22e454889) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x16625c49883) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xd0d9a244)) (leaf 0x1822e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1021f43a85d) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xae15429843) (leaf 0xb0d5a2b2)) (leaf 0x1e22c457891))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1be27c4d897) (leaf 0x1468dc))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0xe95cb252)) (leaf 0x19231c62889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 107] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 9 3 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(prev h 0 2 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(inc h 16 3 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1ea3646a8d3)) (.fork (leaf 0xe21bc35867) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1322240c809)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1e23b4758ad)) (.fork (leaf 0x19e27c4788b) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x120810)) (leaf 0x17e2dc53837)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1d2394628a5)) (.fork (leaf 0xee1cc2b837) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1622bc568ab)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1ba2f44e88d) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x1ca1d432863) (leaf 0xe3dc024e)) (leaf 0x388690ca18c31061842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1b235c6a899)) (.fork (leaf 0xee1d439863) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xa212423809) (leaf 0xda19426845)) (.fork (leaf 0x1d62bc5582b) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1f63d479873)) (.fork (leaf 0x16e27c4c897) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xd7da8248)) (leaf 0x1822f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1e23a4738e5)) (.fork (leaf 0x14622c41803) (leaf 0x12363f272))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xb8d6a236)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x110a1f)) (.fork (leaf 0x1c22844f89d) (leaf 0x155ea4290))) (.fork (.fork (leaf 0x1d21c434867) (leaf 0xf0dda256)) (leaf 0x1be33c658c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 106 [105, 108, 122] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 78 [70, 94, 110] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 114] (by decide)),(inc h 14 6 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 11 3 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(inc h 2 4 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 13, 93] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 47 3 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(inc h 18 4 (by decide))⟩,(up h 103 [101, 99, 111] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ae35469853)) (.fork (leaf 0x1da1b43584d) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x640a813024043084)) (.fork (leaf 0x16a2b452825) (leaf 0x1606b9296)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1d632c5586b)) (.fork (leaf 0x15a2744680d) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x11f80e)) (leaf 0x17e2e45b837)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x2023846e8d9)) (.fork (leaf 0xf21dc39857) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x14227c4e89b)) (.fork (leaf 0x1622bc5582f) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x17627c4d893) (leaf 0x146685286))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xe0dba24c)) (leaf 0x2023045c8a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1ae34c63857)) (.fork (leaf 0x10616f) (leaf 0x107607262))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1d62b4558a3) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x2023c4768e9)) (.fork (leaf 0x1aa2744a893) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xd45a1246)) (leaf 0x17e2f45d83b)))) (.fork (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0x1ce31c53867)) (.fork (leaf 0x2022043f87d) (leaf 0x11f637270))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xb4d62234)) (leaf 0x1101b1))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x2023e46c8b9)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x1478de))) (.fork (.fork (leaf 0x1ce1bc33827) (leaf 0xed5d3254)) (leaf 0x1d234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 50 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 91 [92, 95, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 87 [88, 85, 23] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 13 7 (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 10 3 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(inc h 1 3 (by decide))⟩,(bitC h 23 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 51 [55, 19, 115] (by decide)),(inc h 17 4 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1ba3646a855)) (.fork (leaf 0xde1ac3382f) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x13a2540e815)) (.fork (leaf 0x1622a453889) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1e23bc758e7)) (.fork (leaf 0x14224446889) (leaf 0x13666527e))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x121892)) (leaf 0x3d85f0b816e2c853036)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1021e43b839) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x1ea3946a8c5)) (leaf 0x1622bc56891))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x14227c4b88f) (leaf 0x14be9051e))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xe65c5388)) (leaf 0x1ae33c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1e61cc31833) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xda1742884d) (leaf 0xbe16c2b853)) (.fork (leaf 0x1da2f4588ad) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1f63cc698b3)) (.fork (leaf 0x1422644b889) (leaf 0x14167b284))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0xdbdb024a)) (leaf 0x17a2d44e83d)))) (.fork (.fork (.fork (.fork (leaf 0x105127) (leaf 0x1f23a4738c9)) (.fork (leaf 0x15226444809) (leaf 0x126e46274))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xbdd742e6)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1c22844e891) (leaf 0x159eac556))) (.fork (.fork (leaf 0x104169) (leaf 0xf4de2258)) (leaf 0x3b86f0d019e3284704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(pinD h 8 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 15 4 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(inc h 12 4 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 18 0 2 (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 3 7 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(prev h 48 4 (by decide))⟩⟩,⟨⟨(bitC h 51 0 1 (by decide)),(inc h 19 5 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1a233c48851)) (.fork (leaf 0xda1ac3282d) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x72064)) (.fork (leaf 0x16a2b4548a5) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1de3ac5586b)) (.fork (leaf 0x13a2444688b) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0xc357f2fc)) (leaf 0x2f05c0b51642904a034)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1fe37c6789f)) (.fork (leaf 0x2e83d03e0780ea1c82a034) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xde14427847) (leaf 0x1ba3544e895)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1f23d4798b5)) (.fork (leaf 0x17627c4e89b) (leaf 0x145683286))) (.fork (.fork (leaf 0xd619431823) (leaf 0xdfdb824c)) (leaf 0x17e2bc4f83f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x1b235c63897)) (.fork (leaf 0x2dc3b83f0700de1a82702e) (leaf 0x105e04262))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x15a29416825)) (.fork (leaf 0x15e2b45588b) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1de39c678af)) (.fork (leaf 0x13a2644a893) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xd259d338)) (leaf 0x1722d454839)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1d239c53867)) (.fork (leaf 0x1021fc3b86f) (leaf 0x1388c0))) (.fork (.fork (leaf 0xb615429813) (leaf 0xb2d5e2ba)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x2023e47b8b9)) (.fork (leaf 0x17e27c4b88f) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0xeb5cf252)) (leaf 0x1a232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(prev h 5 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(low h 58 [57, 60, 62, 42, 26, 122] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 13 5 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(low h 55 [56, 53, 63, 39, 23, 119] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(prev h 9 6 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(prev h 0 6 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(inc h 16 7 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1aa34c62895)) (.fork (leaf 0xe21bc3382f) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xc611421803) (leaf 0xba1340e80d)) (.fork (leaf 0x1ce2dc53827) (leaf 0x1646c1580)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1da3ac5686d)) (.fork (leaf 0x12223c46889) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xcad8e240)) (leaf 0x3d85f0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1da394628a5)) (.fork (leaf 0xee19c2b837) (leaf 0x13683c))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1f23dc798d7)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0x128820)) (leaf 0x1ca354648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x109115) (leaf 0x1f23646b899)) (.fork (leaf 0x1e61d439833) (leaf 0x133836))) (.fork (.fork (leaf 0xb214424809) (leaf 0xee19c2b847)) (.fork (leaf 0x1121ab) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1f63dc79873)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0xd9dac248)) (leaf 0x17a2ec5689d)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1d239c72869)) (.fork (leaf 0x18628c41803) (leaf 0x125643274))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xbbd702de)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0x760cc1581b) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1822844e899) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x1d21e434865) (leaf 0x12c828)) (leaf 0x19e32c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(prev h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 7 5 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 4 (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(bitC h 20 1 2 (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(inc h 11 7 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(prev h 3 3 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 13] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1e635c698c3)) (.fork (leaf 0xda1942682d) (leaf 0x12f82e))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x12620c09803)) (.fork (leaf 0x16e2bc548a7) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x15e27c4888f) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xc758723e)) (leaf 0x1ee2e45b837)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xfe1dc39857) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x17e2bc5582f) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1ba2744d88d) (leaf 0x147e88288))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xe2dbe24e)) (leaf 0x19631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1021c437869) (leaf 0x10960b264))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1d62bc558a3) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x2023c4748b1)) (.fork (leaf 0x1aa2d44c895) (leaf 0x141852))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xd5da4346)) (leaf 0x1f62fc5d83b)))) (.fork (.fork (.fork (.fork (leaf 0x102125) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x2022043c861) (leaf 0x12163b272))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xb6d66234)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xf21a433865) (leaf 0xeedd63aa)) (leaf 0x1d633c6588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 6 5 (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 87 [85, 95, 23] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 14 4 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 10 6 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 17 0 0 (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 1 7 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 25] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(prev h 17 7 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xfe1bc3384f) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xca13422843) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1722a452889) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1a228448889) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xced96242)) (leaf 0x1722dc5a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1021e42c839) (leaf 0x13783e))) (.fork (.fork (leaf 0x102151) (leaf 0x1de3ac678cb)) (leaf 0x1e22c4578a9))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x17e2844f88f) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0xe7dc8250)) (leaf 0x1ce33c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1b23544c859)) (.fork (leaf 0xf21d439855) (leaf 0x10de14426))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x2023c440871)) (.fork (leaf 0x1da2b45288d) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1722644a889) (leaf 0x14267d284))) (.fork (.fork (leaf 0x1021842e851) (leaf 0xdcdb224a)) (leaf 0x1822fc5789f)))) (.fork (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1d239c54869)) (.fork (leaf 0x13623445883) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0xbfd782ee)) (leaf 0x17a2e45a8a5))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x5)) (.fork (leaf 0x15629c51883) (leaf 0x14a864))) (.fork (.fork (leaf 0x1d61b435863) (leaf 0x12d8aa)) (leaf 0x3b86f0d019e3286308e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 8 6 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(bitC h 39 0 0 (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 15 7 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(inc h 12 6 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(prev h 4 4 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 117] (by decide)),(pinD h 20 1 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1a233c64851)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x87)) (.fork (leaf 0x16a2a4528a3) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1f63b47586b)) (.fork (leaf 0x13623c45883) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xc157b2f4)) (leaf 0x3d05e0b816a2904a034)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ba3544e85d)) (.fork (leaf 0xea1cc32855) (leaf 0x134838))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x2023fc4087f)) (.fork (leaf 0x1da2f45682d) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1b22844c889) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xdd5b3364)) (leaf 0x1fe2fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1de1bc3384f) (leaf 0x103e00260))) (.fork (.fork (leaf 0xca13424845) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1d22c454889) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x1de3ac7386f)) (.fork (leaf 0x1a625449883) (leaf 0x13866927e))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x122894)) (leaf 0x1722dc5a839)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x104a07) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x1ee3cc6b8d3)) (leaf 0x1822c457831))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x13e26c4b88f) (leaf 0x14685c))) (.fork (.fork (leaf 0xde1a433827) (leaf 0x1298a2)) (leaf 0x1ce33c63847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(prev h 4 7 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(prev h 12 7 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1b2354698c5)) (.fork (leaf 0x1da1b42682d) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x12222408809)) (.fork (leaf 0x16e2bc538a3) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1e23b4758e5)) (.fork (leaf 0x15e27c4788b) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xc8589310)) (leaf 0x16e2cc4b837)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1da3a4728a5)) (.fork (leaf 0xee1cc33837) (leaf 0x114621440))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x102131) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1ba2f45089d) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xea19431825) (leaf 0xe35bf37c)) (leaf 0x1a632c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1f23646b8d5)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xba15426845)) (.fork (leaf 0x1d62bc5588b) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1ee3d479873)) (.fork (leaf 0x13e2644b893) (leaf 0x13de74282))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x124898)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x12622c41803) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xb8569236)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1f63cc758bb)) (.fork (leaf 0x1822844f89d) (leaf 0x1488e0))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0xf05d9256)) (leaf 0x1be344678c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(prev h 6 7 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 0 (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 18] (by decide)),(prev h 14 5 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(inc h 2 3 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 18 3 (by decide))⟩,(up h 103 [104, 99, 111] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1ae35469893)) (.fork (leaf 0xda1ac2682d) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x2402803004003004)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1f63ac5586b)) (.fork (leaf 0x15a2744888d) (leaf 0x13d84a))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0xc4d82302)) (leaf 0x1ee2fc5c8b7)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x2023846f8d1)) (.fork (leaf 0xf21dc39867) (leaf 0x11161b434))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x1be35c4f897)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1762744d88b) (leaf 0x145e84506))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xe05b9370)) (leaf 0x2023045c8b1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1b235c4b857)) (.fork (leaf 0x10116f) (leaf 0x106e06262))) (.fork (.fork (leaf 0xce12423843) (leaf 0x620bc1682b)) (.fork (leaf 0x1762b4558a3) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1de33c5786f)) (.fork (leaf 0x16a2744a893) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x123896)) (leaf 0x1f22e45a839)))) (.fork (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1ee39c53867)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xb4561234)) (leaf 0x3603c0600b11582a048030))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0x2023e4748b9)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x14785e))) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0xecdd2254)) (leaf 0x1b234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(prev h 5 7 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(prev h 13 6 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(bitC h 54 0 0 (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(inc h 1 2 (by decide))⟩,(low h 88 [86, 84, 96, 72, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(inc h 17 3 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1ba3646a8c5)) (.fork (leaf 0xde1ac3384f) (leaf 0x1308b0))) (.fork (.fork (leaf 0xc614c21803) (leaf 0xde13c1780f)) (.fork (leaf 0x15229c52889) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1da3945686d)) (.fork (leaf 0x1a224447889) (leaf 0x13f84e))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x121812)) (leaf 0x3d85f0b816e2c84b036)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1ca31452865)) (.fork (leaf 0x106a0b) (leaf 0x11762726c))) (.fork (.fork (leaf 0xc214426811) (leaf 0x1f63cc5d8b3)) (.fork (leaf 0x1822c4578ad) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1f23dc738b7)) (.fork (leaf 0x14227c4d897) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0xe65c5250)) (leaf 0x1ce324638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1c23646a859)) (.fork (leaf 0x1e61cc31853) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xa21342280d) (leaf 0xba16c2a853)) (.fork (leaf 0x1622b45288d) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1ee3cc59873)) (.fork (leaf 0x13225c4a889) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xdb5af24a)) (leaf 0x1fa2f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x1e23a473869)) (.fork (leaf 0x19224444809) (leaf 0x126645274))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xbd5732e4)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1822844e891) (leaf 0x159eac292))) (.fork (.fork (leaf 0x2d03a03c0700d219824028) (leaf 0xf45e1258)) (leaf 0x3b86f0d019e3184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(pinD h 8 0 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 15 4 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 12 3 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 3 6 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(low h 52 [51, 56, 60, 36, 20, 116] (by decide)),(inc h 19 4 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1e234467851)) (.fork (leaf 0xda1ac3284d) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x10813d) (leaf 0x6a054)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1f63bc758ab)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x12c651278))) (.fork (.fork (leaf 0xbe15c23817) (leaf 0xc357f23c)) (leaf 0x3d05e0b816a2c852034)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0x110619430))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x17a2d44e895)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1f23d4798d5)) (.fork (leaf 0x13e2744d88b) (leaf 0x144e82502))) (.fork (.fork (leaf 0xd619431843) (leaf 0xdf5b736c)) (leaf 0x1fe2fc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x1be3646b857)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0x105603262))) (.fork (.fork (leaf 0x18a19426845) (leaf 0xda19416825)) (.fork (leaf 0x1762bc568ab) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xd1d9c336)) (leaf 0x1f22e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1d239c63867)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x138840))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xb255d2b8)) (leaf 0x1e22c4568a9))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1be27c4d81f) (leaf 0x14f69752c))) (.fork (.fork (leaf 0x1ce19c31847) (leaf 0xeadce252)) (leaf 0x1d232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(bitC h 29 0 3 (by decide)),(filled h 41 (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 117 [119, 125, 85] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(inc h 5 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(prev h 13 4 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(prev h 9 5 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(prev h 0 5 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(prev h 45 4 (by decide))⟩⟩,⟨⟨(up h 51 [49, 35, 115] (by decide)),(inc h 16 6 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1ba35469855)) (.fork (leaf 0xe21bc3384f) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1ce2bc53827) (leaf 0x1646c1298)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x19e27c4780f) (leaf 0x13466127c))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xca58d240)) (leaf 0x1ee2dc4b837)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x1ea3b472865)) (.fork (leaf 0xfe1dc2b837) (leaf 0x115623444))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1f63ac5d8ab)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1f23dc798e7)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xea1b432825) (leaf 0xe45c1380)) (leaf 0x1ca354628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x105115) (leaf 0x1f23646b8c9)) (.fork (leaf 0x1e61d439853) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xb212422809) (leaf 0xde19c27847)) (.fork (leaf 0x3542e8570ac1562884502a) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1f63dc798b3)) (.fork (leaf 0x1ae27c4b893) (leaf 0x13f677282))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0xd95ab248)) (leaf 0x17a2ec5a83d)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1d239c728a9)) (.fork (leaf 0x18624c41803) (leaf 0x124e42274))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xba56d236)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x2023f4768bd)) (.fork (leaf 0x1c22844f891) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xf21a432829) (leaf 0xf25dd256)) (leaf 0x1be33c6584f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 7 4 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 18] (by decide)),(prev h 14 7 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 2 (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(low h 85 [86, 87, 81, 93, 69, 21] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 121 [123, 125, 89] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(inc h 11 6 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 2 7 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(inc h 18 7 (by decide))⟩,(up h 103 [101, 111, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1e635469853)) (.fork (leaf 0xfa1b43282d) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x11620c05803)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x19e2444788b) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xc6d8623e)) (leaf 0x1722dc4b837)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x202384688a1)) (.fork (leaf 0xf21dc2b837) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x1da394568a5)) (.fork (leaf 0x15e2ac5382f) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1422744d895) (leaf 0x1448d8))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xe25bd24e)) (leaf 0x18e31461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1ee35c4b857)) (.fork (leaf 0x1021c43786d) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1622bc1882f)) (.fork (leaf 0x1762bc558a3) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x2023c4748d1)) (.fork (leaf 0x1aa2744c895) (leaf 0x13be704de))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xd5da4246)) (leaf 0x17e2ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x2022043e861) (leaf 0x1398c2))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xb6565234)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xe21a433865) (leaf 0xee5d53a8)) (leaf 0x1d633c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 105 [106, 121, 41] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 6 4 (by decide))⟩,(up h 91 [92, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 14 3 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 10 6 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 64 [62, 48, 128] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 1 6 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(prev h 17 6 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x1ea3544a855)) (.fork (leaf 0xde1ac2782f) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xee15c1b817)) (.fork (leaf 0x1622a452889) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1e23bc678af)) (.fork (leaf 0x16228448889) (leaf 0x13766727e))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xce595242)) (leaf 0x1822e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1021e43a839) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x2a0340380600a213824010) (leaf 0x1ee39c6b8c7)) (leaf 0x1822c4578a9))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x14227c4b81f) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0xe75c738c)) (leaf 0x1ae33c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1f23646a859)) (.fork (leaf 0xf21d439865) (leaf 0x10de14266))) (.fork (.fork (leaf 0xba1342280d) (leaf 0xea1cc32863)) (.fork (leaf 0x1da2c45682d) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1e634c59873)) (.fork (leaf 0x1422644a889) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x1021842f851) (leaf 0xdc5b1360)) (leaf 0x1822fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1d239c64869)) (.fork (leaf 0x11e23445883) (leaf 0x128649276))) (.fork (.fork (leaf 0xb215c29817) (leaf 0xbf57723a)) (leaf 0x17a2d4598a5))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x2023f460881)) (.fork (leaf 0x15629451883) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0x12d82a)) (leaf 0x3b86f0d019e3286304e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 8 5 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(low h 40 [39, 36, 48, 56, 8, 104] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 15 6 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(prev h 12 5 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(inc h 4 3 (by decide))⟩,(up h 90 [89, 94, 82] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(pinD h 20 0 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1c234467851)) (.fork (leaf 0xe21b43584d) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x2782f03e04007a0d01601c) (leaf 0x5702e)) (.fork (leaf 0x16a2b4528a3) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1da3ac6586b)) (.fork (leaf 0x15626c45883) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0x11e88c)) (leaf 0x3d05c0b51642904a034)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1c237c6789f)) (.fork (leaf 0xfa1d432855) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x144681286))) (.fork (.fork (leaf 0xce19431823) (leaf 0xdedb624c)) (leaf 0x1fe2fc5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e03c04007806) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xfe1bc2782f) (leaf 0x131832))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1422741081d)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1a625c49883) (leaf 0x140850))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xd159b244)) (leaf 0x1822e45a899)))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1ee3a473867)) (.fork (leaf 0x1021f43a83d) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xb155b2b4)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1be2fc4f89b) (leaf 0x14ee9628c))) (.fork (.fork (leaf 0xde19c31847) (leaf 0xe9dcc252)) (leaf 0x1a232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(low h 30 [32, 26, 22, 14, 62, 94] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 13 3 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 3, 15, 23, 39, 71] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 9 4 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(prev h 0 3 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 79 [77, 95, 111] (by decide)),(inc h 45 3 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 35] (by decide)),(inc h 16 4 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1b235469855)) (.fork (leaf 0xe21bc3584f) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x15222414809)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x19e2bc4788b) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x120890)) (leaf 0x1ee2fc5b837)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1d239462865)) (.fork (leaf 0xfe1dc33857) (leaf 0x114e22442))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1da3ac568ab)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1ea3945a875)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x14968b288))) (.fork (.fork (leaf 0x1ca19431825) (leaf 0xe3dc037e)) (leaf 0x1aa324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a03403805409004) (leaf 0x1b235c6a859)) (.fork (leaf 0x1e61dc3a873) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xb212423809) (leaf 0xea1942a845)) (.fork (leaf 0x1d62ec558a3) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1ae27c4c897) (leaf 0x13e675282))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0xd85a9248)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1f23a4738e5)) (.fork (leaf 0x18622c41803) (leaf 0x13a844))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xb956b236)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x2023f47a8ed)) (.fork (leaf 0x14227c4e821) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x1d21e434867) (leaf 0xf15db256)) (leaf 0x19e32c6388f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 106 [105, 108, 42] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(prev h 14 6 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 14, 2, 26, 42, 74] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(inc h 11 4 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(inc h 2 5 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 13] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(inc h 18 5 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1e6354698c3)) (.fork (leaf 0xe21b42682d) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1ca2d452825) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x11f88e)) (leaf 0x1722dc53897)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x2023846c8d1)) (.fork (leaf 0xf21dc39837) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1622bc5382f) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x17627c4d88b) (leaf 0x146685508))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xe0dba372)) (leaf 0x202304588a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1be35c63857)) (.fork (leaf 0x108a0f) (leaf 0x10760740c))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1d62ec568ab) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x2023c4768d1)) (.fork (leaf 0x1aa2d44a893) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xd4da2246)) (leaf 0x17a2ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x2022043f861) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xb5563234)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0xf20e41b819) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x15269d28e))) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0xeddd4254)) (leaf 0x1d236464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(prev h 13 7 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 10 4 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(inc h 1 4 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 60] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 46 3 (by decide))⟩⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(inc h 17 5 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182301601c02003405004) (leaf 0x1b235462855)) (.fork (leaf 0xfe1bc3584f) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x9a12422843) (leaf 0xbe15c0f817)) (.fork (leaf 0x1722a453889) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1e23bc758cf)) (.fork (leaf 0x16224446889) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xcd593242)) (leaf 0x2f85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1021e43a869) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x1be35c678c7)) (leaf 0x1e22c4578ad))) (.fork (.fork (.fork (leaf 0x720dc19817) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x17e2844f897) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0xe6dc6250)) (leaf 0x1ce33c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1b235464859)) (.fork (leaf 0x1e61cc29833) (leaf 0x10d613266))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x1b235c2c857)) (.fork (leaf 0x1da2c45688d) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1f63cc69873)) (.fork (leaf 0x1722644b889) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x10aa13) (leaf 0xdbdb035e)) (leaf 0x1fa2f45689d)))) (.fork (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1f23a4738a9)) (.fork (leaf 0x19226444809) (leaf 0x13b846))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x11d80a)) (leaf 0x17a2e45a8b3))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x2023f478881)) (.fork (leaf 0x14227448821) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x105169) (leaf 0xf55e3258)) (leaf 0x3b8680cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 22, 70] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 8 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 11] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 15 5 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(prev h 12 4 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 90 [89, 92, 94] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(bitC h 51 0 2 (by decide)),(inc h 19 6 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1ae354698c3)) (.fork (leaf 0xfa1b43584d) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x2102202402803004)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1f63ac658ab)) (.fork (leaf 0x15a2744688b) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0xc3d802fe)) (leaf 0x3d05e0b816a2c852094)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1be33c4f85f)) (.fork (leaf 0x103175) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x1ea3545a895)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x13e2744d81b) (leaf 0x145683504))) (.fork (.fork (leaf 0xe619431843) (leaf 0xdfdb836e)) (leaf 0x2023045f8b9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x1b235c63857)) (.fork (leaf 0x2dc3b83806f0d41982702e) (leaf 0x105e04406))) (.fork (.fork (leaf 0x107145) (leaf 0x7e0dc17827)) (.fork (leaf 0x1d62bc568ab) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1de39c6786f)) (.fork (leaf 0x16a2644a893) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xd2d9e33a)) (leaf 0x1f22e45a899)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1ee39c638a7)) (.fork (leaf 0x1021fc3785f) (leaf 0x11de34270))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xb355f2bc)) (leaf 0x1822c456831))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1be2fc4f897) (leaf 0x15069928c))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0x12a824)) (leaf 0x1b232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(prev h 5 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(bitC h 57 0 1 (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(prev h 13 5 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(low h 55 [56, 53, 51, 39, 23, 119] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 9 7 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(prev h 0 7 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1aa34c62855)) (.fork (leaf 0xe21bc2782f) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x13a2340e80d)) (.fork (leaf 0x34c2d8570a814e28843026) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1e23b4728ad)) (.fork (leaf 0x14224447889) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xcb58f240)) (leaf 0x3d85f0b816e2984b036)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1da39462865)) (.fork (leaf 0x1ee1dc33857) (leaf 0x1368bc))) (.fork (.fork (leaf 0xc214426849) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1f23dc798b7)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x1458da))) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0x1288a0)) (leaf 0x1ca35462845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1c23646a8c9)) (.fork (leaf 0x1e61dc39863) (leaf 0x1338b6))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1a233c2884f)) (.fork (leaf 0x15a2ac5288d) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x142854))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0x12581a)) (leaf 0x1822f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1e23a4738c9)) (.fork (leaf 0x13224444809) (leaf 0x125643484))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xbc5712e0)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x2023fc7d8f7)) (.fork (leaf 0x1c22844e899) (leaf 0x1498e2))) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x12c8a8)) (leaf 0x1be33c6384f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(low h 83 [84, 81, 87, 91, 67, 19] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 7 6 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 3 4 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 127 [128, 125, 123] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1e635c69893)) (.fork (leaf 0x1da1b43284d) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x14620c11803)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x19e27c4888f) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xc758730c)) (leaf 0x17e2dc598a7)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1ea3b4748e5)) (.fork (leaf 0xfe1dc39837) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x17e2dc578a7)) (.fork (leaf 0x17e2bc5382f) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x148689288))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xe2dbe37a)) (leaf 0x1a631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1021c437851) (leaf 0x10960b414))) (.fork (.fork (leaf 0x18e15c23843) (leaf 0x1722dc1c837)) (.fork (leaf 0x1762bc5588b) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x2023c4688b1)) (.fork (leaf 0x1aa2d44e895) (leaf 0x1418d2))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xd65a5348)) (leaf 0x1762cc5583b)))) (.fork (.fork (.fork (.fork (leaf 0x107125) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x20220438861) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x11b806)) (leaf 0x16e2d459833))) (.fork (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x14227c4e899) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xd219c32849) (leaf 0x12b826)) (leaf 0x1a233c658c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(prev h 6 5 (by decide))⟩,(up h 91 [89, 95, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(prev h 14 4 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 99] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(prev h 10 7 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 17 0 3 (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 13] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 103 [104, 101, 99] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xfe1bc3382f) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xca15422843) (leaf 0xba16c0e81b)) (.fork (leaf 0x1d22a452889) (leaf 0x1686c9590)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1a22c448889) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xbe1742d81b) (leaf 0xcf597242)) (leaf 0x1722dc5a899)))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x1378be))) (.fork (.fork (leaf 0x104151) (leaf 0x1b235c6a8d3)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1be2844f88f) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0xe7dc838e)) (leaf 0x1ce35c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1c23746a89d)) (.fork (leaf 0xfa1d439865) (leaf 0x10e615266))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x2023e440879)) (.fork (leaf 0x15a2944682d) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1b22644a889) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xdcdb2362)) (leaf 0x17e2ec5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1f63b4758cb)) (.fork (leaf 0x15623445883) (leaf 0x12964b276))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xc05792f0)) (leaf 0x1722d452895))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x85)) (.fork (leaf 0x16629c51883) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0xf75e725a)) (leaf 0x1c2344678c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 13] (by decide)),(inc h 8 7 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(bitC h 39 0 1 (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 59] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 15 7 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 12 6 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 117 [118, 125, 101] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(prev h 4 5 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(inc h 20 3 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x28621b0c9bd0c42235a1afc9df136a1e0c4fa435d8cae278c48e435b8b12152a1acc60f039d0d5e1798a6705e90d56503843b02ed0d4e74082091d050c8640f832086a327744fa434f8ba62a542ea434194ea0d1219fc1a903e50c8640e81bc82fb05f450343178256050c0e743138b522a542d3430f935a26dc50c430d990607446424307940e03bc21a8174860b077c30386550c010bee0ef81a91412189c30042f986520c940df417782ee281a178c7f515721fe2176c38308f10b6643082d885bb0d1416dc2dd05be06d216cc865039d0b36407881303790b2616d82d903690636505883f031a210a155c2cd059206d2152c2a5055606fa174cea31d6508e611c8ce485cf08e467142e584723382171c23919bd0afe11c8cdc8427084c5fc42b784262fda15ac21317e90ace1098bf2855f084c5f8421f843e2faa150c21f17d10a6e10f8be68533087c5f24297843e2f8a113c22717990a4e1138bca8523089c5e4428f844e2f1a146c22717890a260058bbc84f709345b54279849a2da213bc24d16cd09d61268b6484e308a45a4423184622ce2137c231166d08ce1198b2a849f08cc59442259636093c1128b0c84db093c584404994020122135c9990abe1c3a134c7c111ad099e40d836f0685099616a81b484c733dc3e18cf8847333640008cda82eb05d4503403784fe00dc143422f927e2382116cb410ac22d0a03bc57100ee2822113cbc103be2f0a10fcbdf17c203c650380f10c5a282210ccbcf149a2f4208ecbfb17fa0472109cbed03da2fba06ccbaf175a291c5c240b7816e2e62005c00b17522e64108800b049609345d480d916b62dac5be800b049a08a45d480d917562e445c98b8516f22da41318b5884232dbc5228b7081b32e645a88a3916a5002e13280d9049a2db41258b5f04722d3c1188b3f0432084c10f8227045a08440058eb11d5e2b3a005c00b15b908461088aea845b08b457a4227844e2c0a10fc21f1625084e1098b22843308bc59840d9849a092c114823104662e045c18b7116d62d6c5ae8b5316962ce45958267044a08645858b0d160e2bec06c8af884cf2c6c2e18b1684cb09341258229172a2e5c5c2825b16fa2dac5ae826396922d0451a8b4284b72e145b78a4116e1093e1278af703a62be2127c21915f509365b081e916c5092e1148239169908a6125824d0452089410c8b1d163e2c5c5858b0d160e2bec06a8af8849b08cc596424b84622cea11cc239046608bc597423984622cf2119cb2500062c9a118cb3303ba2cd2117c21304522c82109c21f04262c4210fc227043e2c02113c22d044e2bca116c22d045e3abc7568acc845f002c56d422d84222ba2114c213044a2c3a109c21f04262bfa10fc227043e2bc2113c22704523ab47558aca8453002c56c422784222b9a112c21304322bf2109c21f04262bba10fc21f044a3aac7548ac8844b002c56b421f84222b9210cc21315da086410f8ea71d4a2b1210fc00b15a508661088ae08427084c10c8ea91d4e2b1a10cc00b15a9084e571821194022b7a005c9fd15a100260048a830015082e0048a81001508260048a7f0015081e0048a7d001507f60048a790015001e0048a61001500160028a29000d07b60028a27000d07a60028a25000d000e0028a23000d00060008a210005077e0008a1f000507760008a1d0005074e0008a1b0005073e50189ff142906fe50089fd142506f64ff8a03142106d64fe8a01141d06be4f7800a835727ac00541a393d2002a0d0c9d30015067e4e6800a8337256c005419992ae002a0cbc89b0015064e449800a83231f54003418f8fa2001a0c6c7cf000d062e3e6800682ff1f2c00341738f92001a0b8c7c7000d05b63d1800282d71e8400141698f3e000a0b3c79d000505963ca800a82bf1e3c005415d8c8a001a0acc641000d051631f8006828718f4003413f8c72001a09ac637000d04ce3198006826317f4001412f8bf6000a096c5f9000504ae2c08006825315f4003411f8aee001a08bc575000d041e2a48002820b151c00141038a86000a080c53d000d03fe29c800681fb14dc00340fb8a6a001a07cc533000d03de297800681eb14b400340f38a12000a06fc50500050376280800281b713fc00140d989fa000a06ac4fb0005032600384f90009031e00384f70009031600384f50009030e00384f30009030600384f1000902fe00384ef000902f600184ed000102ee00184e9000102e600184e7000102d600184e5000102ce00184e3000102c600484d7001502be26780088157131c00440a78976002204bc4b50011025622f80088113116c004408786f60022042c26d0009020e1358004810309a4002407f84ca001203ec263000901ee118800080f308b4000406f84520022036c107000901ae082800480d30404002406781fa0012030c0f90009017e07b800480bb0324000405b818e000202cc0c30001015e060800080ab021c002405381060012028c0810009013603f8004808f01f4002404180f2001201dc05f000100e602d8004806f0164002402780ae0012012c0530009008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x3772172c37d1bd50b8e17184891bb10b8e1be8de6856b0ad417182631a050b8e2458d10856b344c68e42b385660ad41318d00856b122c68742b39a26346a14dc29b0566098c67f42b38916343214dcd131a310a6614c829b04c633f214dc48b1a150a666898d16847308e414c84b919910a662468cd6851f0b9c14784b9198d0a3e2468cd484eb0b9413a84b9198909d62468cd284df0b8c13784b9198509be2468cd084db09b415a808f17ae0a6a136c11d1805093e12782b305320a3c5ea424f823a3002116c27508c208b4137824f04da123a226c60b09a110ae3ed842507d207742aa88190856152a1f6c73b0e7e1d0439e844d0f6e073c28f87f50892113a11ac001050e00dc1f68234886309e41f481bd0a4a10c2065c1df024603a406543f59b32366c1fa84b488a70004229438783be0e1c06880ca885f0774217450383ba162421743e383a610c2031c1dd00e6018a1efc8e511ce0f8c1ef4501800208f41c2823483fb07f4438889c86a3077c09080eb01950026004835089ff223c1bd44fd83ba0d6a1afc00906bd08be12e825f045d13ee18d8a6d0639132e02980410631103e2d58a8d0b610f860fa8a5703f1082e105840f099504260f683e101ce060406b810889f315740f4874f10f2161a27bc735141113d63988a0889e71ccc5044007800e1e62177c2ef141513c600087a4840f081c4b042098412275a277c0050fb113b610584ca89d707a42c344e99082282a273c0f1140618ba272c0010469138e0fe889c89c3077c06542f385e6282a17bc2f714150bd617a8a0a89bf07b4323402983a600a20bcc179140d134e0f6810889a3077c30041c7838e28220e4c1c9141107160e28a088457001c11541cb83962822148c20b13d909de00489f4846707742a542118012134a047c291011e2edc5d685e7175d023e26882771732084413b8b9909a2023c1198b8b16e609d4230822d04de093c247826d160a28bc5834211970a2e241088232811f2dbc0478b7089bb26f41f944db8ed2157c2d644d9940e03940c0817c89af0e340da448f891e2c6213bc277174111c62388e7689ab11c473a44d184ee2e8a116c22d168911862308b54899f062450344cd926a2472264c03100720a02110ca0900ea08840e144c78e7e1c22262ce5312863952156cd47055a3522261cc830e86321225fca090e7a1c340998734897b36644338d9a810309fc0408280897700140df44b9997e086c65e44b79922324c6418c8518ee297c63744b590e62862259c72d141112be16d84788953282425680710385129e49484428933282c17c849394160b0c17b417b82f6281a248c993131a28621b4c86310be2862193c4ad03850a7e1b4834c851310ec088840284f3195432c81bc8437086c3c48a0884e3080c0fa425b836606c40da424d8cce19a40de424b83a6142a114c29f0685089e3868a9d0e11087e4cb82198c161c12109ca090c421cf439840b7864e0c8c50b400b84321244109821f04622f74113827904e2002c114824b049a2ef45d68bbf16de096c05b8b71175e166c5a140b796922d7405b8b71175e16cc5a940b796d62d645b48b7f172202dc5d2427184e22de414480d9171909e614480d904f22e445d3800b177d124608e8c068433306c60c84910432302a248c23117b20a8415b8293823a3012118c293092209dc5d3823104f22e4a248cbbb04ee2e845cc8bb9175e29245d6427784622e3c5c6825b046708945ba4231844a09c45bd422584ee124424982310466123c1124493845a2d1a248c46116ad123e58a852b162d123666580071999122e68280051a0d12266e9888f1ba911ce72484231c9511c673989a71ce111ae749820b1d2909ee74d80091d3909e61388b7f04f611841258b5a84e309e4235822d04e111ae2308b588387070c5044469932e184c382446381ce06040bd446196a201dc5a9445f975a2ebc2fb85f1039d11766a08d551aae351c6a48d3b14de34ca22dca0b058a08ec17b4457839e07a40df4455932e260a229c259046911160008444889f202450c444d8fe21fec28f8449039e200450c444b8ff61fd40bf851f039d11263ff8432888b08f411a4443923a2af448c443d8ab21c3a21bc6130e1510ce40281ce831706440c588b68863162c287850a885f20642aa854a885716dc2d6442781e201dc39481c2884b16242c581bc883f156c0ee88190ac60d6a20bc9990e0d104609a81330e0d102645c8ab51175101615c82b1037d0fe603881be87ef320c3a98c8487eb36646cd83a110f6282a1f9c97d1582260a132c2d104c907360e68a0887e3046c2098150822f175c08b83ef8bc2073a1f6c07f037d0fae07681c287d31f6c3ee81bc87cf0e7c1ce81b487cb10242088a16822f175c08b85d287c717cc2fa8a1887bf23ac47388e511d2073c2f685ef14310f7671388ed1c510f6e43b887d039d0f6610e810d03ed0f5e64181db19090f4673c84b11cf50f0e47788f514310ef661b8c4c8777178c2f2836287732a242ee43b7908e282a1daca0702fa29440bb43b391b62ae446f43b18ca6182430043af9cba081c72f43ab94ba07d21d4c215067d0e866cc832b1b350dfe6b58d8086fb37840fe8de286e739f41b9437b85a60d0a1bcc73714110d4e1a98e8686e70d4c742435786ae282a1b2c8e711ca28621b1c9b51356)) (q (ReplayFast.packedGroup 6 0xa21a7c56f069d1a8e0bf88d6892b1254350c47b08f11a7e1b5834c8d3b359c325cd7f1b22192a34dca09137a13da34cc4a308f1193e10a864e8d2f024c1a2469580ee070a349c7a709e11a4615c827c88331064347c48709d912ce6bc8d8d1b45112e3838a990e11093e2258206844b15a425940d9844a0364127468d83362862345cd271a75183661886cd186509ae306877104d51a26489897e8d0f282c032832906ad1a0e618818918651a066cc833b1b3519ee0df85c5005e189233cce071c3519de14982b68ceb03f410343db9b320f6c6cd4673928a0022338c1a5034e06d2337c203021a07da336c13502ba2372332cc830e9a3212325c57d0b4215fc6dd858105ca192a331c0770629196639d865889ef282439e84f68cc313440de465f828a1c2a32ec1bd0c06134232dc1cf05b21ed442e46598e82286232acd911b4d194e6d38dba8ca3339c1248ce88c9f049c0f9464d81260d12325c5851bf21914324ce0b0c8f387c71946458b3a14c41a9853505260dcc15b43d984060f62321c73f039d0dde1bb866c8c831cfc275463f98c231da279c73f09e518f62a982328c77024c1a44639916a051445e41f983e629540fc46378bbe159c2ec4635881a0a22319c5e1062d088650484ad01de0882094c70502521c2a318c80b100e28621bcc379141109263d78249141510ce219874d0ea218c2219c7490ea21d4c3a68433143118c640481ce8c5f253c21d87f08c5b24dc491891e8c57104c019827e838f071c52781c889ef188427b4629835207fa312c1511496055a122ca0b048a0c9417b4623810217140a8461f80ee01d42e9461d8f521ec4278425f89ca114c12f87f08c33047c09585d88c2b156c2ef85ac831f22ec0c788b48c03184438345ff8ece17f632b876086f3159439f8379154613ca0ffc09303fd17ee25284b112f917e60d280ca8bef23a447581ce8beb28240e58a3b039917ce32b89291241135e1c584d68be312942f7c9bd141117b603b856b063117ae11d84e48bd3097427245d181ae05522e7c02d0b8508fe11f84e48b9706040c282f88b9303a427045c787360e640da414d829a294c0a745c5830206140df45c3848e107413f45bf872216ee241847883ff0854101810d03fd16e650480e503aa071a2dac031030a054a253c657094d16ce4ca897e8b4f165411945a58f7613c20b5c16b11ad16866d38da9074236346b78d788b3f380c70e42e39be63724171453b9b3e36ca296cd751b1d14a66ba8d888a4f35346b1452384c634da290cd231a6d12366918d3c89171234245451d9912327228ccc891945145e2358c728a2b3174639450b98ba31e2157c2af1899047608e8c288a13303c6144507823a308a282cc0f184513062608e2d0a5a3852260c4890a5a3862244c489098214a46fa448989123812260c4c105c6149c6e544c18972148c6da44b9896a14846d044b5857e14746c542bf857e14646bb42bf8532145c6b2429984de14546a7426f84c612e469c426384c609bc14c82bf19dd098e1318d2484df123c137850b1969123e2398509193d11ce2388507191511c6235850518e911ae23584b518bd11ae157848f189d0abe14b82af18710a5e08e829718490476146811d1821115e15c8803101a0ac422b435b903e154c0ee856b06b50ec60ef83b086ef272431842c186ee0b02027c377009d0af626082bc844b089429d424f844a2e74127847317690a36112828d08d62e7a1d7c3af08e114ce29984708a6f0ebc29b459d8a6614da2cdce251c7116267118e388b0f389471b45859c4638da2c1cdfb1c2116066fd8e0e8aff36fc173457d9b2e36b22bdcd951b5915e66cb8daa8aef36546d545759ad6360a2b9cd6d1b0115c66a18d588abb35146ac45519a8a356a2a5c2b51a5d08e665482388a9332ac11c4547990232522a2cc7f1929150e6408c968a833154634453f98ae31aa005c00b188914f60058c428a772e7414642258a7608945bb453b96e62e2a13dce8b04f50ade744827a85433a2c74742939d123a3a047c08f185909b60478c2a8017023c0058c2e846309b4609408f8a760a4c15b82a1011e08c45ed453b84da305a29cc26d182909ee746827a86a739fc1a944719cde11c229bce6d08e1135673584d48a6b39a426a43af9c8e0eba299ce45075d118672184608a633904230444f9c7e113a297ce3d089d14b670084898a5237c2173cdd105cd0b966e782e486fb37341be84891bb50df61be8de88a53149c2948dc70912375a294c37d1bc9149e6d885239b3a14866c3851d9ae614666b085179a96145669a84b984c6348215accf505690ace67982b2853733c414d448b99da0a62131c2bf0972122c675826319f5122e2458d088973344c68a4239997608e2147ccb9051d09d665b8274891b32cc13742bf8a160afc2468cb109723302246c48d199d142e64d8509990e141e638850598b612d6625848f986a0abe6108297823a3032146cbb3049d0476239811d055e0a5c5e98bb10519047608e8bfe88e72e6c235cb73170d08b6583822c85d32c14116427b85d209ec2358e9884f709ec75042e985d211cc2358e9688e709ec74f43af875e396c2398e50875f0ebc732446188c239642398e4e88c30ebc731444f889e395c2398e4c889f0ebc73042e785ce12246ef42e786fa37b2172c2e50912) (q (ReplayFast.packedGroup 6 0x9fa2cac5950b2e06f2438c1870306285a437c5550465219e48f8aa7122d218e4cc844a90bf091c01b47e393321dc43f1485b85860dac1a648599816142461d8c3d0d06307428248578126080c1d5c3ab03ed21560a181ce8bfb278c3bf858d0bf9214e4f1824d0efe21462c68760909f368c6d284bd1b0a14a2426c0350495212e3d683b684f302e413c48478dc61e82422c0930681210e2ad85df0b5d0aa64ca85f70da61df430782a890830e541cb87ce907f38bc23043e380b21f3a13cc27907c520f66a882ad0e5920ee4ca897e8a8f267410445438a8e150c6418c8518f631bc52f8c6c906f265c45a46f9932e04a22c1c011002e099412c836b062915fe5cc86d701b10b9e2bf858285370b9c2c1427584ea0a6a136c26d187d023e0478c408b071be42c142b58df23832159c2b30ca20ad46984827856634b240dc2b31a550b966de82e48f9f02743e747cd81821f323d1c7b30f451eee40887ba8a7b14f4504481586d60d2a370c1230dc11a9e3b486a6900b16343bc85e30bad1ff640e85a48e43155c2d34385932a25fa182c38504ba08fa16ac0bd060902464018405101a1c82015c0910055018e0d3809d05aa018a112c22514111fe61c282d104ba1112284c5390a111fbe04d83488fcb027c1a247e38c0e1c123ecc55f0faf1dc423447d59b760b923e9c1e106891f4621084ec8d7f20444cc86be8f9f027c0da437186e20d323e6c5f70c2222da3e5c60b09a11f26504821501d207323e3c80f0f7e1e8227ec55509f91f160d486988f7726643c047b9860a06f21c7c38f072206d22dfc5bb0b7e0e3c0da4305817602d418245818afe16023d8c297055e0ef43418c1c8f5f24fc2f946fb9b460df637d8db706f9071e0e38a088f4f16b454285ae8f4b1dfc3b0429193420a42329c65305c91e8e3d484f08f431eac278427384e6351a3cfcd4714de352229dc53b05c51e1650381270f091e7633389168c7b055c51881548adb15b431e4269927e09a208cc115023206d23cdc613125222d23ccc085037d1e5e5048c6d09861e5663b8c8c8c931be4324446388c6281a3c9c99711790c361eb830d142d1e464cb86d2896f324c25b8c6d18ed0fae50484ad07d51e3e64186ef19091e3610181508993020426481be8f17369c7198dbb1c3e0b943c4c6f91c151e1621d81748f0326fc4c3477d932a1d7a3b5c7690abe16a23a9c4130ea51d964cc89868ebf22dc54d88bc8eb3000c19a81be8ea700cc0a7474593321c1239bc997130d1cd639781288e6726ec4c340d381a61c144cb47318c2e054a397c7670ed60542396cd331aa6347c290419d937a25f20cacc31186606540ce81be87df177c1f747298bae2a442ed4723858a09742f541798436085c2ec40e7940e039c0c081788e4307b40e746cb8c82073a1dbca0b076e13a2322c4c51c42166c36586448d3b13146e18def1aae35a46a8869c84630ba460f8a0718161a0c1188c271875192e2628dc31bde192a38fc4c50c8914ce26285328aff370c2bf42e39bde370c171452f898a14ba244c2e91bde370c1168651091238721becdc306f914e6174853889171944245426385d2194411682631a790a6e328829a88e70ba4116847319450ace32882b28a9719442a5426d85d209b2387c2e90461047611682e90239023e174808e857f08b432882e9057e3622137c2e90ca208b41374523845a0ba432885228a2f0ba4116851688e30ba41168470896b08b432882e909690a6611682e90ca20a646b14507845a0ba4283448f85d208b4247470d845a0ba42398c9c855f0ba411682ae852f0ba41168296851b0ba4116828c81b30ba411680d888d70ba4116846b18f1150600585408a7f002c29f459d898a16721d7c4c5075d14de262853688c313142304531898a14c22c1cdef0b0516066f7858085cb370c17242e79b86370417346fb9bde37da37ccdef1bf1164e2c8859303791bde07684e0824b06d4132825d0629009e0a7802702a90486090812503691bd607781ca8dcf10740a78033006a0c4a288c50f0a22103437346f3896e316463046f19246249c50c46ef8ea21d340e746ed86d60d0a375c73f044d1ba60e785f70f6e2372373c11b029d1b9644082908dc7205c40c81bc8dc310d407581748dbf26f44ca89808dbb282c16182f906ad0cde6a384571a910cbe1978337142d1b6e17f830103851b665d785e717591b5e5b7858f16e112ce5058d71074212ca36ac5f707651b4e2fb88ba8d9f049c366c21503f51b2e1ee8e3285531eb40e742a7854e0aa450b46c9940e0854363c0ef02f51b0e1a9853506e61b0a112c77f04491b1612689168a7b1cfc2b284f486830d041a3400b85d214f40058c1d0d05002e136800a85d32f3c30b8bd0845b0ba401a822c8d873a4413d408b81160874337402b823200aa083c107020a174a2e8c1810ba10f6604583d88d8326f44c346a38d46237a182c1bd0c4e0c12015c02b00511afe4df89808d7b15842af82f489e728242b284f28d77178c2f28a18876f2a341db46b98ac2157c1ab46b78d5a2a2c30046b5839e147c08b46b38bbe15942ec46b1886a100a357c56909f919ce4dc86728c031cf430046ad8e7a184438546ab8f82238a354c5e30ede16c232ec1bd0c36235c485865c8d4f1dd40fb810c82871c140a18708869f147c1a746a5805a) (ReplayFast.packedGroup 6 0x82c4cc897e93af26f44c0496f813e0ffc3e7826508a523c61ff83fb0512281a288c5250a22092a1b0c0010f9d082e105836108ee0d12455c627082210940de83ef1127149439443619126082c0d48a09137a157c4cc847703620ffc1fd8401127e163c0f0809f0f9e000427284530f86281c1b088d70c4e22ac40c83e908621d4c2e88457050d22ae1fd8401127e1b043578911122606f421887530a4a21342e884570505082e16983ff092a082c503812b0802083c214843913cd1a8624b86a0912710d4503420d840208340fd489193ae06f23d8c61702a91d4e3fb8a890ff5083e100820f03f51c7e40181ce8d1b080410781f6841708141054197832e1a3236bc53b045a19461d08d6e8c571f0c46e8aa3045d13be1e184ee8be31cfc39e86591002073a29ac35306e619da105c47f041512be29a837288f70a1c178c095142e021c1a6424f88f611fc50b412b8b1a04ac0f2834714ea0d12095c55f0ed226644f183fb127e089c0a18705050e18ac4e4812b0fc617fc2db8a07085e10ec1f482f0825704ac0b2876910f60fec2008155004e093c16b8819102e0d140f588530c6607bc503800502b617440df86ff0be9093e20083fb10f61da42af8651110221fc0a7802d02aa26644f183ff095e278c1fd8401127e24544848689130e281c169843b0ba206241a68457111e093c1b144af8ec2281c21c898712fe17c438982d314120d342fc81a906ce12bc350847f10e11a7626782068ca3053c3a9896e8ae721c4503452398921b5c5c28b990db2148a1e8c89107a215ca25cc3d111e10ba61e8889111550b8e62486d70f6108b644886d71892224c1718651045a0ba425c8db28c8b0f44322464b91220f4434e44c587a2192a260c3d10e3d113e4488c490dae224c26282e91bde370c328822d0982113a244c89118921b5c44984888a4f2244293426398921b5c449826288e71b5c62484728aeb22442ba437f91220dfa08ec6d702390afe44886d71892224c15f426f8dae312413745178dae312428b44718dae312423844b59122312436b889309690a6636b889118920a62283c6d70a0d123e36b8c49091d1c3636b8c490e190abe36b8c49055d0a5e36b829681b31b5c06c43bd98920ef2235cc490dae11aa2a0cc490a81002e624800b18aa31aa1a9c3d106a50dce1e8837293df22446b349ed9892314a4f5cc4918a127a64488d6893cf285c1b3834c93cb00d4342814e93c3285c1b3827f005a09941a649df922a24443b042f1939616f42e089db02e20bc24e4c7691392103a4edc5bd0b821fc24ebc62711ad275644485250fe1274e3e088e093a3269c38249cf868a290c1a649cd831a0c5a321c73d0c85272e2af87690b1a0fbc2d889c9806a09fa4dcc0d109c100a601680288e0704d438181450266253a070c0e109c126ce1b7837a8c6f163444486370d6904d609a815d11b926a662488910dae09bc293899105311b0e1e885370d85268e30b88b69343182c41b45198a3209d24cfc99712fd266e20e814e86eb0dd41084993941203bc2fa40e381c6033427049918f3e34ca1e8c3d11cf2271c73d43d187a2282229fcc4918a614fa25bcc7d096d26364f189828cbf057432f46ff8e86076450443178dfe136c2d480fb062d044e0898a0693171c1418b8708931303442e446f3941231bc63d86f2930b024c1a2497b910221fc1e149798f12387a4bac8e9117925ce28e848a92df00d42d4496b8a5214ea4b0c8e90ebd0c7618e8a3b063d257e64181d51909257610b809b03f1256e36b8b990db20a5a146c6d7051925666318c77115d255e40d8d3e92ab06d40398314851b1b6414649538b8e0d424a8c66709a1253e46e8abb11bd25362d785ad0f4e00d43ba814e9293351c2028d48928f355422e8d471a9222cc69388030f1e251613a8c8d1941250e6a389418122352249dc06b037d24e602d81c292671dd43838617029d20f6246883c90ab131c42a492d85de014c17b40ed81da0e1a13ac89304e9122e449848a851f224c14745499126152211cc893047109be449826e8a47224c291429991260a62486c9890d75242e50581bf05f2090417a48fd8c220fba1f5c3eb034a282247dc8fb0dde1cf42fa48fb839e1bbc39f85f491f3094427248f7927e247a030c4d70816100a02fc06100be055247ac0a1068923ce4ec89dd0d7523c670982b51c3e166c38f83dd1c6523be2af87e281330b2c1a2403f842a07ca014c099007e00a2240c47d090221c2276c48109d9013618f804d0629236e4de86270d4519264cc8811130115ce6938d4108ba15446b485731afa15dc6c885811b4e16143ea86490e3d23662c687690ec1231e2618c908da330c43688c329167351c4068d48915f323c62c85149157224c709850b191a328413a8d271a7635446b38d791b1a368c1be82b51c3e166c28a851d0916148429385290a76382470d8e350a620ebc1a9867706e613542978e2f07b91cce4ca87329153155c38248a78eea1c12425ca0b10c2212a450c999130d227e31384d0913b24fc1fd891c91370b5c4be4899934e120c4c14897940e08540938306912b210c5428614912732bc3ba8cac811f023c60f8c269123357c16b8d5c9107265c382487b9332157c30b87690e0921d64d3899505e5119e4d38467130521ce29281bc84a7094c2724597847a)))) (q (q (ReplayFast.packedGroup 6 0x318c63b425984b20c5228bcb8517321b6428b46c38faa16143c48e1f1c6614c43614a1b9b220df42be85a10faa0a6c25c4a1584b21392427c077085d0a161438a310509123e247848a8c8f16143c48647098119466bd8d8d109e19446d14a138c4e1f2a2cac595037a149412547b18e121c1c3ba87b08c07180c30d8950942306b44c44a0f93321b02506c1bd140b15ac3904a0393c626ec3b24a018a42149a4ffc8030ea527f64cc897e93f70fa44ea46ff99061bfc64249f987d21bb24efc34514ea0d1a4d9c8890ade176225ec22d096a361425e853a8f67144c2f0840e8d271ecc349460192d2180248ac7b710061fca483c09b13651f8e1f7840e85830b0415d47178c261c12365caa313e118064f886b280af015c1a045f98abe087a2d2c55f0433269410c440185b21b2a1fdc88f06de1aca1c2c7ab0b4904ae3d585a4814711843614057940e04ac02b809f05ae26541ff83fb08021804504855f0146157c16b89e30ed216cc16480d30bf1028e051847705b61b3c31585f881470e1448182d10fee19c405187750d9d18ae3ba80d28c030b4c36f40a3934a157c2c782270e0a18cc30b86130146064a0edc5550ad6169a052c6ff037d015e50387d90b1e0ffc1fd8401127e1ac404d809d013e02944ef87750ede1dcc38b8057127e10041fd812b0b1e0ffc358809b014a277c3ba876f0ee61c5c04f843b035219c427281da80af28244de85cd036a096c0ef80570dbe0fcc0a786e31222244c3f145cd8abe269430089bd13e20fbc00084e50f8618ac46b88870e521acc45585cd0a05076e3e183fb127e076c1f9822f1222277447389e10ea5076e4d283fb127e26d44d589e10ea6245448387dd03b61b8c305844d118a10224f0c631050d1c5e3ec89a50abe1b3c0fd8a09043605844de860106f205544f882510c2e0fbc359851f082e1774443871693bf0fec049843b025626942af858f127e050c0c985df07de27843fb87b7120e1d4a052c3fb012610ec4d2855f0b1e24fc3b481430326177c1f780a513c21edc4ef8752910f22344438364814b050c21d83fb127e177c1f785c10b7a1edc4f087f28147029405147178e2e237a29ac3af09aa14d24fbc681066a06fa445c92712460eea19acd99066a366a399c8110e6509de445827693e3030c06382508d671acc35a496f81861ad2051c0a3029d20fe7198e1b107e1b0a3accd991b361a043ac83da92d30304062825091e3155435747fd8eea07ea369c0c1018a184436947f78f5a25d23f1c52510991bb63d587bd09e1197630b89950f5a062c4d1817f82fe1d4a30cc7ab0ff9144606380c507de177454486b288a72a4c2ee425f8f7a1fda128c5f711c20ecc3db8621039d082e1f785ac83cf271413441e183d2073a0edc91112fd05ce3a98173109104ae095834083430b0c1a2419b84ca0d0a0c9c40f006a09fa09ac2d70dd904ae1ff83fb127e163c04989990abe23c416b820b03ce24444ee89d912d204ac09a836b069904d60c9861701a21f3c382870709ca1dbc3e1822f0ea604d40cd819103420fbc50c863110fe27c4141419383c225a448989d913ba244440b881905ae157c4cc809f0b1e0ffc1fd8401127e144437181df0f9e281c27287c304a208bc46b87530cba066c09687e30e0a1c1c2e880270ede06840df8453143104ae478820b03ce25a44ec89dd12220b5c2af89990256026c2c783ff080224fc4b781db0c2e03443e787050e0e13943ba876f0f8608bc0fd8753026a066c0d0821b143211240c9861883b7281c4b788f10416079c4b489131222205c40c82d70abe2664095809f0b1e0ffc1fd8401127e076c40b881903be1384371843102b61494426815283b71f3c27287c3069a223c184825f03b6149444849f1806a16ba229c1e90891082e21a8a0683cf23c416b855f1332027c10583ff07f624fc4fb81e703c20fcc4de89ab136a2824338845309ca1f0c4fc875313e2185c38287730ede18c414349f1813e157c4788819102e27dc10583f3137a282416b83ff0ce2114c3f1858f012626644d589b5127e13943e181e703c227e43a9825107f610045038027029e17440df803503d21aa44f0877313e11f8e3f1843093f323c416b83ff09ca09444de8a09096220642af899907f624541f489fb0c2e035c38384d101e213941a68235061627e24fdc8f110320fa41fd8401140e23bc0aa8a090abe26640ad85c500e2071437f87070c1527e637f81c493ef25bc20083ff0256157c4cc820b07f624fc1f989bd141212c44fb820b0256157c478881907e626f450483e9140e1b3c3ba821e93ef076c50349f58ee627ce3b78a1892df23c416b836b069923c64cc820b11e226042af809f07fe0fec49f89d7135626d44bf8a091222276433881a504ca25bc27287c30ea627cc30b87050ede18c414349f38b1e024c4cc88f1041626044d589b513ae28240d2896f127e25fc488809f0ce20ffc13284e50f861d4c00089d90d1207841fd84010a22157c4f9855f1332107c4f0876f0c620a1a4f9c1bd11de053c01a86a913e318c414349e182860a1c22b801f012123c61058999130223c4105899913ae28242af812b07fe0fec200893f096227c44888a0703b72824106809f085210e410a86cf13121dd410287cf04ca089c0a184e50f861d4c4f0828703b6115c07281ca93e3) (ReplayFast.packedGroup 6 0xf743258d330e1e023c29f89ed18ca150c11c854b0de63294147881b1a82154422e89e90aea14542af896d05a636bc49f808911ea09fc3cf803505d2248c1fa85770b021614158887f06ca1bc41d983f708221474525848b13de14846bf8d911b4e1f543c48e1f1c6614c41d783530cee0dcc26a852f1c5e386c703837d0ca2149c38f88790e9e0822174c79f0abe37f44cc87f70da60fbc0c985af10fe0d943c98409106620e437e8d9b1ade32142a385771afa27842c08d911a920ba2260ce670982024c1a044c19412326468f8c0b0e1e023c29f89ed18ca150c11c854b18de2e14146885913d6318463b86f3194a0a3c40d869d1a6634fc2a884c10ee60dbc04d83468ee72e146058b990db20b8a34ec295050919be47487b711c10ac62af89990b5e210c2f083df0daa238420887b707dd022668f8c9918de28244ae857f10b227ac6308c7718162e6436c82e3115e328413a8d270e1e023c29f89ed18ca150c11c854b0de63294147881b1a82154422e89e90aea14546d783dd1bfa26647098d851c76108c04484210da60d3414280af06ce0c3428e8a4b091627bc2908d7f1b2215f42d085810faa16143c48e1f1c6614c41d783530cee0dcc26a852f1c5e386c703837d0ca2149c6a4871f056207a40ca8299183d192e169836b069905e64cc897f025e28240bc8629140d05e662c812f141231bc16981a912ba2e645c28d1f193215fc42c89eb18c231dc60586d905c622bc65082751a4e1c3c04789ed18ca1bcc652828f103611744f4853f0a8608e42a58d410aa215d43258d330cde157c4cc893f069a09fc1a2888f006a163c3548179124e248c374898682f306a44ae855f0d52266422187f70da6044c1f781930b5e261c3ba877310fe26d40fd869d043605e43d8811f0d691ba61dd836310fe16ba337cc0b0db20b8c28a8daf07ba37f464c89991a3e384c6c28e3b0846022421086d3050a0d340578367061a1474525848b13de14846bf8d910afa16842c087d50b0a1e2470f8e330a620ebc1a9867706e613542978e2f1c36381c1be86510a4e352438f82b103d2065460f89a88c970b4c1b5834c8b9b042c50844c18a2a22bc68f8ca1128e09d44f48d270aea130207dc55f0ed216b42d4803501f61734211827e8b9b26943fb898a8b6f059437845358abe1da44d28917123a1f6c21187050c160fa42c9886f032616dc3b044c5806a170a061c0c90186031c37444c19b0a36bc26289ef107a122c28e8c83190a19940ea83370982192c6b78d3b10b634ca097c12f13c6283a24ac2b51c3d117e1b5834c825f283c4cc89d705a628ec4ec8d85127e04bc22f84750362193429a834488bf26644eb82d3068a24fc4cc89d705a6361451d812f140e043404e809f071e125422f4535883a163c3e7879f0b99117e107841d05a60a141a68095015e0d9c23d824f14d504be4cc86b7137a275c5078dfd13e2117c2af8b990afe1abc1f789331a3e3264605870f011e27b462c8c6510b227ac63084b7194a0a3c40d855f0d5e0f741698daf0a7e150c11c854b0986384c71d890f0dda281c60f872d0d06142c6468ca104ea349c22e8d4113d215442ba812f035219346368b8504de26a41318d530a6904be5038683183e044c2af8c990986347c62c8c0b1c7609c45c284710a3a122c41e89ef1afe36442be85a10b021f542c287891c3e38cc29883af06a619dc1b984d50a5e38bc70d8e0706fa19444d48c6d025e08540de842503f6036c33749339426281c1f4810d12361bb421181bd084a1494426824b0a1a190c49988548a6b27bc6bf86511b220df42be85a11c0e16043ea8e1b0b0a14d2337c7750b61058604980330cde05843c64a6b840a1f42534cd47100e3522533c7750e09292e605883d0916147428a86d905c51c7e6a38d4911661c7a41ecd1f1079266e28f87288f3f178c3b78192825f04bc5038705042a1dd40fd43d98afe0a341ec8b848e5b302c5038c1f0d06292a0c8c20303210ce64f7879f0e5909c60498270866336646cd83310672285a0c8c033133505fe0c8817e94cb3294147472b8e562602531c09f04ca295a1dcc6b307de0ee2530c03304fd297e126891c809b013401cc0390f31297661d89ea94b7108c48e4a578bd21f3a52ac11501d92556132895494a71d6429d4a4f9aa227ba526c0330f19292e28283bc949309d46934a4792362aac48f4a359a66347c6c2851d09161cb44f78d790b4236343ea87891c3e38cc29883af06a619dc1b984d50a5e38bc70d8e0706fa368c51a86508a6b1e247178e1f0a5e38cc29885349283123432543d19a7e15441bf8d1f1b0a349c1e88d3b1b32366c325887d1282351a323c5810faa191a4a0cd3f0aa20dfc68f8d851a4e0f4469d86811282192a260cd85066e1d646aa857713d216046be85851b221302522c3bd18c5290e5cc86d908d527e633389f9049929061de8514947f0b0c17c83f8947b0eec2074a3b86de026c1a145118aca144251cc52f146f13541b94a35981636646cd8681066a21f40ca85170a3a122c517c5211286149a516c6f1123928a66948d3a8d3b26ac1b289e106c61bc434e4a2785860d32512c51512e5288e6a889ef1af128862c187ce8ca70d8c4c342e98ca60ba23c5cc630f2d13063c584c0943f363437d43f9863e0c6c12a83f8943b328413a4315877a)) (q (ReplayFast.packedGroup 6 0x22244f8896910ba0fbc4cd82d888bf1c6411344538ace13aa219c56b09f910461f78453022d0fd61de850a852b316438642318b1e07e20ecc1551456054a0b9c23113d503ee6a989ee811303ec4f180fb02ca022407d81d9094205cc14a43739162291a14ac58d0ed2157c4d284a1127e06a40d782950b1a1da42af89a50cce1d6c50382270286294410a81c3132601dc3a88721049a0fa430e83ef039e147c2ee4295922e1c143b0860b140e086c1f48a510d2a13f20b9c7690abe269435687050c1605ca0ecc7690abe26942508a090d5a1c143058172835f0b4c51d417385a61dfc0ec858d11b209341f48a3b0f4218743e183fb0cc60ee2092c1a7024904560688c8c81f7022407d81730ff204540d287cf0681045604481730ff206bc08a87cf068106be07d808902e61fe407687cf068105ce0b98093068105ce6fe8e3b01120dcc73380fb02e60f2414a8999130216cc0d789d907ea0694531834087eb302c387808f0a7e27b462c8c650a86326411c8d1f0a962e14146885913d61bcc652828f103634cc69f855118de318463b894713d215d46d78d8512ba2e643b98a07183e1b644ac86831942292468f870d0916148441e89ef1afe36442be85a10b021f543c486451c0e0df432885271352351c6a48c83190a200c21943ab940e307c34189a8809b013418f434b85860d2a14ac295050905ce1b980fb0abe266449f872b12fe260435b89af0e4e1c7420b82270c161dd40b98295050905ce1d5809b0b1e0ee421787ad07d218740de85250bba23cc2d1880102e50eae1d5810d140d03ee1b980fb14110f7e1f784250b5d022e2bf828d01162e121eac7730a2a28d214cc6d905310dce044837307aa043450343d58792157c1ea8a07078b06a41d4821514c607ec31584e0874f185c45d437386e60b4c34b437385a628ec68f8c9918b22e14146885913d631843cb8ca104ea349c50484c318da1dcc28a851d091620f44f78d8518161c3c04789ed18ca31ec6488ca5051e206c22e89e91afe36442d0853f0a8608e41598d410aa215d42be855f0d5e1b645cc8089078a389c1e4893f1c7626941b98441140d0dce6998daf0faa0a6c5038683021a307c160865106fa0ad42c38a0f13ba276435b837307d2243c1d3437386e6347c16984a11932302c7038e091bfa1fe41ef8d6f097a14a445983f486e738847198531075e0d4c33b837309aa14bc71784110abe351c6a488b314d21c7c1fb880b10aa15942ef84f913e5104615f841105a612841d0853b0b3e37f43fc83de882335bc25e84890b3e1a0419a87591bfa1714084841d0e861ec21fac3db0a750f7e2dd85cf04b50e9e313844c862f05443988a6685d3382432242c19a3e1b6414c410b821626220ecc5690e4105fe32187130e221a8a0b2c9e313f905761bc84f7039d05164cc841111be05140ae8416825f2a44109411f8a7a073a07dc99913ad03462618c6e811304bc504808913c627f40688629140d034604489e31332261c4da89ab13fa24fc3b4855f05a61c24382814308be03ec20e8769127e16340c9816501a22204142834d006e18c404a80af06ce11444e58459000a0b0207dc99913c627f4169855f0ed21c243828143130e26d44d5853513f21644217811f02fe108c3b480fb032621fc2db417f8abe1da44da89e313321fdc3728317039e21fc142834d139e203444786b50ef218cc1b183650cea16c2068c55f0ed216a426289cc8113022420e8a6101a105e63db817f11c103461ef887f1a3e302c387808f13da31646328c99025e2e14146885913d61bcc652828f103628244cc808907ea34cc17489d913ba31bc0bc8e67127e26044d581d901a1056606d891a81a326ac2af841d133209fc1428341006a00b41fb858f0f3e1ba431887530f86230c378891b040e044c26787b102b20fbc0c987750c7a03441d38265088a1f3a0ecc87f1a3e302c387808f0a7e27b463285430472152c69f8551170a0a3442c89eb18c231dc4a389e90aea36bc20e8d851c7623fc01b82850682163c04d879f0ee618c428a88af1a92328413a8d271a7635444f78d7f1b2215f42d087d5053612e41be86510a4e1484245851d1906321433281d503b21d640df8da3000a36341f78d7906ca064c6b786fd107222fa1efc12f011210741fa8d3305d227644ee8d1f1932302c387808f13da31646328b85051a21644f586f3194a0a3c40d817918de24fc1ef8999083a26044d5855f04fe0a141a080350b1e16bc3cf85e5077618c43a987b711860fbc3788611040e056420b43f78f6e27fa1efcd1f18161c3c047853f13da31942a182390a9634fc2a88b85051a21644f58c6118ee251c4f4857513b2277436c855f1cce36bc4cc8d851c7623fc13f8285068200d42c7809b130216bc3cf8b990ee626ac1dd8631115e352465082751a4e0f7c69d82071aa2133c4f78c311afe36442be85a10faa0a6c25c837d0ca2149c290848b0e1a307a1fac29505090ba60bc899912fd0ac66418433190905e6044812f1412129416981a913be0d34142809d013e02bc1b38095071e11e4127820d021a281a052c1d5014902260978e1318b238ec6fe83dd09820b4c4c28d1f193204bc6378a0918b205e40d4895d0afe21644f58c6118ee2e146058b990db20b8c4578ca104ea349c4ee89d91c76361470989991bfa) (q (ReplayFast.packedGroup 6 0x23c6338c7b118e299462c8c610f2e2874413800b0a860acc6998d3f0aa20e6c1e289a509860f746fe802b05c2384c6d7864d035e2e143b98b9900ae1b642af82a10a2a38ec694845d1a76147440c881712ee0a6468f8423183e26a42ba88f71af613f40798d9309c615f441785811ade0f521cdc26300560b84503805707360a741a6439b85c219342af8b85083a31646d78c9918da282469985dd1b0a06bc4d28b990ee60a8428a829999321a0c60583d90a1229745048c6d0e1e023c6338c7b118e299462c8c610f2e2874413800b0a860acc69f85511a52117428e8d3b0db20f141ee8e3b0986384c0868d1f183e0a642ba8d7b091613f46c9837d0afa16843ea829b056a161470f8e330a620ebc1498a370a5e38bc70d8e09057e22cc321839a8bbb203c40989c50f82224407989d48a47145c16044d18b1e1442160c4c312e5098e50484d11932281c3418c0b0e1e177460f8c2714ba31646308797143a022c39682a11a52098c2208d331a7610d471d8a0918da023c6338c7b118e2994413845d0016150c1598d410aa2147426188111b0a0b5c7338daf058227644ee85dd1932281c3418c0b0e1e307c6138a5d18b231843cb8a1d01161cb41508d2904c611046998d3b086a38ec5048c6d011e319c63d88c714ca209c22e800b0a860acc6a085510a3a130c4088d8505ae2b047338daf021a28ec20e8b9902c22e14291855f0db203ec27e8d910afa16843ea829b07a2149c245837d056a19147048d1f057d0b066fe8a3b173226145c2852301f613f46c8857d0b4216043ea87890c8a381c1be82c1091513464de845487a335244598a690be20e6a15fc2bf0dad098e64c868318161c3c60f8c2714ba2824636808f18ce31ec4638a6518b231843cb8a1d104e022c39682a11a5211740058543056635042a8851d0a2a20446c282d71582399c6d78e13137a0f7422a8913120238ec1e884c318b232643418c0b083a28ec0b08b99170a1b641318c0b0d0632646d78a3b173210740b08b850db2347c13743d19bfa1fdc1e8869e84df26a413780fb09a117762ee8a088057015c01545dd8d7e2664344808887371adc1cd43d19a6634ec22e8d410aa214746c28d1f07a215d46b784fd074236442bb85a10c8d058608681608b9b189439888a68b6f1ffc2f845b3817e0f6a2d7c7b711c516a63e781348adb0aac4e742a198da15b4504427b854209ea28cc52b0c5d07de3a184e681a3146406881f68227015c08945a58ed2089a2d1cda305c9164e3e783a88b23224c0de458b8236215a2bfc8271a7d13fe2af87690285138e0de860b1169134627e848b14350f562c283d488ef1814268445f937a0f143bf89690d6510ce4dd89d285270a4c15b44018e621c121e2c6cb01850e6e19b83998302139a1c2c7cf09fd0c3e3cb8a1c85bf1da42d241db81b214120d9cd5509f105be16589ce8227044c0158089036606c42af8433140e043416f83990b8e1f3c0e986a502de1a9c0ed42df8112044c0158a07021a10cc0d884770afe298c118c5e904b6074c35281bd02de1a9c2fc41db84320fa41c281bc8227044c4f1802b03b62824118839907361f3c0fc8215140d08c60ed855f005628245038a51021a0f120edc089035e044c4f189a50ade22244b686b703b61ed4430885c83b7157c2b783ef080222241a7851f043608c4394415f821a1b32089c113011226943c08a090c52281a089c93f0112044c2bf87690abe1d9444185f9044e164c0af81db0499057e4db8995123a1d844938923115a057c16f830e822702243dd8a090352157c49f84e30226281c1d482150b1e07ec3ba845f0c5a247c211892703261e7c2f2830f1141138e444855f122e247422f8927124622843b789ad136e0c3c1b486bb10fe138c31882848aff1f6c30c4575949e03ec45985210f1e25ca2b6cc59098628922a5cd931b4d0dee1b5837a8a93282c37e89cc8a8f06c40098952817b02e405e88468a7f1db42fe42b38a920aca11cc239056514d62a4854a85430d4c150429386a60a4a28ec9e90ae913f64f48d7e89f327a46be426d84da27b2047c08f13d90a3e653828e89ef30f44f544f5938e12c450444eb93c6261a273c44b0f6104ae407812a881b108c4f24279816609e2062c0c50f990e061c08111081a1ac21c8c3910b9913562a986ae899f108c44e44c58dc2281a182c2c50609012629580488917194425943a781da0e9c37b4295852a122a0f3c62703cd1306018869085232204148410f8e1a122a014c10f005112e6286840e88e716046d386c286ef184438242df86d221fc42442db85be0b6c1c785cc85bb185c31e402b8056280c0444275991a146208ac11512b109c643f86f0843b0b2c1a241f788e609d2098ca090c4e13d2015c02b011226ec324402b940e04340988203012609c40fb81b102de00ac16e41598f8227ea098c089137624fc503810d043a085404481a903f61dd44d2855f0752163c0ac87c10e0609a433788e107de16c425c810d01b604c4335837709cd12e622f88831146246a22fc35b043e0fa20acc9c50ada117c382894f0d46235c308860b11461efc1f781bd0b6203740ac421d940e0224260810d097208740f981b100520b6c1a244b98abe28244e2893f0d5e12e42c587c111221f6c3e344c19412022449f809b0b1e12e62b789c50f82) (ReplayFast.packedGroup 6 0x33c07043bf8906091c47683be805f06fc2e2802f0f191e5612482470bee22da2bacd3b149e15d46a447778dfe1dda1e8ca0b1ae20e841e844a1847a2852176c4a105d91e4e03983268f030b2c2dd42678136099a3bbc4c30f1e2824001895f037d1836503817b146605f20f0c60d03c206523b9c25b08f11dbe0868a4c8cdf24fc337476786de0d2a055c9990abe1c22037c06f014e02ac50b474f858e25fa3a1c9970da91d0620986f48e731584113472b885210e450b472185a6226a36fc2d705861b7c50546998c2624a40c7451b934e265434c82cb1415092e28d824a8e3b24fc21947178d9a0cda389c93f122d02e605c80b30d8b24fc3624575949e15d44018d468e230df41d08da282571f6c095470d895a2552380c94b111a0d7a363ca07086a1b1a37ec0350b6108461b6821087f312941fc46f781ae06040ec454f8dc627f2119c54f0ac608ca37ac1110d611ba6124827e83eb1dd43b481f484db09b4618808f0e1e302c52c8c328b2b1cc44d288b48a931c042a4423184ca08c2235c24d0b290abe157846a8cc70abc331415981660562323c647140d093e209824e8dcb1dfc46c46e18826296a36bc8111405114649f84508dab260c561897e85231ddc1484009927e00222a3c8131409003e0078546841b06a41064019803a00640ca46cd8046007c0ca46af940e0434364465384361dfc0e140ad815a053a248c4910ca512c63578233141201dc10a84b10385017602e89388d9724bc35d46c380ee0c9a356c23d14291a8e309877111051a7e4c7890c8d3b05ec346893a846f08dc47c40a39c5e399c051463589ae18d2348cdfd1c0e1a422b3c3ef039e159c2ed4697932e260a34ac12710821ac2348ce1307ba20fa0bbc9970d6d00f601e81768d1f027404f87cf09ae08fa263c559098d07ce10b867103e5056649f81588d1b05ec01281748a0309742804689925a00e417b467b8c26265c0c742f585ea15843eb4677932e260233ac6130ece1be2162ca0b058a08ec17a466b881e16c42b082ee8ccb1f0c3e08318890f282c243824705ed094e11b82528cc711ac50e465f9b4a0df232ec0f10449194630988368c9706fc322c0510c890e6e32c839a8c8f0604072817a825301540df40538252197c0e7404180a6010418d464580aa0bca317cc610de631f4463462b8ee21c5a2cac3e90b2911ae1468539184e2974631846b0229043e06088eb021e1b5230ec5f90dc518661b582c30699043e09988b681a311c4068406d98de043a033c06d00ce0712302c31b111e1fc22fec7cf0ce200fa2f8c7c111121fc220dc41b0d1d1776165889a8bab26f42b287388b9b265c3834527842e19c40fc439b89220e6a193ca0901de0c9a271c7ad12c11276494849c89470dfc2bb429192620a4224ec60f11d61022174c22305d111ce41188250ebd10fe3d5879a86b317dc45d87f706b110b63b687e2882f26644bf43e18bb62a5c2ea43db8eda21421ecc12708050f5649488b487a3349c22e8d4109f215446c8851d0afa11ca1cdc20914310b361668a0c86eb1a0c52e40458cc60112174c49d06e9011629580450ba50b9650484a301de070a170ca0909461bd2150c79514390a76209828885332694305855f0ed21c12137cc8d051d098e313889f1146238a127c423148d08c62f481b482c71cfc21e416191c22a8c46e41139032214a06fc77f0d6500ae4de898c8013044c50380df141200ac21a8009103203cc1f48a128227037c6d78a0700561104699843500120b5c51d8c991412130c6368c0b0e1e023c62c8c6518f6324453286830116142452e8c610f2e2874413800b0a8a0acc69f855118ee347c4a3851d1a4e34ec5cc86bf1b0a205c40c89991cce38ec08689bd142611541f486e313ba276448d8525084605845c287730abe1b6435b842507a20a841258a4f0a42143427e852707b615e46c8848b183e369c1be82e5057e0ad414d82e881bf00ac5048a07086a022435f81128057015c06f802b1412002407987dd0dc6284a079c977122d006e00d8019003a19ea06fca09098631b4605870f011e31646328c7b1922002c2a28c9914ca0acc01588111b0a206456082d71b5e26f47338e130012281c08686830116142452e8c610f2e287441380df193228242618c6d18161c3c0478c5918ca31ec6488a65140e1a0c045850914ba31843cb8a1d104e002c2a282b3005620446c282d71b5e399c02b8e3b1a3e107451d8d2702c22e643b9845d1a822e1436c82a10aa2123428e826f183d037e6fe83dd08aa284c4ee89d900ae38ec68f8a3b1a4e0fa422e8d4112361544211851d02c21dcc2af83d105422502016cd550a3900261318299140e00b450480f305c228ec3268441086a206440b897112ee00244d286b70abe027c04e858f0b8e295c0ef854707d206f430b80d30cba247c06d80df082e1dbc1f783df0e821ca443f888d0de100261a1888f001211d408682308013157c0fc83e104361dd400485f9044e0fa40de84250e821cec48f80df0e521794378402d81e6098c14c8a07094226941c182e1087e10b4528810d083a1fe42af829d0d1a0d0c1b3824f08f2096c01686a502c6173214ec09f0f9e096c1c3429984c6044a079c26300560b84079829d069903ce0158a090bba361464c8a070d06302c13183d90a1229745048c6d0e1e))))) (q (q (q (ReplayFast.packedGroup 6 0x7ac2cc89bb0e6e0d6c40e824d0cde073c1f785590b622224134856701e214ac06a81750642133c0ef830b088907364f1874313c60bb4178881f06c2281c1768087059a28244f189bb0bba027c0f881eb053e0dc41b484810c1a03a40e687ce86d30dc4176829f013e281c1668a09010e07c40f781eb03ca11e424b87d110e2183407481cd0f9d0d8644487c1127e147c2f887f307d220340ef8285061708ec3e742f193761cda176c09b141609dc1768a0b132a282c408884a85db18dc3ae873285c3268c3af88bd08460532145c28b140d04b609688b681f303e43fd42cd937e278c16686670cd20c8439b42cd93c61b92145c44102e909de13b8611140e07bc0f589e30ed2265c3a181770e161d34170427791d624fc21941cd855608ec2f5834d05160a120cfc61b08ed04a629580f10f0903762ad819e81a3179444285d8812f31640684087813e027404383e7132e26ec4c640878136027404f8769005607c40f781eb0b3207944f187430b8e021c06e8277084624a40a785530252025c1b0824c825300ac4f1874303ca07c404e809f0b8e021c06e8a0b059609dc1a6842312521b941888128829f024c0f8859903ca1bf4222814f00f20f8a094ca0b0596024c3b481f103de07ac2cc81e5039a0a1c01b812884ef00ac4f1874303ca16640f8809b013a027c2e3808701ba282c165834d111e09dc176875b059a0932176c9e308850b362b585d884ef026c0f881ef03d616640f280010f9e110c04bc05b00b2282c165834d111e281c3ad86570bb2175c31e80770ade14ac0c187c900ba28240ba809708ca127c3e8864505e21714120828481bb026c015827701261da42cc854709b6103c440887f05b603741b2877911b20bb43d5824c81bb26942a38409117a182c3d582cd049a037448c42db88460b6a043c2770bbe17842f185e5010e17dc4d28309124e248c3788369136208243a5866f07dd021e2f285e30ed209dc04386f113620c2c33783ee810f17842ef8a07074617842ef8997010d0e8e1f786110f210c2e4ce86110e961c2a13bc9c10f0624f413b40878bee282c36a897511761a6416582490c2e18f41a682850302021c344836d09010c264d287f711fa1022176c9a50fee157c45e863906ca104407a85f70e8e067a094c4450d7a02142b082ef08ca070c0e4805f0251073650582cb03e207bc0f581e5047609043e7805900b601740138155039a1194035864a85b7024c0f8859903ca2724207807907c6103201dc5c700760b9211ac8710c79068e1f48712805707c40f281a30cae281c015841d0ba100ae0d18a070cae07c40f2802b030a00c4312402b813e00ac04e838f034619a4333823513c6153a11ac3a51416091c24c41a38126027c015809d09ae07c40f5859903ca068c11a82db13c61074176887b029e00d43b4876b0abe1bf444083bb099a248a176c41d14160b0c1238419069a00dc1b3836d09320e8c242863d0ae50b6e0f281eb03e200ac04e809f09ae0e3c0d189e307e6263450589a7048e107442f8498847f0dac51f42358056027404f84d713c6129a112c4f508cd068e4f184a7140e278c2e884cf0c8e1b9450441998cae0f6a067c41d019d03864af84bb0f1d033e2e885cb05f200c4312405189060bb2015c1ef03e2038406787db0fba281c3b48a0b048e07ac161834d0056077c0de84be80571f3c11f830905fa0c2c2dd849306ae10744d385610e1200ac2dc81c900a208d2067c1ef03e2038404982250ed21404505824713c6107413f8035050e217c2cc8a070586033c0708a0b048e278c0f881ef03ca195c12685d1000212643e782db1131033e3d2876114121de406787cf047e24fc3e189db12421d4c2d5866b0332068c40384fe819f282c12380cf0b921b7424c86170ac22742280ca0703ca07bc0f880e1044a282c1618247083a0a1c42f84bf0f9e08fc3e1893f0ea614044f187ae8a03174436e849908ae15844d38769028513fe1b18898897f26e408582db0cb911fe01985c2844b0384112445389060b1c2528478888b1bf413f440b806a19f40a7403d940e061401e42db821617ba122c247092508be50582c30489089642d8a0a8327102c02b840281c3038404981f103de079404f822503261da42af8999140e042c3e7874509fe000450382db0abe1da443d89e30eca206412688d90f061de420e8445047a19fc117897b1395067e2ef886508a5064e070897112c6024c43d89e303de13d43c08225013e07c42cc81e50ed2157c50382db02161a8423c87cf01561d1427f847f033e152443f8881069a223c20e8445047a1ab43e1879f050a064c4e58803010e12fc3c185bd143224dc3f944bf8bfe18f41b68870844b28244de8a0903e207bc25f89b901e2089436144bf94121dfc04980e10ed2157c25f85010f9d1b0e3b489e310a6205c507467f862619fc373450185a6107411e8501139624fc1e245c18dc606f4361886e89430dac1a640e1812621ec4f1809f03e207bc2cc81e5083a03844cc8a070f2e1f3c13284a1047a11143e1893f0fba25fc3d886e311de13fc46c82871392174422b85c10b7a1fca070c09d013e07c40f787b110f6278c07081b50f1a1b9450444a1813e099425087ce8f63278c33486670dc626644bf479793c6172426e8a088f1b172450340e1847a1c4c02b8060819f) (ReplayFast.packedGroup 6 0x16641f780c300b604a41ff80bb0a56176c03b8a20817707ac0f88a0701760d540cf80710b8a0a9412a8132833f021c510412993c6021c2cc89170eb604a2061c1c302a201dc29585d90f0a030a0cec7f10ff614ac26c809b07de067402d805d02ea01dc1ff80c30bb106763e78079049e115c143413386d60a8a094c5d9020b01dc51040c38eb6245a059c92906b901ae013803b00d624fc47488eb13c607c40f781eb0b32026c1f780b311ae03c40618151094e14ac1ff8174818723a42cc809311d6026c06f8a0907de281c4f181f103de07ac0f280f1084e054413885d90a56147c034875b0eaa05d42fb84cf029e156c11840b387920f340ba852b02a101ae4f1802708de1a5a01dc03b016624fc03589bd141226d44d584f5013600ec50389e3004e07c40f781eb0b32237442083cd05160c9c2958151100a187c2f2875b145902ce49f88e280d726f4049809b0076281c4f1802703e207bc0f5859903ca24fc46e884107920f34193817500ee14ac2e9875b008b07f448e403b8076024c0138105127e03c44f18087005607c40f781eb0b32079404f809d013602cc07889e30c1a011450482710bea070c03580c3123a0ffc094868d0d3a054411f80050bc2177c50581cf02661022059c0b302c2189c29f877f0792171c1768175033a0b141f440b381e2281c4f182710166199c32b82cc816703c42fa89e304e2281c48e83fd07fe05ec0ba869d00d614ac00281510fe60fbc202819f026602cc45c814104920a0a061c75b0c3e04a43f68a468077024c0138105127e03c4503808703e207bc0f5859903ca24a4493892300761d6c3338669120a026c176860d008a06040c28a09047e109c50585d9132a1b8c1dd84ea8077009c49f80f113c607c40f5809f013a026c01d89bd02c2098c3bf88410792171c4be81a3058a05d201dc0c30136027c21189290126009c082893f01e2281c4f181f103de07ac2cc81e5141209c4034842703fa238401d83f304610bb650389e30fe214ac0ba83c902c209c4166c0b300d10b16295810683fb24a44f18271140e01a4002835f1246108c49389ab0776176c2ec852b0a3e1de40ba80b304621bc41ff819f0f3a21fc0e787e103f9030e04d809f1246249c0138105127e03c450389e3010e07c40f781eb0b3218340c08185008a2824213823f141626540618a0703de07ac469803b1319030e47083bb0bb604a43f68916808b0dac50380c302c21dfc1e58045051505462eb85db00ee194a082c02708de278c27a8696804f009c50340c385860b4c16b81051415009e061802705a60b5c0824027804e0dac1a6410593c620ea06aca090b92185c3b4855f0e09030e013836b14160b0c1a640bd89ea12944c140bb81ca06043064027805607bc0f585990126278c01389290cae1db429f8a09017603a449f85f30e020f6c3bc80bd14160b0c1a686db05ea092432840bb8b3207bc0158093004e027c0f881eb0f9e08dc32b89e30a7e24fc25380010eda1d0437080d501e20ec406188dd086223ac1f789970f36154c05d40d58cae278c37082710b8a05f429587f3132e19d43cd809104920a1a05ec929132a0a443d981cd06b221fc20f836507d2182445d40bb84921112013c93f03d607bc2cc809b0126278c01380d504e207c40f28069046e077c059c9e304e202f44f18271017602cc1628005004600744f182710bea1c043ad875702a2147c377810500ee140c50582c30e72242a082ca0913c60c9c0e184f50bf612944708105131a239434f85d8858b1b8411889950dc615542588986817b0fa405e824f046108de04f87cf04ca08da05ec3e90fe202f44394231800a008c00e8a0b0586090448584990ac2269c3b481430e0a0fbc30b86fd029905461188a0880d317d44f185c50c7a01a40df803102a2093c37087db04a60932138ca0900e2070c27a84a50d2d094e2fa8a0913c6171431e8069037e00c40a886e10eb605f42958231820e187c2fd81c282731f6c3ee81eb03de17d44f181f10b320794254813905a21c8c1298a0b0d3a170433382ec827307bc3e781df06a20fa430b8769132e154c38240d5804e00ac2cc81ef010e026c4f181f103d626f422f877f059a1c8406a86270c421acc002813907d215a428185d3141614ac39183b502ea1f3c2e285cb07a60f3c11884cb10e908c61a8861713461da438287a90aa6214a09cc09b0b321dfc01581ef059a1884359862701aa278c22f8027013a027c0f881eb03ca1fc412783f70a560ed4140813909c2265c3e786c10002005c13b8231141609243fb881913461034235402781e2026c049809f03e216640f289e3127e1c041668a0901de039407488dd01861f3c13288eb11ce0fbc178875b0eaa1de437080270c2e2544162893f0dc2103c01a815102b60f64389891d04e210aa162ca0b047600dc11d82f90d7a1112013c14d004e00d437e840f0ac2282c17c82c485e31f3c000809b07de278c2cc86b50bb2158c12688d8859b26f43bf80d511c50aa630b814c84ef08ec11840d591d203520e6c6150551035647586b2810f278c1668a0901aa021c0f78277059a281c06a81ef03d60b5c0e68311069909de4dd827685db133c0aa81bf053f00c40c2815082ab01a4035815484ef25f428d8986839b278c172874281ab1da44f18277039a024c04d82ed03e2)) (q (ReplayFast.packedGroup 6 0x19c407681b48207032437740df8ee210da06ac62f14c9030e090803e8177216c50580bb05ae0b4c0b240bb804e223c1a640b3840a108427640838aa215744c88d3e80fb06d4164825880f70a34282407982e21fc2035c07d01060c7a034cc2714b901560d4815e808f31ec6484037808e015418d4027804e1edc01b8a090b32026c0bb80de80bf278c03c405b8da2078201bc9e30056016c01385990136024c01b81eb03e2017c380876d013e1ef43db81ef052201a440c806b076210c2035c7b3132a03c446488cf0bea1df423986ef105220b410481cd0d961e9a034c7bd132a261c46788c3076201aa01bc02700b62ae43e1803680bf2ae405987b7140e117c3bf80df1196235418386c70c1e062426f852b0e36174a01bca0b058624a429f834d14160b0c0158a0700be282c05981ef03d61b6c07280e905f21f3c50582c3047617ac1fe803680bf0bd4124865080b7026c02d405d830a00c41f8405b983e09b4503868318161c3c6138a5d18ce2e6406c872d18c612dc005854300560f7401380871b0a37f43de8093170a290c36c8115051e0acc6d7805b1c76278c68f881b132e01ec043802b00b6278c0498769183e09b4503868318161c3c6138a5d18ce2e6406c872d18c612dc5c28a43022a0a3c68f881b1c7636bc005854305661b640138ab90e020f746c28dfd03e207bc0f5859903ca017c02d89e3013a027c01387bd0f6e281c0f781eb0b32234407785c70e6e01744f180271572281c3ad877f0272245a02ec8d900ba093447d81030b49017e70980971a4e11746a085510a3a017c3ad8779122e110c3f487df0fba249c4918d331a9234ec52784fd1b2215f42d085810faa16143c48e1f1c6614c41d78293146e14bc7178e1b1c0e0df425982990dc610ac43f849080bf2ae422f876913c61ef43db88d900d2093402f8553132e25c411983770d69017e39b83b31032041c07887e704e2093c02f407b9cce26344cf88d1012e384c1e88299103201e612681a280d301743de8ab90f6e23ac2fb83ef022e17643f385250ac61e740de405b80b6009c3db83fd013a027c1f3807910b6282c3b4855f00d20fbc0a7407981262e145038683183e302c3878c2714ba2e6406c872d18c6290c08a86d90056009c02d8841012e09b463384b7051e209c68f8d2708ba002c2a182b31a82154428e81eb03e21f0c6d783ff0c8e278c709809d013e0f9c73383dd010e36146fe8d331a7602ec0f581f100b6009c6d780930056166442083ff0c8e0ff44f18c1f04da281c3418c0b0e1e309c52e8c67173203643968c63096e2e145218115051e1b6404b8827013a027c1f3800b0a860acc0438d8503ca265403c802b132a347c6938d331a7611746a085510a3a278c7098e6707ba021c6c28dfd00f620bc4bf407b9ade13e46c8857d0b0216144cf88231b36369c3ea87891c3e1a441be8da31b1a35e45278069066d01e603c8d6f12fe20ac03d81e9108600d4311407b8056265404980270f6e1c040f88599106220ac06188eb021e18e44d189ab124e248c03d40c38b320fbc35a8755029d01e64ca8d1f1a4e34cc69d845d1a82154428e89e31c26399c1ee8dfd09f2267c6c888190afa01e42c081850b0a27dc6d380c50faa0cdc3c48a4f1c3e35e450f86908177282c6b883a1058613e42bb8d910b02369c2c287d50f12387c348837d0966293c6a38d490572101417c8071063213d434b407b8d762532034c02b132a278c3b486d305b6222c34b405b93c6009c55c8a070b32016c20983d90d2a117c0f281eb03de07c40228093004e2ae4503859900f603a42e482710ed2034c034855f046101ee04f802b0f8607c40f781eb03ca1f3c13282370bd613945058249132a261c46182e1134600c431e81bf02b609c202ec0bf00b9016e0138ab9140e1664209805b0d2a117a02dc093004e2ae450381f103de07ac2cc81e50826016c074827100d2265c06a823080b7104c1ec82d700561f0c0f881ef03d607943e7823709ca17ac1248a0b132a206403c815b00b501e63de83f10c7a00d430b89a308d623244a8406b8eda1d7c24e84e30f6610b40e7850f0ab622540de88290ac6169a02fc23104a50176060896e808b055402f85f480771bc418440398bee0582013c09300d600ec27a88e911d6009c05d803907de1fb4022405b84e21712022c09b010e07bc2cc81510bb6016c082403980d626f4504803b118213d447488eb140e278c01381f103de07ac2cc81e501360fbc02e87cf00f200e4295811702a21fcc3ad80e508ae0a1c3704039804e07942cc81eb03de07c4043806b0076230404d80bb11d623a41f7805d0f9e01ec03c809f04ca1f743ed89bd1412231427a89e30072009c0f2859903d607bc0f8806b0076230404d80bb11d623a41f7805d0f9e01e404f82650fba1f6c4de8a09118a281c4f1875b008a039406185f70a3e1b843f9880d050d01164de84f513c6070c0ba8077008900e62ec81990d6a01dc2b181e90632093433084d90dc2185c14380390c79030e3aa859903d2030c1fe8445006e15842ad890a81871d543ad89e3094e247421188a3029e1534330405d937a13d44f1805b00ba054403b852b0bb205d43ad804587fe011205dc06b137a282401d88c109ea23a447589e3004e07c40f58599033a026c50488e911d6278c04381ef03d6) (q (ReplayFast.packedGroup 6 0x26a20c5c3f30012261a0b6ca0112be1bfc4a4416798ee0952091cd270385032e50482a503ae0a9a050c1270d61014e3ed80cb0f7a13c402982d7068a0d34447802680a71f6c0008a07014228240d880cb0f7a09c42788a0b12ce014a065ca07024e028450380cb042a2822065ca070142059c3d587a914160b2c1a6888f068a1ef449f8249141206a401382770d9d0206694848c80a7028450487bd02da281c1cf8123035a032c49f84530c2e1d4c0c588b7116a014c47385f7082a1dd40d581e907aa1b3c311858d0e021d8c019819703d219d43b485590dfa044420980810b8a094a141c195148905b649f816c8363049c2c9416d8fb61ef407c888f04e2282c165834c81430a0c0048a0b05ae05b44b38a070f7a06841a6888f051a24fc3f880f90a5624fc505834d111e05bc0d089bd02460e7c050802703620a3c10d860108261ac2147c1fb098a1dd4145428d80021f3a145c4c704a10a0e50387bd00020a0c09387db127e1e843d18a0b059608741a6811501421f3c07c81b1132e1adc1fd81cf04360a263fe84c685070a0c165821d069a223c013428394161f6c37642778eea03e43f8852b060e09dc45288dd082603c413f813b021d09e617c86bc84ef265c37c870b0cda073a139c88f0fe509c600486ec822f163408b426d8826100a0fec1b303fa264469d41d780e2126c0eb81c8804b281c09386c9004a225a131c3e910cd096604d834082b3056427b8c1f00f5095662c8945033e130c6378a4084a71cbc200424b8eea0aa211fcb990db2141a11cc36b069508de520868284671714196833310e108c60cc86f284130824436886b039d08a62db86428427157c4d2862a840f347c0d981fd066e34ec366895f1a4e291415040d981b213dc60f81da81ab150406a40f382fa06642a186f301e507fe0108230823b03ac08e41fd9aae13e20f8cd5709f907ae6ab851c8107209c04141e1904e35020e6c81b0105070e40d8d408347323c147419f991e28720cec26d18c9002e136800a811f023c6324199811e319a0bec08f001505ee171850a82eb0b8c28a417385c6318a0acc28d0a110466146853881b303642844015802a09da017c10d005d025e15780968227205c08940ed823203b203cc4a500f1055622382e882a3185c2054051858e01420a6c2d30dbd04f640c88f0816b02d40ac41038182040a06ac54301a903ce532823881ab035411c40dd8fba0372075c0d90a7103864f184a681bb149413c40db87261bd2023ca0918da130c02340198dfe006436880e081171cfc06e407989ea2632004c00902a225dc40c881705ae01e4371846b0cd2068c1f4893f124200d43b48a070abe105404581e50689022e0a686171105013603f804c80f30a64004c34101160b5c408807903be281c06d8ac102a21b644bb809d013e1f3c2e387f914c6092430585f91a3e268445b8775119a015422689050011036e503807901b603ac06d821b140e01e405086a70bf103ae079855f12e224fc0a28907140e01e416b862711b62a4409e80550e2a03aa09ec3ef0a7a073c28f85db022903ce50480550eea17e2075c7750155036e06d80a10681036e2af8971127e0514503807901b624fc483807905ae236c28886b50229036e50480550eea17e2045c34100f2077c503808b021a1f3c209840300ae08f402b8249140e01e44d089090bf2182c509877505f6057c504408b83be0e743e7811b08ea07d42fc407990320fa403c82d701e6022c32681af1412157c40b84250dc625c44bb88190a4a068c49f88f712d219bc31680db124e0fbc1ef86a90e5221fc410888d110e0e6a073c9f70a75022e16b86e3140e04340e9808b0ff2096c07587cf0689022e16b8811158225dc0a886e300f203cc40c83e90db2074c68f800994121adc2af8dfd1b5e32640b98c0b140e022c60f85050d060ef43c58a1d141231b4387808f18ce31ec463828f104e241c4c285231a521174246812909fa002c2a182b3010614746c28d910afa16042d087d50f122e145cc8c59098626a4245837d1c0e38842cd810d1c760f7447b8e33084614c41d78293146e14bc717859f027a060427383170e7e002464c8daf04e60afc1a6836b1a65002638f8009057e039c0aa809d0b8e17a4531825b01c505561148d32827b26a46d78d85066e1d6415f853b1a6614a430c8d6e81d703ac1c340f3827a01e437189711032205c16b81550dc6074c1bd809d07ce104c07941558a4a282449f81551522084c48383e902f204541f784250bb5055649f8a09120e10943008114827b0e4c20986f5140d03ce1448a0680f31b8c0a889711582206440b8079084a04f203cc1a90dc62b0440c881705ae0554212852507d2281c0af87750156157c382807906d60d3203cc93f01e6036c2078633022a01e43fa41718abe1d1209ec58b023606a40e98a07042a057c3278775013a02ac1f3855f0e0a050c49f813d140e05c4358413d88260a2409e840107d21bf40bc8632827b1dd409e840307d2056c0bc83ef097223ea0b8c13d0d8d05560d481ff140d05464778819102e1b8c0e9843080db11c4160806c829f249426641398e621cd207cc0f90fe104ce504877f06f104a619c8a4e801b004c00682ab068903ee52780fb13221482090c8e5040d0456447834c821f281c0be851902f50416286824a81db) (ReplayFast.packedGroup 6 0xdac4cc80bd000e1fac150401b800a278c00f809310290016070810d13c6265c0028099022a009c1a2400593c60074002858d0e021f6c4cb801b0ed224fc0c78a0b031626ac00f802313c6282c00f89ce8047008c20784db10fe220401586f106c61b4c52f87f7083e073c07f80fd024100ae08a88048047177c2f085e50bc617dc01d401f85a60b5c20b400593c6265c03280bd00361da449f818f049e001c5058099000a24fc12789e30f3a000c0c280310e62094c09c87950aa6130412f805e800b00140f68181006604543f840059416163412782f901c601dc03a8071037e242c00282410ac2050c1f782a3054a0f8413e888f0099001e4f1858d042a23dc493893f049e18b44cb87690532157c0c580b9077609c42d682a50d8a21fc0c4842f06c601dc3bc81a9000e1d240e4401d80361da449f8065031e278c20e801d005e217c2e78247050e09fc2c68215003e00740158766803f032409d803500820b0c00f802301ca13643238049012a012c02782bd08b2024415d80b106460d9c0398450808312644d38225048e0b0c17c86dd0d7a050c37e83ef000a24540df888f008100d62ef8559088900ce2c6876913c61edc3de83ef0d8a154c152402f803a278c20e801b0ed226642af818b136a26ac123858d0b8611143cf8287006a17842f283131072220441a863113161edc277401d93c6107400d806514160a644cc887b017a00743ed87dd0b6a00cc03289e31416007443d841d0b6a08544cc80bd0532006c3b482d3005e02ac052807f00e206a40e4407f93c6282c14c887b083a00742da80650b1a085400d8999017a0b4c017855f0ed224fc0df8291109e0542019c41704ee0b5c126802f088601fc10a887b0b6a1da407285d103c600cc055407f837e01c44f1824d11b21da417680f1017500ce05285f4805f163420e80050486272c143860300fe02141f485ed085d00763b48a0b127e0dcc0b8401b831e019406c801b08fe0334046893f0fb6278c2118a5f132e1b84161862912fe1d6c08a81068037036449f8065031e278c4cb80bd013204b403280d90036265c4f1801d0c5202e200ec8f70066108c49f879d0c5225fc00e8181149900764f1899701321da4017801d064a090448586bd1106185c056402f932e17140df81d90272094c00185530bee044c02f401b93c623dc21180d90dee04cc16186870036269c117802e80370b0c34384230dee1da4101802f00360c9436e86b901520aa438240d9927e01940c789e3141606dc3ed80d9141621ec0c840d981b2108c52f862904ed06de50580650c5202e20a8c02301ca071405287088267019405c8628811b02343b340cd93c6265c04c8033017a24fc13f828104920314099801f00e20ca422b80cc826700cc1018622825b01c419480e2822705a44d140e38cca181206cc7dd0fb6278c4cb8a0b031600cc05e827f0502092406281130302132422b807101b2199c07187ca8227278c4cb818b03b21cbc3988595134622a448288c50cc1038e462812c81b31f74505893f13c60fa414786e30aae0b4c274833b019b1994139831a80e70c7427d825d04ae0f1c1e08073037e06d406680e3036e134a05dc4230ca6078c0b885f902a211aa032c0d900ca02ec11c40d99412019450589990ed2278c08982c512fd0266167874e80cb282429f8a0913c60b8c50484c318da302c387817d0a8a1a0c4f1829914160e846b88d331c7636142c682d300ca278c5048299141600ac04c40659bfa265c1ee8d1f1b5e06bc5cc877f0db204cc06c869b183e1c7c0cc81db008e291429a8c770ae209bc1bf89570aee06cc2c08d911b4e1f543c485870466043431d820300c908ce5c2851704ea349c69d8a4f09660df47038e211c6614c41d7827b146e14bc717859f0a7614a45008c59091d04a66948d3b025103265058247083a0b0c2c6876903fe033c14f85d10d72121c1ab8493037e269c24282250e0a010430b836d06ce08d2032c36706da282c16180b302ee0fec00280650c7a1dbc30b80c8831f2a24013834082070fe419782328193108c0c740c1990a040c6414021804600844a440bf817e030438f40c7818e032438f42ed902e2064371824d0f950ba668f81fc85c726f434b42e1941635c41d0896a80cb282c43884810b8a019419e82f2824324d4491812081a7034c00742df886a0e4c16642db892e11e2166c11104d90ae61c182b883af26ec32440b993c6075c05c854e859303ec6bc42c793c61d0a0b3cc6f02cd0b1605d837a827f1f0449f88e1027e09a20d1c683148903ae5cc80d912b603ac11881a30d050aae32182aa85832a2401383408497092c50541a3948a068a00ccc7700310ae616584830f890abe00b856c855710f40e742a7949e07c2125c247054e070c42f87990509068e6378c770496068a153c247090624b200cc945003209520fecd2703f9098e49f826282cf29140b340f7948a0fd207ac0f701e90a9620082a380661bf214cc29909b90a8601383428533278c0048a0e85230b7c38283e906e507f60f081fc851f1b8c20b428d8586273a13bc819082d092e62c8a40835b15840d642278e4e1c9446b41d7927e1e7207ac0f50b61070e505824709060bda0d8c68506b902b601980ac835b282c123848305dd06ae4d282270896092c383419782ea25cc68f8a010e2e)))) (q (q (ReplayFast.packedGroup 6 0x3cc1188a65140e1a0c605807b02ce020c0fe82111b5e16040918a09042a04343238c59003a1f54035804d0526005c10f897900ca384c03a80ef00da1a34071809084af282c0048d851ade32645c28c1f00d20464079823114ca281c3418c0b00f6059c0418d1f03fa08440d7806d03c2282462c82d3094200746d787d505361b645cc8c6f02da14a40718d8d0cbe043410a833f013e02746b78d851932282460f8a070d0631645c28c0b18de05b42948daf07ba01cc1198071043e029411a8e131c5e03846fe82188467282c4d28b850a7636646cd8335046621f405440e39a66038a05ecd6f14161bec2d980bc80ef125414d8076849b31bc6058c99049902f669980bc84171f54164806b1b1a013437d829300ca095a0c6c18d0415095e10f801684a701ac032807f809a087c03f424f883a06a40af810d072205242cb859281531ddc054422f80ca0864117424d92e631640ba4097852e02140b380971932001460e4245941206a410a82e484871dc43d9423f9a3e03ea11ccd1f03fd08de14a897318161a643c7422f843e38bc11a421786220d320f5c7710c2608ba052c21b014a07ac149821707ba38ba119c233141508d60f582170525009e1d0802684671eb443b83b6845f1a641554069823201a45034225845a3824244404b9c6a012a052ce350149088e71a8460844338cc025421f9c66029210dce091c350866703859e83c334a40f042179c7628e2026ce3b009907ae71d853280bb07ac02e421186fe0172016c02d0aed080e0f585768083010425b41f1948a12da07dc0fb03e107fe07d8d7a802b293c6bd4011802200520fbc011055d07660bb856f111226fc004812b0116196c1a780430436076203cc2b300f107be53280d500f107b622488090cb1079e175805683cb046c13641e38e7a09aa0edc413072a1bd20b6cd33052a05b406041d98abe163c21286a70431001e62c8b85141231b42618177000d073e50582c3144e0c0c17a40018b1e085401186a703f219c42fc80008393008c2fe400d813a00320e3c6e909d1071616b834483471fe450482150345049606e88ef0dc501d6504821700ea0fac256836f044200a409241a383460382042c085140d06fe2f186f0836f21dc0ca80cc83630b0c51388f507f5068e3388792833b281c01b4109830207dc084419b8ab21baa0cbc87901290646303832080db281c3418c1f0db22e646058c99170a316403641718aca05c20c7c1a5035226640dc81bb13ae160c2d440cd8eee03320c5cc59022d06266c283a10ca905d65c28b990db205d208bcc1f140e045a0c3cd8505c106161b5819a8307010463b403f94aa043401f83050f9d05f62a985b082f725cc62c82368277087c0de4037806e291464c82550d0604ea0b9c2c304f105c62ac85df0c81059650484f304360a220a8c09d07cd053e102841a829b265c4de828a825f28244de812f0d35040e263877503ea040c0fd413b98b20fd209cca1707ca0814276413388fa0b6a096c58f0b1a193a094c52d0e2104861d0854a823b06f41f48692822f03f411b40c38f9e030a018c4390061044e09f81e707d200ea083ca0b00920c0c513410384361342021c5e11335008e0868043013e1a92000c0010849004e011801301c1008e1b587f900450406047804e819b2e145cc80cc81fb2e1411f40ed813a027c07040e3825235e2054cd851a6614ec05482be81c31fe407640d98b1e0872051ce33014500d61618034819b1b644d440719c1201c2064c1010b61030668f89a880370b0c00d40bd8df6197c3408a2f0a5102ee7198e071c36028e03580a2817326644de818a81630ba40d9830f00420a0a03bce3b00ed02b612482470c26265c1ea40ab830a06040c38183020502a63408942814b38ec29840999c66118204ac77b0f0e2862048c9f7143d023621483d880d31a0c03440858d0600da03bc58900ed01fe00b829280cb381c03240799a3e073203bc04d1c660a4c298801680e70ad42c34071856a3882035c7890b0d01963c48e2080bf364c6d4405d9b2215ea028cd911b51013e0be8542809b399c2ce404b9cce14da00bce67095d002e227819d0e1e309c03d84f718c212dc5328957036636446d387d50f12387c63b89451a4e34ec5278d791b1a368c1be8e071c3638d42308a370016150c29a81cd06fe15dc2c08589075e0adc1a98e90802b005c00a4031895600c2024c245141501160bd804182b205ca01dc0f902f2073a01bc11d14b9009e1bf8578803f307c1d58295190632140608a010ea21c7a002c0371416001400f8341004e027404f83e7022a0b5c0b24037858600d601a8344803f007c01b87d9141500de1618115004e0d1201ac115004d007e002858d024e265c422841307b224fc37a89e3058200d4504821500f20d040f281ef004e0174022888f003e0b5c169899e803f2824209801f037e07fc0358056806b26f40a6877f078a25a451d8117022900ce12d80508063088c108402f8016150c62c819c8033046461383750a0e068c00c402b856225ca011c2610e19007e0388037038d00766378d331b0a059c5208d270aea34ec0f88d910b41006e1b787ee800f34cc0cb4005800a001c1b582c30699001e505801b0b1a1da44f18999031624fc0038657029e0d740d8892b1479001e50589e300ca0014086801b003e) (q (ReplayFast.packedGroup 6 0x4c42d8a09140e08540d481f9013a004c16587e51a3e002401482b9083a0e3c00c402987ba37f45c28c0b02b2326450481a912ba256c503868302ce34cc00982cb00121b64075811901e607345cc8c591b5e31bc0148d71001e007c1748027025204842c087d500d6019410f82351c5e19e47098217048900ae02a8149029609fa00cc0290e3a092c06b83be801f34cc5c28c1f00d23264605807b02ce1a2c6378a09173201b436c816d03fd002600c8d1f0012003c5038013083a289c2e1885f028e050450480ad058608543ec89970d46037c17a817303aa0bfc18080e500ce134a010ca2301c63524063802a8033004c42d8d3319322e1408c8c1f00d208c45328d1f12ae0e846c2802f00f2281c504801b173231bc36c8009001e0064345820301fa36bc6fe801d1252265c2c08d710cf61b4c10381890faa024437d8d8d1446038c01080bf00b6062c11b400f940e1b64009801b17320b0c3f2885b1a6632645c28119183e01a41188a6512ae00bc03c8daf074236146378c0b00da1a0c04b808101f631641018189003e1f5414d82391b1a1bec04880e900ed002668f8a071412002402a824f0292052c4948613132e22d4124827e8013282425281a9140e1b64009801b17320b0c3f2885b1a6632645c28119183e01a41188a6512ae00bc03c8daf0742361410a8c6f181601b4341805503f2025c04080fb18b202741018189003e03343ea829b047237f46c683dd0df601ac032821f046a38bc33c82191c26061c2e3800908f2004417587cf0112003c09b86ae81d3068c70940cd83520e3c229407581020b22009ca0b0026075c03a82d3094101d6503801300ea282c35f81af015502f60868215067e01542c7877500862152055c1d90d7d01d650380131416075c014ca090abe01543ba835b016a04ac09d4013802600a4505899900ea275c16b84a080eb0b4c250405185aa12744d2843f084a090c0f54029802600a416a8a0b133201d40098a0b017227644ee8029127e0b5400484d501ba0fa43dc811d0f7a01443a9407593ae0374371405183c626643b8855f098e218c0f688548053004c50580751332275c16b84a100ea00a40098a0b1332275c16b8a3b025e1b640368b99140e1a0c5c28c1f00d204640cc8c0b00f607c40278c9914ca0acc2618c6d062a2514041810d1b0a36bc6b782e901c608446c680510faa0a6c03f809107ba01cc0268293002e087c24a80711c2610744cc855f000e04242948a52812337f41ee825280ff1a0c6058c99170a316401e407580ea0b4c25040758026282c05c8d85140e307c00984c3005231b40d7806d1416157c4cc89bd025e276403e8daf035e2e6436c807f083a35bc3418b8500d204640cc8c0b00f607c40278c9914ca0acc18a894501060ba410880e31b1a01443ea829b1a66043450583dd1a3e02f403a807300e2029410f8e13046a04247178c590eb2089203fcd6f0d062e1403481190332302c03d81f1009e326453282b3062a251404182e90422038c6c680510faa0a6c6998dfd07ba01ac68f80bd00ea08ba03ecd471a9202fc0638a690e3e202c0ae819702e101d63418c0b19322e1462c822c8053281c0868013141608540148023031e07ec102807d1332275c16b84a08053281c3418b85183e01a408c8199181601ec0f8804f1932299415980130986316407b8945010608546c28daf1416157c6b782e9127e08440148a07002624fc10a810d1416157c0d78055067e1dd42c78999001202e44de89dd13b21c240a1873b0e361c5438c818d077221fc1e185ae8053266405c89bd13ae27744ec82d7103200a403680e31b1a01443ea829b00fe024449f8d851b5e282c2af80ed1c26051403a807681231a9c1a18709111e1c641f6890f07d2113203fcdfd07ba05dc035804d0526005c10f807500c901f61b58a07042a043416984a5067e055404e80ab0c1a0704074807c80ef12542c483dd00fd01d668f80bc8027282c00987d8803b157c351401384ae347c6c28d6f19322e1460f8069023203cc1188a65140e1a0c605807b02ce020c0fe8211141200a40368c5918de36bc50583dd00ee384c00e84a108820b5c009401d940e2824014806d181601d400e40779b0a02041648d8d00a21f5414d8585009a0a4c00b821f092a1bec32f8d991b360cd42948877019901d61ee8a07141200a436c8b9919322e1460f8069023203cc1188a650d0601ec0b3808318b208546378d851b5e35bc50582e901c608446c680510faa0a6c01e8073009a0a4c00b821f00ca12546fe8e1301da068c35381d30c3900f66c286fb0cbe36646cd83350a5221dc3bb80c08027281c5048215021a191c014806d19322e1460f8069023203cc1188a650d06302c03d8167010636146d78d6f07ba007468f82ad007a008c0fe80750102288c4fb82111bfa363432a80130df6168c70980768053043404d8a3b00520b440f9401d9b0a35bc64c8b85183e01a408c80f3046229945038683181601ec0b380831a3e07f410881231412316400e8daf0faa0a6c1ee8c6f173201b436c816d01c614a46c682330cbe01c4039807e80eb36146b78c99170a307c034811901e608c45328a070d06302c03d8167010607f41088a09042a04343238daf0b0201d401e825913ee01b432a8081041501d66c28d6f19322e1460f80690232) (ReplayFast.packedGroup 6 0x7e36b8a0a8037001c0028a06802b34cc1018d1f0d15004e6998a29047d002619b871f0302156427340078026006c009885b00120054003801991121f0449f80b5138a115433b89dd13b20c845098627121e1aac1f680f911ca239c2fb85d5012a21a40b840078026216c009800705961f9400a800905961f044448019127e27141ad801f0225009e3e0893f138a044a00cc08b02e20cac0e14007800e002400a8013111200643b889290c2600464cb81630f21001e0098d1f10b637f46d78d33002a0024503868318162e645c28c990db2307c331806d1452004c08c8085033201040278a65056607344ab823f015635c4013858107ba038c09087d500d60b2c3f283a1000e265c503810d111224fc2b789c5035201541d481030eea163c04e8177008605342fb85c70d56004439287190f9e26cc0688673041206fc1d34007825e31b40048015183e34cc1ee8dfd0db22e644e28daf0986004c64c8b8518b2001c0948065043e08d471782190a7612d46a38d49017e031c534871f101605740b8819b0f0e21b44fa401981b2010a00ac0130036004c1618b8502322e6436c80850332013c00c804710b63264532807907423614004801505aa037401580291ae2128c056812f1a3e34cc4ab8c6d140e1dc46d784c307ba184c4cb82f5183e058c194832501fa1c7c0ca80b1033a062434587d514460a6c6c686fb00e601341498017043e01c40c3817b140100ae0098015058600ac3b8802f842606b4234402b9b5e37f45c2811917321b640428199009e0064023801310b6326453280790742361400a800900a235c4251858107ba347c699895718da130c097899703d6307c05f86d101fa06cc0ce81890d161f54511806b1b1a1bec032821f046a38bc10c8187140225cc62c81168053266437189d68033004c16187e50012005406e8019005226f449f8677132e26f43b8846901be15842a9871900c61ee4070816a805326f416a87711252184c4cb86770cf61944369816907de0aac3dc84250a2605f200cc01310b6005406e800905aa1dc449f82c3035212943f28019057226f42df81dd013a018c3dc826307d20d242b087bd12ca05e444780f910a900664cb89290c2622d41248a070055005668f80190052004c68f8019002a173c00f8a07021a00240978e13002a1074636893f132e0f1460f806d005e02fc38f83370c8615641cc402f87ba004c42d8d331932002426186d9170a2e646058183128a1a2c08c808503320104532895701f606241d08d85009e01e41018daf0faa0a6c2c28683140208e46c686fb092a029462c82be805336bc009885b1816281c341806d183e00244de845513b20f740098d331932130c36c8b85173231b40c189450d1604640428199008229944ab80fb03120e846c2804f00f2080c3ea829b025e316400382391b1a1bec039804d0526005c10f8071030e01f415f401f8ff200ca00ac01310b634cc64c800909861b645c28b99181631b40c189450d1600546058daf0026216c6998c99170a04645cc86d9010a06640208a6512ae0e846c2804f00f200242618c6d0306251434582031bfa16041ee802900260b0c3f28c0b00da00bc23a801e805f37f46d7801310b634cc64c8b8502322e6436c80850332010453289570742361402780790012130c6368183128a1a2c101858107ba03ec0c487d500d6307c4cb89bd025e281c086868302ca1c7c50082391b1a1bec032821f046a38bc10c8c59057d00a67098585183e01b407d81890faa25e410f82351c5e19e437d8d8d000e08e200ac015025e265c05f80c70e3e0cdc3218559140e04340c0819b0b9a139c3ba86171462055a00fc01104b500660098d1f0032173c0098009140e043449f82c302ee007c0d381b903761f4c070834d11ea033c1e283fb0cca089a00fc009137a265c0868215002624fc161803f03f2040c128858f022a010a00ccc0b0db22e64009885b1a660b0c00484c319322e1400c8997137a260c4ee89d9140e043462c8177008a251434580151a9202fc38f83370452156408181810e0e1f4c16e40159b5e37f4009885b1a6632645c2811917321b6404281991816010453289570742361402780790406160415381890faa024437d8d8d002a2804036401987ba37f4009885b1a6632645c2811917321b640428199181601045328957009e01e41d08d851b5e002426181a9132e281c0868c59008a251434582030b02040c0bb871f054e06243ea806b00da06a410a81f9013a01543ba810d00260b0c3f283dd1bfa216c69983a11b0a36bc50082391b1a1bec032821f046a38bc33c82191c26061c2e380110abe034c2c940098026216c00982c30032007c017800903ae02d41a687711376041c18189a70d7226040c88704803f347c6998c99170a302c0ac8c6f1412281c62c863f002600bc2e7802902ea067c075800900321b645cc8119033208c40f78683137636bc3248d71001e007c0fe8027024204a43ea82e700ee068c709402f801200bc00987d9015a073a017cd1f0032004c42d8013058632645c28119181605641188a651a66255c07981cd1412281c62c86831bfa00244dd80131b5e31bc3f280291732256c36c81670c921a2c007806d003e35c407d8129004e04842c087d5012100a604d81f70a4d006600c8013140e2824056802a8033))) (q (ReplayFast.packedGroup 6 0x1a0c10a842901fa00dc18682e912e6062407187d51b1a0b9c37d84950b1200ac0c380c118161dc4006814f02360db416180b705fa083c0d2868e801b012435c8485088a1cac43885e7040208ac0e8844a800737f46d780011ae2361450583a110b62e1408c8c59011e001c1468b990db202143178035193207bc251858114ca002c1ee8d33034231bc209800313b2277450386830d2a384c2c28c1f022e03f401b82e903121f544bc82210526005c04c8e2f0cf21bec6c680211a3e1a2a001cdfd1b5e00046b88d8514160e8442d8b85023231640478007051a2e6436c80850c5e00d464c81ef0946160453284130016265c0d0858f18de282450386830d2a384c60f811701fa00dc17481890faa00bc37d8d8d01c601b44b982370ee202b44af800302e60042000c00106de026c1a34001940e002c0098999000e24444898903001a008c000813d13ae205c09a8025013a18d2000c007140e003414e800502362824000838d07160722000c0070026240c4cc86d30fee0fbc5038a09001a00140008215003a00c4011829d0236157c20984a105a209943388059041e1b3c3ba82050dfa0a040a9818101950036003800b0026240c4898911140e1a0c08d89990826006c0d0800d0d2a384c007813d13ae205c012400f87ba37f41d08b8502323164080808f17321b64042862f000a326453280791a6636bc0058d850fb2302c04b857f002a16042c2806d145208fc0c487d512f208841498017013238bc33c86fb1b1a347c007401b970a046462c8101011e2e6436c80850c5e281c0028c9914ca01e469980070016004c6d789d91206244c488893f0d0626642af8d851ade00cc4de84c3027a275c09288171816256c022825505d2084460f806d01c6363402f87d505ce00941c08e13028a006c02389de803731b403e807f092a16240158d1f003500ce5038daf141200cc0238340806736145c2811918b204040478b990db2021431780051932299403c8d6f18de18fc08b819f05d2084460f80070016104c6fe801d07ba160403680e31b1a017c03f87d500ca01cc1108293002e026471786791c261a544ef40258abe001c20987f7142606f42128525020a213432181aa801b00340d0809f007d004e009800b1332099c4bf40138016004c4cc812512fd004e5c28a07000e001405c8b990d061b646058097141231bc08c8c59011e02143178c9914ca36bc60f806d00260a7442d80231ade0ba40258e13004a011c1c68184804b36145c28b990db2021408c8c59011e03543178a65010635bc108804080272e1408c8c59011e2e6436c80850c5e281c0028c9914ca002c00380b90d06302c04b806d03c203540418a091b5e104c6c28d33002628a402e8025074206840c48695008e1f5414d8e13005e1bec6c68d1f001d00966c28b85023231640478b990db202143178a07000a326453280b90d06025c0f08d3314520354041801300ba307c6378daf1ade038c6c6805f007a1f5414d8d1f183e002c00380b918de28240028c990d0631646c28b8502da14a401283811c2612542c480330055012e1b58007053a09840ed83970e19011e0038111013e027403084d700ae08f4338810b036900ce29d8d991b360cd40194025842a001c088800b1bfa00bc1ee80651c26028c21a80250432118c073403f807e001a020cd6f001636146fe85811a3e01d46c6805f00821f54017404198b2361437d865f1b32366c3408335036e14a201fc24709ae064a019c87d10ee02a2017c4951bfa0f7405d402b8436012c1498017044638bc1ee401f8f0e270c30040118a2600ca005c02b0016278c503801f0fb2282c008401f8016281c0028965000e014c4b681af022224fc16f89131222240c0bc801f073a0e7c1c48475070a1f3c2c986d303ea282450983ef029a147c2128728803f001c16f81af12da044449f891102f227744ec897700a60b4c00f82cd087200bc0d08a270b1e04541b38041141204bc0d884d507da0fbc54881310b2100be00382cd0872007c4b2896d035e104c088893f05be0b4c505855f028a0fbc1a6811511ea0d9c017813d115602f4021811e805f28242528055042a06a423c877500de072c0ad82a48017002c0028a06801700fc0058a0700230684309877105a606bc08a858f125200440038127001a068404f83e7003e289c1b3836d05a60102008ca09008600bc008403f8016282c00e401f800e101c046400b940e001c005829d06f6008c0a8400b940e001c0d7800b03420034513809f07ce001c16981150b1e049c1b68367059a10a40208a090086027c4de8007059a049c49f82df04a205c44cb801f0656040c236845b04b5002e505899507ba001c5038d6f1a660b7c70981af170a302c4ad8683024e2e6436c808519320b4c6d78d850172282463781671a3e06a410a815f07521294018820d18b2081404e809f007e0f9c6fe82cd08f210a402b89e7066209241eb80a7018a09342fa80e301ca363419b8c1f0df6002a020c1a9041a04cc09c401f85a6001c0f38057017208ec50484a50ee5002e00f800a807f001c1c48193075a11e2019c5e10b6100b607b8254803f089471740159b0a0e8400a82ad0059006e6b78a0b170a2e6436c84bc800f001c00f801b058d00ae16984a0803f006c0038087043a001c00f801a805303d43f980ff0191) (q (ReplayFast.packedGroup 4 0x1c10e809f013a0f9c0f280050876281a002c0070006087449f82cb069a223c2c7816f00021f040028a09140e010c16f8161003e00e447388e5033605c443489f4800b000c003821d013e02741f3800103520b2c099811b010e083405a834d03ca02bc059841306b6014c0de8a0703be030c11d847a8007000c0008a0b03ad000e0038a0700060a741ce839f0f9e0dea001ca0b0006204400040038002282c4d2884b127e22240038a070826036c0018a09011613540134003800e281c20980db00021f044448a0b0abe06a4096800500521c0c505800107de000a002c7750ed20152001c6fd05b2071a000c0030002216c50540038002282c14680011ae2361450583a1170a046462c808f183e01a43178a07000a32640f784a314ca1a0c07e802d05d206246998d1f18b22e1460f8069140e001464c868301fa00b434580070222002c00189bd0002282c1d08d71082636144cb86b70cee36bc0d082d70faa163c34a893f144e045414d8e13078a0fec021817f0012037c511806d1b1a280437d818700e2162401540038002282c0018247170a046462c808f000e0a345cc86d9010a18bc161834d06ce0db40d0858f10b636bc6378a09074235c4209800b1b0a046c01a814f013e02740768c9900c2384c0f78a650946265c5038c1f022e) (ReplayFast.packedGroup 2 0x101260d02000c00110b6000a000c005000200640028001132e26ec0038009001a2104005400d940e001c050841280132824004400b838a2602004c005000226ec13480f1027e281c10a893f000e1d0c4888007140e049c00180010f8222243a9803b021e07a40c085c508ae090414240058006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x808a40400900000244000a000000004000000188024000810200000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x808a40400900000244000a000000004000000188024000810200000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 j19 j20 j21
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x808a40400900000244000a000000004000000188024000810200000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [45, 52, 59, 74, 77, 87, 91, 92, 122, 157, 159, 174, 178, 181, 204, 207, 218, 226, 229, 231, 235, 243] 0x808a40400900000244000a000000004000000188024000810200000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j19.mpr trivial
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
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 37 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 36) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 36 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j14.mp hpred)
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
  · change Q7.OrbitH7.ext p d 45 ≠ false
    have hv : Q7.OrbitH7.ext p d 45 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 46 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 45) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 45 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j20.mp hpred)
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
    exact (j13.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
    exact (j21.mp hpred)
  · change Q7.OrbitH7.ext p d 89 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 24) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 24 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j18.mp hpred)
  · change Q7.OrbitH7.ext p d 90 ≠ false
    have hv : Q7.OrbitH7.ext p d 90 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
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
    exact (j6.mp hpred)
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
  · change Q7.OrbitH7.ext p d 113 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 48) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 48 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j17.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j16.mpr trivial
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
  · change Q7.OrbitH7.ext p d 121 ≠ false
    have hv : Q7.OrbitH7.ext p d 121 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]

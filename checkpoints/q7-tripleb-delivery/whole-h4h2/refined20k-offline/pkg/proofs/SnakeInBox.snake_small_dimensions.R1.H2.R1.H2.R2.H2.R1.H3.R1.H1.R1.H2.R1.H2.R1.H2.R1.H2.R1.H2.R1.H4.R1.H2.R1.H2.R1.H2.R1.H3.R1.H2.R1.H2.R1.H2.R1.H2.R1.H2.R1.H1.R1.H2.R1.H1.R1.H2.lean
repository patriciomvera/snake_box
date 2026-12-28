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
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x35ac6c041479bc2051c6f142a39cfa0a8a159c2d306850abe39b8a08854b1ef446e428985123a1a151c2891d0903fe07f8a0a8543239c4728a1884cb19243128264853f26d44d58a18853b1e143c0878d04e2282214dc5d9150e176a14cc9bd0c42235a14bc88f0a5209d213bc27714110a4e2c4854a81ff0bcc53382f4816b02d407f428b8d661adc50c42899d02057c741427b8c52235a13cc78504ef26f4314872c84db207c13642758ba62a542ea427394ea0d12138c1a903e509be327892084db2074099426b8176033c09c42698d462a9435242678b522a542d340ff81fe04e20e8cc8303a23212132c1410c0e1802131c6250d45095e0a086070caa1802129c329064a04da127c7f515721fe2125c8610495093616e82df0261092e4328138848b1eb447488b684730b6c16c81308467282c41f80ff108508c611d827e845f0b341648130845b0a94155813684573a8c759418b83163392114c18b19c5089e0c58ce0844b062c66f4221831633720b4c16917f1087e0b48bf6843b05a45fa421382d22fca108c16917e105be0b78bea841705bc5f4420982de2f9a103c16f17c907fe0b78be282eb05d45e641fd82ea2f2a0f8c175179107be0ba8bc683db05d45e241eb80162ef20f4c18d16d5079e0c68b6883cb06345b341e3831a2d920eec085169105f60be8b38838305f459b417f82fe2caa0c7c17f165105c658d818f02e22c320dbc18f161101a64fe8068836b26642af870e835f26ec0d5c7c111ad068e40d836f0685068616a81308337187c35541978bd217ac50c419399ee1f0c67c418b99b2000466d417b927e23820bccb410ac22d0a03bc57100ee28220bacbc102822f0a0b7cbdf17c218aa0b5cbcf149a2f4208ecbfb17fa04720b4cbed028a2fba05bcbaf175a291c5c24087816e2e62005c00b17522e640b3800b02ee06345d4808716b62dac5be800b031a02145d4808717562e445c98b8516f22da40c98b5882cf2dbc5228b70810f2e645a88a3916a5002e0cb8087031a2db40bb8b5f03162d3c0be8b3f02d605a40b7817502f2059c0058eb11d5e2b3a005c00b15b9059e0b38aea82f305e457a417582ea2c0a0b7c16f162505a60b48b2282d705ec5984087831a05dc042817d02fe2e045c18b7116d62d6c5ae8b5316962ce4595819b02e205ac5858b0d160e2bec0438af883372c6c2e18b16832f06340bb8085172a2e5c5c2819116fa2dac5ae819396922d0451a8b4283232e145b78a4116e1063e0c78af702762be20c7c16b15f506365b0814316c505de042818b169902160c6818f02ee05c40b58b1d163e2c5c5858b0d160e2bec0428af8831f05fc596418d82fa2cea0c5c18b02fe05ec597418b82fa2cf20bfcb2500062c9a0becb33027e2cd20bdc16902ee2c820b4c16f02d22c420b7c17502de2c020bac17902ea2bca0bcc17902f63abc7568acc82f7002c56d417982ce2ba20bbc16902e22c3a0b4c16f02d22bfa0b7c17502de2bc20bac17502ee3ab47558aca82ef002c56c417582ce2b9a0b8c16902d62bf20b4c16f02d22bba0b7c16f02e23aac7548ac882e3002c56b416f82ce2b920b5c16915da05ac0b78ea71d4a2b120b7c00b15a505ae0b38ae082d305a40b58ea91d4e2b1a0b5c00b15a905a6571816794022b7a005c9fd15a100260048a830015058e0048a810015057e0048a7f001505660048a7d0015051e0048a790015001e0048a61001500160028a29000d05160028a27000d050e0028a25000d000e0028a23000d00060008a21000505060008a1f000504fe0008a1d000504ee0008a1b000504e650189ff142904de50089fd142504ce4ff8a03142104c64fe8a01141d04be4f4800a8253257c005412592ba002a089c9590015043e4ab800a8213225c00541079122002a082c7d5000d040e3e9800682031f4400340ff8f9e001a07ec7cd000d03ee3e5800681f31f2400340f78f8e001a07ac7c5000d03ce3d0800281e31e7c00140e78f3a000a06fc79100150376322800681b7190c00340d98c82001a06ac63f000d033e31e8006819318ec00340c78c72001a062c637000d030e31a8006818318cc00340bf8b0a001a05ec583000d02ee2c08006816b15fc00340b38afa001a058c579000d02be2bb8006815b15d400340ab8ae6001a054c5490005029e2a38002813314fc00340978a7a001a04ac539000d024629b8006811b14cc003408b8a62001a044c5010005021e27e8002810b13ec0014083800e13e40024081800e13dc002407f800e13d4002407d800e13cc002407b800e13c40024079800e13bc002406f800613b4000406b800613ac0004067800613a400040658006139c000406180061394000405f8006138c000405d8012136c005405b801213640054059899e002202bc4c70011015625d800880a71184004405188be0022027c37b001101361358004809709a4002404984c60012023c22900110116112800880830414002403f8202001201ec0c3000100ee06080008073021c002403781060012017c081000900ae03f8004804f01f4002402580c20002011c05f000100860028023000d007e0028021000d0076002801f000d006e002801d000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x39641f08e4e87870b3c73143c18782395c1f08e4c87830b3c730422984520f8c6ef4229828e37b2113c22707c63772113c1471bd5089611283e31bb108960a38de6843b087411281931a0508961f28d10843b344c68e4213842608740c98d00843b0f9468742139a26346a104c2090426064c67f421387ca3432104cd131a31081e1038209032633f2104c3e51a15081e6898d168317062c10383f71991081e1f38cd683df08a40f783f7198d07be1f38cd483c7089c0f183f71989078e1f38cd2838308940e083f7198507061f38cd0836f06dc10e808f17ae08220dbc11d1805063e0c78213040e07bc5ea418f823a30020bcc1e307b205e40e0818f036e0fa21dfc60b03e10ea639d873f0e821cf41e087b70272147c3fa83bf0785048e0ee8331026614941d440cb8282048c07480ca87e736646cd835907e5117e09f85510a950f1e35883c6879300041e4438782820e1c06880ca874f04fc1d3445d827e16241d3431382760ea2186c23b14161ebc4ca884080c704fc0398062824323944738313061903ae0a0812101d6032a22dc88f0565115e09f829288ab249449a891a82f7097412f817a88a70c6c536831c88a30c7c51b8318881f16ac54685b082c7058c20784ca80131e2c0048951111a27d2227c735141111363988a0888931ccc5044447800e1e62177c2ef1415111600087a482b305644b0415f82be275a221c163099511060a18586887f21045054235800208d2217c843141510b60a080ca85ef0bdc50542f585ea282a20ac1450c8d00a609d802883e3050430041c7838e28220e4c1c9141107160e28a088397072c50441e582c627b20bfc13f0a95059e00484d2811f07c40478bb7175a179c5d7408f882a07945cc816703ca2e6420a808f02fe2e2c5b981e307b205e40e0818f07d206dc5828a2f160d059e5c28b8902ce05fa047cb6f011e2dc2215cc310d7230ca213c38d0261066e358819a883f21c443c8a1887d30fa458c41e583ca2e821efc3df1ced10661ef8e74882b07945d1417982f22d121ecc3d916a9104639f87088813394c4a18e54880b351c1568d4887fb320c3a18c84809709fc025828087f31b1c0ce8139000a04da1fbccbf032232f21facc911926320c6428c7714be31ba1f9c87314310fc63968a0887df282c16182f687db264c4c68a1887d70b0c1a4427992920cc448b421b90c6217c50c41eb895a070a0f3c43b0222100a0eec6550cb204ca0c8c21b0f1228220c6c1b3036204c20bbc6290d4505d609d850a82df198c32e813282d71c3454e870882d3265c3058704810f2824310873d0e61021613c8a08801705ac1f5816902de05f45ee817503ce0774005808502ee06345de8bad177e2dbc0c8808716e22ebc2cd8b42810f2d245ae808716e22ebc2d98b52810f2dac5ac8b6916fe2e440438ba483bb07745bc81eb016e2e320f3c1eb016e079c5c88ba700162efa1f5c11d180d05ae60d8c1907d605ac60543eb82fa2f64105821f03fb0474602417d83fa0fac0f28ba702fa079c5c943eb977607945d08b9917722ebc5248bac83cb05f45c78b8d032205fe0b88b7482fb05c40ee8b7a82e307941f583ed02fa05fc1f4817087db05e45a343eb87b22d5a1f4cb150a562c5a1f3cccb000e33321f2cd05000a341a1f1cdd3111e37521f0ce490846392a1efce73134e39c21eece9302c63a520f4ce9b00123a720f3c1dd16fe07a41ec817716b507760f383dd02f207721eec3d916b1070e0e18a0887b7265c309870487b32d4403b8b5287af2eb45d785f70be204e21e8ca0b058a08ec17b43cd8272050c09b43cb932e260a1e4c25904690f1e30f86a8877700041dd43c3901228621e0c7f10ff6147c1df8139100228621dfc7ff07650ef64ec892b12310eee11e82348773156438743b78c261c2a1dace2707d238a21d9c80502710ec6494891a8757041407e88b68753162c287850a874f20642aa854a874718ac03b872903850e862c4858b0265098e4a4826307421ef41bf43a186621fc21bfc26302650df62ad813f1032158c149437b93321c1a1bcc0f901ea0da2060c0c501821c1a064c0990272032406c870686eb1a9c1b2809902710da65058369158221121b9c8b9156a22ea1b4c83d1415067e0cf8a1686cb1a8c06186a686c70ae4158813686c31e1431186a283a728240e581c300e204dc0e981cf142d0d7e01882b905010d76038813686b7320c3a98c8486b336646cd82bf10f6282a097c773025e099a1abc97d1582260a0d0c2d1034107360e68a0886ab2464554891e86a7046c209815086a3030406486a48697175c05683418bc204e219fc09b06e60d1a19ec99513090ce6203840f142d0cce07681c286631f6c3ee8132865b0e7c1ce8130864f10242088a16864b282c4218ab5108902b62eb80ad0ba50c8e41f8a0a8643120c1c48478862717cc2fa8a18861b23ac47388e511d204e42f685ef14310c0e71388ed1c510c0643b887d02710bfe64181db19090bee73c84b11cf50be63558a870d510bce3db88dd11de23d450c42f1986e3132176c5e30bca0a7a174ca890bb90b8e4238a0a84ef28243c2856904ed0b861f68a1685bf236c55c88de85bb16d42e185aa85b716d42e185b0859f39740ac8e5e859b29740fa42c1842a09c215fcd990656366a15ece271c5223ec47e81388577)) (q (ReplayFast.packedGroup 6 0x16ea2dfc73f0aca1132139c273068d12d64ca87ab1169002e11584b5001630742a5400b836e002a115cbcf0c2e2f420bcc22b006a05e22ddce9103d116d608d84338866100a2d9c42b181502a605480a70ba5035e0c080d68adf01dc2b783188b5726f44c3457b8af6237a12bc1330c4e095a2d4c6110e0e037445b45a78bc202542d745a38bc6179450c459f8bbe15942ee459d94161ebc2af832285c72a3417140ff8ac2157c07f459b820603f421f45858b0a2a2c22445998272147c1a54597929214a40b783748b2b177c2b285d88b2710d420145918ad2115a2c3c36b129214ea224c73d0891161639e86110e15160e2f1876f0b61141e4a485290fe10b762da85c30a0e0b7229bc13302de186429b45818eea07dc08640cf8e0a033c38445098ee21422014c02d005115fe2b782748afb0314352457b81f6235a24ac49508f711ec23c4579941226f427d4577894611e2297c2150a5d15d635881388ae71acc353457180ee070a2b6c7a70889157615c827c8ab715a40b74487890e110a0c7cd8d1b4505c63838a990e1102de0b880b7031d15466938d3a8a9b244c4bf454b9862062461945499b320cec6cd45479c0e386a045c1770c52022a2a2cc310d8e30ca180cd990602366a055c0b1015610ba2a1c1a5034e04c22a0c7f5156e1fda29fcc310d7e30ca045c08b0d5514f603b83148a6b1cec29a453b911e14a43fa44fb94121cf427d453981aa1c2a29bc1330c0607c229ac741143114ce6c88da68a63339c1248ce88a5f049c0f9452d924a24ac50c452b8e7e04e2220c73f088114666308c768a2f14844a487f68a1714844a487f48a1318343824507951616ba0fcc1f314aa07e2282c0dd018e113a281c40d03cd09ae2f0826a81671c14059870a8a03202c4038a18855f0abc50442498f5e092450543b387661d343a8850087671d243a887530e9a0ecc50c4501901204e227fc9371246247a27ec1c7149e072227dc621089d13e60c082b089ef05445258156825b04ac09681a089eb045c098407580ee01d42e944478f521ec422243758fe21fd407b8374817b02f405f844684bf08d41e4825f0fe113ce1408a65050913c603881c689df051412944ed8c2204e2080c8bb020222d2224c6110e0d0abe2b2873f055e2a8c22440cb834a032a275c8e911d604e222fc56308bd13a64cb897e839b28240e58a3b0399109e1c5842689cf072c0e18027026d139611d823489c7097411a40d781ae0552270c02d0965137e11f8234830b06040c2825289bb03a421644db87360e64098414d829a294c0a744b3848e107413f448f872212362418478891726544bf40f381e6235a244cda71b520afc6c68d6f1af111ce71583c088e3380c70e446f9c06385a112cdf31b920892235cd9f1b6511a66ba8d8888cf35346b144659a4634da1f3cd231a790f961f383e488c7322464e44619912328a1fccc5d18e50fde62e8c7884230844626411d823a30a21f4cc0f18510f8e08e8c2287c3303c61143df87be38b42478e1487bf0f7c2478e1887bf0f841ef848d1be90f861f18e0487bf0f7c112848b1b950f7e11084891b69088611084731b41088610384711b15081e103846f1aed081e0e0846b1ac907060c984691a9d064e0c983f71a71064e0c981c1040e08846774193832634920e0c3df0382119c65a43df87ba119464f43dd87b2118c64543d9879a118463a43cd879a0fa462f43cd84220f84627421183fe084461c41ff823a07fc612411d83da047460842b18572200c40682b107990dde35f819507f10a4e40f8553027e15ac149406d86ee01b20b8c1710965063e0b88b9d031e0f745da41ed82e207b41ec8b9e859f0b3c1ef449d893a0f7a253c2cf094d136624e84a689af388c71c44d59c4a38da269ce231c6d13466fd8e10899f37ec70744cd9b7e08a2265cd951b5913266cb8daa898f36546d544c59ad6360a261cd451ab113066a28d5a897f0874697418b9952062a25eccab031512ee6408c948973320464b44b798aa31a2005c00b188912d60058c4289672e740f64171896605c45bb44b396e62e2a0f4ce8b03d1087e74481e884173a2c74741fd9d123a3a047c08f185906de0478c2a8017023c0058c2e82fb06dc609408f896607f410f820b011e05f45ed44b3836e305a257c1b7182907a674681e8851339fc14443df9cde0f7a253ce6d07bd10667358418893f39a420c42cf9c8e0b3a24ece45059d0f0e72183c2893339041e143c19c7e0f02248ce3d0781123e70083e3891a37c2114cdd10451089e6e78226828f37340a383e31bb5051e0a38de8891b122c2468dc707c6375a246c1471bc9122e6d884899b3a11ce6c384719ae611be6b0846b9a9611a669a83f78326348210eccf50439084e6798212841333c410443e599da081a0c9c22107ee0f94675819319f50f961f28d0887ef344c68a418b9976062a0f7ccb903dd078e65b81e287cf32cc0e0422188ce08841f38cb107ee33021f3c3e7199d119e64d8465990e118e638846198b60fa662583e1986a084661081ff823a30320f6cbb3031d04761ee811d042207fc5e98bb103d9047608e8bfe87bb2e6c1eccb73170d05e6583817884572c140bc41e9845607a41ee8e9883d307a4750422b84560f641ee8e9687b307a474f42cf859e396c1f08e50859f0b3c73243c38786) (ReplayFast.packedGroup 6 0x7b62e881ec8e6f250448d40eb89b603aa39ac8dd1576237a337c5af0b5a19bc01a8775029d186e19a88770c351cce6a383631a911cc60f18c8d19411cbe6a3859b1a911cb618a8a71062d1cae31488e28dbb104436e403785de00dc17b47239416157c391472981da0e1a0f1c60503c50f9630283e483df18140f744bd8c0a12f20c5c6050315064e3028192838318140e04723941626641914721941604dc129824105e91c7e30883408e3b0ed40d28a088c37186c09b47158e2a17dc39e81cc8e2b04e42fb873f0399094612882348e2725240b789208e23109c2058402814302841a2470f8abe181a386c2cb06891c0610a81f28887120422146ff94121e14314856507e119863e182590ba900964a486608047008c012831480570c7c01583148dfb068427181308df7266440889808df301bc03385290db11bde1fe8c908deb351c4068d488de7323c62c83f88a43148440687f28c73265431c45578aae1c122e9c56b0ba51bc60c881fa8ddf1dd438241dd941621840ee4605995e1dd4656408f8c0a023c3768c26811f023c61f46ed986230cc52d8c1c8dd7357c16b8d5c8dd3265c38246e7847a09fa12dc7c304b61fc20c3c93b10121fca0c1c1870306285a372c91f154e245a303c9990ee2181a371c2c306d60d32370cc0b07d230ec61e854b183a0f8236fc8d31c25080e049820303ed0b360c885290d4d07de16681f68dbb033c09c46db941226f427d852b089d1b660b786a28daf14a40bb426f929209ba36ac6291282235a369c03502e907763d6861880cb01940ee464d866219320bbc78502ed15fe1ca83970d110c4e444857e83bb0774189445384a6114a25dc99d02bd12e625d84b91906321463d8c6f14be31b227cc997116913460088017034209641b58314812f025c04685da899f184c30b861109f2054a266c4cd09a108a611484d0841308a426741e383c608220dbc1b7187d18160478c4089a31814268421d8c0a3832109c2130a62087469846d1842634b2367c2131a55089e6de82268d13027434443f3857e282c18086c50d820fca343c07b0d0d17be0378331049211122c6c58d0bdd045e06681168b7f16fc50445f980f617e22c0c7690b0104663b48775023207da29dc36b0a750e164ca897e84bb0e1412e84de84af01bc12b46cd872a18b232ac5230ca9166e4018363101a186a031c1a7013a0b5403142e381fa282c08182e30b351b2e1c282d104ba0eea034c56100d10fa625783e88d730a84090876f0b591ac604d83488d5b0e541cb81308d43027c1a246078c0e1c1234fc55f0ee20f6a34bc09f0a851a466dd82268d1f14a4351468d83c20d121b2c94106c91a2e099816f0c4607c2344c09f0261145628a827e8d0f13ac30888b683e3182c0f845118bfe144413f4683868216ba2ffc5230bfd19f628387bb0b2d07964d181e48cf706440fc4577835215da33bc257026519d61c78391026119ce246848f071e04c212bc06700c2095a15bc4cd099d0ad615a82b7142d19c60ff821105e2152c60e46099b46051e3048db7028d13f627e8a088cdf16b454285ae8aeb1ad42ba42b79a8e0adc6a442b59a920ad46a3466d9a8e29bc6a4446b88d60892335c5290fe9055e0ab8a3102a906ae49f81aa8cd3045408c81308ccf2504330c16f122d197e309892911690bfe63b8c8c83a30bfc0e88a168cb7265c2e443f599260fd46368c768cb30b1c25283208caf13ac46f433d93760cf2326c5270c9a143c0ba46558c9a0c4a1daca09095a0cca170ce271c520ed41704653990617dc64246519b76387c113864b8c0a382a324c31b14d20c62323c0e9038519163e182610c87238455088da8c83000c19a81368c7f2664382463d818a1aa231dc7bf088906be4a681ae8c7326ec4c340d381a61c144cb46378c2e054a08bc0e3022e10b231acd331aa6347c23245738efa15ca319cc31186606540ce81368683177c1a046318bae2a442ed462f8a52175a316c2c504ba139230ec58f0b59186e0a281388b3b282c4cc859c8c33282c171843e893b102424e44cd9b861332112cdef1b860892239c40908e512462048490828f370c0a344af845612ba1f2c53107c90826298820887bb08ac0bc83dd1945084e2988212897f14c425f41b7845606da0bec22b02f904760bc822b0239023e115808e840f05e4298822b040e36220c9c22b0a6205e40c943d9845605e41ec41c182f208ac29881c11ac50f8e0bc822b07c518560bc822b07ba3272108c22b02f208420ffc22b02f207fa0f6c22b02f207b205bc22b02f202da1e6c22b02f20f3463c44b7801612da26cc40909b10b3e20482ce894f102425343c388120f0a24cc409093113466f784d0899f37bc26742279b86089a114cdc31b8208a2304cdef1bed18166f78df88c0703b421645ef8ed217ba300c09d013e109a2ffc58b0cc605d22f8c50f0a2210342f845fd87ea316463045fb9246249c50c45f980fa14741a545f78ea21d3409c45f586d60d0a2f9c13909d61edc46e45f18236053a2f7c7810cc21d822f6c88103c917ae40b8819026517a64de832f932a2602026c32f009a04da2f3cd47056235222eac529129a1fc2197c32f066e285a2e8cbaf0bce2eb22e5cb6f0b1e2dc22e4c4eb117512d625a81328b8f049c2e2c21503f5170e15382a9142d16ee144849f0546))) (q (q (ReplayFast.packedGroup 6 0x1c4c330810f025e221c50c41638c0e048a094c04f10320cc448a8625077d0496027881907f606f409483ff009e0b5c11a87c304560114112855f009e206420083ff013a027c0b1812906ae26f450482d7046a1f0c4cc83fb127e24544838331024a171c3ba8168824b18944da89ab0a521a8c35488dd03221df409281fb0eea0a1c2f6829f0a02221c3f9422b8a0e223c1a641bd8d1205042f583310a2106ce3b9876f143104a602782d706d60d32027c999008a013c4c0855f013e0ffc1fd893f037e26ac4da897f141224444ec8543034a06840de82350f86185409486170e0a1dbc28082868253163c0498999009e01144c089ab136a06fc50481a5037a24fc4bf8911013e150c1ff81a1046a1f0c30a800113b215340f083fb080208ac2af81290abe26641be80e50ede1404143412982661c3c0a780350b06140414340e5819e0a1c158801d0b35013e4cc8225013e01141ff83fb080224fc0df804f0366185c068868904be24444ec8913034208d44c087c30c2a28242af89990962039438287750ede19840fd8887059a04a414f425f808a26644bf41b3808a26644c0804f008a26640df8a090abe089404f80930b1e0ffc1fd8401127e12c40d9891112260394294825f034210b431580e10d4606440fd8775019e0a1c13f82b1006a093c2e0840e84bf013c112893f08020fec1ff89990abe01140df8a09096206cc48880e50a52244c12f8689085a18ac07086a3032207ec3ba80cf07f624fc14382b10a760d3212fc52912220ffc49f825f111e0d32072ca09041a027c2148439042a171c3b68775040a1a240d0816b019e08d43e186150f1e0a1c0ed82b101ca072a0d9c045133225fa027c045133206fc50481bd01a21004112820d07fe0fec04f8045051e013c0fd8205051a068421680e103650a361b5834c837f26f44c041bd813e0ffc34481a1079106ce146849b0365013e1c3891313b2244402283ff08020fec0f3828f06d6266404f80930b1e24fc0c881df009e06841618141085a144431581bd01c206fc35186ab1302157c13f8299006a04cc2c1845d05b60b743b8887f02aa1b2414f428d86d60a1c0d9822d051a0cdc0388316870f2664022897e85332664143822d051a0c5c19d86190f550a3e4cc89bb130108ae29285f102e9058e1ea83870df9013e147834c808b013c02284770689032631380c1074204cc1a080598a4a18c2022c045009e06a450489bd0abe266423b81b107fe0fec200893f0b1e078404d809f0d12000411a83c90f86032414c88d70c4e016440c83310246185406b82b1050d01661fd8401127e16ac2c88911122604cc09186150a4a1b4c06b82b10505013e16983ff092a011449f8163133208ac20083ff044a058c027820d00b20fec1ef422b941226f411582770c521e142bd86db0a3a022c36c8913102e16aa115c2250802083c115460582821894302868880b301641a6422b885210e43c941b384560a1a027c49708f5011602281b103660ffc1fd86fd005a09fa022c431084a08941ff83fb0802058c36a81f903ea0114169804f092611ea36ac2d3086a14a404f809d02c610c41ff83fb080224fc25086fd08f603441c386030c5628243c2869f0d4a0f7c100819902a90836100820d03f519c630b81548c2b1fdc54487fa841f080410781fa8c0b235c3e18234869f200c09c404f942e0a1c027834e82c708140b1417988d605e415f8d6e8b971f0c46e8aa302f514c639f873d0a6a200409c40c987fe08d43e1858f127e1e14294859f09c61b5c31489150d4a1fdc36a88dd020a258c064449f8a4e1b4a0b1c47f02c510de31582de8813127c15143df850e014450b804f069908ae21b85c2844b278c2c64023846a008c09842219892172c33841798dd6172c6248605044a14c40bc822b044236ca1e0c6eb1892172c3028409045637bc6e1853102f20f7c1e044678dd6119a1eec5cb18920f72262c6eb09890aee37582ba823b172c08e42078dd6172c6248605040d0f662e58c4907b10f8e2e583e2896f172c62486148423172c624821083ff172c0ff40b78b9602da178cc4905e10f3662485cb07990bee62484b6801731240058c5518d50a2617d828885470bec151479b8dd6359a3cccc4918a51e5e6248c508f2b1bac6b44793942e0d9c1a64791806a1a140a7478f942e0d9c13f802d03420d323b0c91512221d822ecc2e90bb11e3644485250fe11e261d487b71512221c3fb88010a691e1e1a28a4306991e0e30f88eb0e6914ae39e852a8eff0344216477b9112141a062c61f018a237406a870283830dbc15940c5818a037446e419398921bac2e5819308ce1ddc0e045bb85f6129c2dd47798c2e22da1bac529015a0dd2230c46103c5038e50480ef0399033607180cd08591dde3368d3285f70bec73c89c71cf50bee17d8a0887eb31f41fa453981ba14e23a1c74303b228223b6c0d109b917f65048c6f18f617f2147c28f050d1d5e29487568ed7192c70f476791d222f227ac11f09e9118e23183e48ecb091c143476388d211aa3afc5270fed0c7618e8a3b063d190e07b81050c8513c625284f08ebb320c0ea8c848eb7076462c8c8518c20bfa3acc217013607e23abc88f06d625343db8643020a1fca3aac5cb173217440ff41ed8b9607b23a6cc6318ee1bca3a3c6cf1a7d0c5609880730629) (ReplayFast.packedGroup 6 0x1c12320c675077518f629f85e68c73351c6a486f5069d18d60b786238f7a175230dc54505e1182e28f86308c0b23c42d145ed8f861cb22f4c79b0cda18d22cacd3b0b81041631186f881f7041407d4511994a07ba19dc33b0a210ba62ca834105d1174e61d87968b9b108c48e4115822a1ca218ac1a10629172e1bb8c328b8335443cd45bb933225fa0cbc19709d515b61788c62864722bc45583228a9b0bc41fc453d9b32366c2a4851089230dbc04d834285b7159416d441989220a8e20c82a288cf119439784668a4f34a469d451190fa186a1bfc16f06fd142e161834c8a0f1f6c19886250db10d766a8879b1af102ae2ef80ab0bb9050e6188c330c66050c1a84255863e0c6c12a835c891732840f1425980620aac141423584b208d2015c02b04590a161438a31050911de406850a83e3189c0f844498e121c1c3ba8670887706b43b64125824a14a444485d2885b11942334401900618521ffc3310f190fee641874319090f4e3db87f2879f0d1453a8346879326ac4c243878b0e03dc28343859a8e14046a443618a26178420742dd8f6615b20a7c605029d09363db88030fe5070604d81c0848b017c32641e18e9228620bdc6130e0905a6551863c814b30740524161911e05bc2948785052e0d842b283310b2d053e31e85948283233c3544023804609ca097c50701ee0d2a094c55f02d1036632e862303e1032e447836f0b2902961f186408147149c0ba4045878616ea011c0a500460fec16b8045132a0b4c2a681e10a22122c48189d913ba278c4c0809f01260ffc200893f0bd217c450480a305a206843ba876f0a8605040fd81910196185c216862b0a521a8a065c373096a09fc46282a108ba00d4351887f05b902960228023013e0b5c4ca83ff07f610040528a090abe03642af82d713c61da4245823901a6032a06cc12908ee09342e380d9019504a61c2890305a217c42a180a301cb1dd42e340d98eea034a052c2d30bd1028e4d2855f0b1e05ac382826b0c2e184c051812880771d0c09b4023807601144d2855f0b1e0ffc49f809b013a027c05280d90046150c11a87c30d8e03942f085df068213ac2f8867d02f503961ff893f008a269401d858f0136027404f80a501b2008c2a181a9079208d404983fb02521dbc3b986d481b3282404289bd0f0a18a42b286bf0116195a011c045007603642c7809b013a027c0528093134a157c1fd840100461dd43b7877301ca1eb42f8824511d21de448389031246182c3c885ff0bd6261c176829f10fe19ba072c0450b1e00ec04980d90b82100404f809b013a0294011877503f60644294834b111e0d32011c9a50abe163c1ff83fb080224fc37481290c2e17842ef834109d617c44818927124618e417688e111be0d5c3ab87c30c561294216802281b326942af8401127e187c2fa8611019e24241bd8769070e036454386aa814b01144d283ff080224fc1ea83d3079e08d409880a50a8628244de86bf0dad029629489a50abe10b430b80d306f609143ba876903f60644097834b0682223c444853d0bb900ee34f858f07fe0fec200893f0b26026c04e809f014a03943ba876f0ee6058401d893f08020fec022858f07fe164c04d80a501ca1dd43b7877302c2027c21d81a90a8608d436a403b941226f42248131031a050401d85e906ae053c2f58911122617b2224c55f134a11244de863d0682000411a87c30b96235c2de86310b2a03242e6845c8dab1f0c1fd893f0db60d5c0bd891113ba239c36a86148db726941fd893f136a26ac36a8615122a241c3ee81e10bd6182c1df88c506e51b5628082868d8f23ac06088dc82c31a7c4d2855f0b8e07ec504819102c226f422482af02aa18f414686170682165428f837b0bba16f436340e587f6024c21d8045134a157c2c7893f019e04a42ef834101ca17c43db89070c2902961fd8093087626942af858f127e1da406781290bbe0d0405280e50f6e1d8430a45c1934a0fec2c68769120604a42f883408b7b223444382a0814b033c21d83fb127e177c1a085c10b7a1edc07287f28147029405146c78e2e237a35fc9130cc619742f589868cfb249c49182ec866b366419a8d9a8c73204431c464185e216cc110463d80fa020414645958b2a1662310c07d0b31028e051814e8c0f36646cd85490c820c02302c07b00fe0a322aac5550b210e1e308861f06ca1aa40c880d9070e07ea2fac07b00fe18442e445f18f5a1d9a2f6c5250da516ae3d584458f7a11122bec7ab0645125628e813881f703ec30a43878eea1c0a1a8c6bf0d8e04e219bc0d90c790b6e040807f06821774544859485331ef40b7428f95261772146c4eb11c20b7c3db862102710496198812484bf320c646422b868216b2112c331093d0786488897e808b011413941bd85860d120b1c3510e0604be06c857c8253103c01a827e824b14a444480ad0cf9013e16b85f4808b013c092804512d2244416b83ff07f624fc30285eb0a2104960278819013e02741ff83fb0dfa05042f583310a21011602782d70abe266404f804507fe0fec49f812506ae26f44d589b51412150c1e482350f8604a430a812f0c2e1c143b9876f0a020a1a097c09f0abe013c40c8817024a01141ab89bd14120b5c1ff85430792058c2c78093135626d449f82350f860784094861507f610040a780350b06)) (q (ReplayFast.packedGroup 6 0xc6661385d281b706a42e240bb863e0c64228888f00ea2822057c0af01760a6a061c0c301b60b7a308c9bb1022261a25ec4bd0535037630880dd0e961d142fd88ba8d931df43c58a188d8730c461986c30d92286235ec61f12721af435744f780f213da310c5eb1ae113de03d8620879b250439541838bf6060a0aac8eb0c3e23720a6c6170299010611d83cc807f00fc0208154811b02343fd4433917a2a7445c43d98c261a4a1b9c42304fd094e62c83d8830726942f8871f06e5055e0c18156830b25043c14031883a035c0c28253006213da205c40b08651d3624182c7094a11e2370c7b904fd118612383ee83c7102c0118402800b088462c83f903da1b843a6846103c60fec32980050c651f9e1b5834c8c3b157c30e475187261f5a1bbcc331862320c64283fb0ea20dda2e5cd3b0b82172c6a4413787f604da3f2c875027108e633a8131047208d611e8234823f047c014407380e607aa246c2cb0919068e04d81a2826f0ff43298a0900061d7409b47e1831a11e23efc94112391f6649f83311235015e4cc855f0e11011e023805500ae285a3ebc41308651f562148439142d1dfe09884270efd0406309892902011f360c887850395146e28d8174855b1fc43fe8175055a1f322e5c5c10b96200c6a34315895a0c523dcc0350b61153e1b6816682ff153c2b1817e8ef704442c9476984c21f52112c24904fd07d63ba876903e906de0db8c31011e05f46058a591865017e02f82248ab72aa42ad43cd83421dea0f1c1e3042308441e6478f84221ee21dfc05f077d173620985cc889724fc22540eb873606b4301400f801e03aa370c78f0dc1006e0d4820c8033006c00c8632803b008400e86328fab12b418b43b18c9e0ec23e9c5430a5d191e01886468fa3184c3b886e88c8f0aac2794251941208543234237846e09422c6c9e30b1901167178e670089140e21385028f9f0d0409c85670bb51f3601a82808f97049c2bf85928f93265c2c247c7813a027c344842709bd10462ac8410877f24fc1df47c58c26265c08047bf932e26023b2c613132e22ea081c40b0ec903e607c81030fe51eee3e187c1063111ce4a688d688df11bc23947b9879a122a3dacda5028d1ece08187f68f63184c27c47af8c561aa229cc0b30a7204e237bcc610bfa31f437b47a98c5618a40e1417b8ee205ea36ac58f06850f360f684af184e174c63183cd0da91e9e4638e128d5704a42f543d987b21aaa18dc31b111e1fc2243c6890a861c0220dc41b090d1e964de85650e711e8e10b854303f1057e1f6815e8f43104c2da479f89ea104c20141eb941203bc0f5460f9252183a3cec2bb098d183e30788eb06e51e6e2eb80ad032d012602481368f331ef421d4797824e100a19ec8110679057e0af8a18832f239447381968f2b282425180ef03850bfe17f848a8f23104c0f3478f87d2174c215474d98b231843a6478d991a07ba3bdc4e302611cfe39f83b88ddf355426245058b1e0b6a0bcc20702f10fc627b86370ddd022e504862901160fc4282844e8ab728243c2862901e6156c1f84505815e1412298c7ff0a611db603c83008d831edc471457b8f761dea282c8df0af6141409c420b8d820a820f4c20b03d11d9e3e088890ba91aae23086ab03c51d8634482c080b3016409942038236080a3adc6d11a7d089e6d282268e9b0fdc36a463b8f5618ea3a4c6290af507f60fe821e88b718dc382416982d201f21bdc68908b5097e1bd825e8d771aec35e8a188deb02dc1f046f39aaa17ba30dc5951af1171608685c48b97170437586f508ca194c23143138a521e1418945719b26369a0cccc31033230ca25ec1910ae10dee6378a090c360dec37944158b9630c21a8cc3106a230ca159c36b056506c6308841481d706c400980ea842712f4109418b8316084a25fc4bd097d082e144820a83fb0a240fe44c58f2a1312343c7951afd17be3ca8d7c836f06dc3cc408f811e1e620f7cca703dd164661e87968963271c2588a08889305c4224424580c20912278c4f11411019602f8064896f01fc34342cd842a0b3221dc06b0bdd07963b981e487230e4421d42c58aa6164208bc397022d0976162825c855f1ca4157860287cb12dc1f2455d806215723a1c50d081d079644081e4804f070c01381ca8e5b185c0ab46d58daa1d3237cc095081d189e45788ab0c311136165834487bb189437c41e387ba078a1ffca090c4e11321dfc7c107fd0d6e31283be851f0d04147834a83c3320c642835b03c10bc617883f6896f316425b46fd86621bf238bc1a90eb115ae2b5829a8dfb1f043bd418f831e089a370c6e10f2d1bae6a9879a8db70b4c24845959a4e165236ac6ab19191b1e07c86148c9b0d041d085ae82c315a40b0402b84c200aa082c785020915be3c2829688a3114418f856f111e09d227dc51d0bb90dee17880050eb618ca157c617117505460a886370c99042e085876c81ab0abc27d81388183266406088df01aa03741bd46bf9522021a2dfc5bf02711aae1fe8c6e8a0f1edc07d88e088031edc20043b399060ecc64242638a0e18d413141d59906321401dc1d5007519f647487b711c110ee085843a89db13b41b9407d810601f404085f28c3731bc64686f30c36194a0eccc83190a07640ea822c8ce3087470f45358a6a221c1d4466d9a8e201c6a4464d8eea) (q (ReplayFast.packedGroup 6 0x399c26c417d9cce129a0a3ce670811002e1e081b702fa309c1f0859118c20fd428887470de636446d386910c96387c63b87311a4e34ec2e08d791b1a368c0a38e071c3638d41e182a3001612e425f82210576131c15b84d7059e087c1448e9080cb1504032405f8c92093a020c08300bd005e00b8040844712ac11142d988c2282a024c2d90091102e1c0840a85930b2427241c9839228220d6c1ad141106760ce818b829e062a029c0530ba5132647384ba85fb0aec26442f786821b8211fca0b047e137c17e82f68c6f0d043dc42238446153a2f7c00b097231640db45ed8a561e922e5c3b308c513b64d285f109d613b21acc35905ea17b22dec5bd0f3512266378d331b0a126c2a68d270b9634ec1598d9109110e6e69981390ca61d3c23185ee819b0e6c06645ef870a10b22f6c6bb07e517a61b786b0863726d44d5850111861fca127c7bb0635019612787f7111e17b2009cd291a76004a010cc8500ca320a00fc021003e1cca2e1c07900f618e22d4c081010618e22cfcd1f03ad165e5058d71057e1d8a2b6c93512461caa21ac4350726156a24bc49708f1156e0888318890713ac1e643838706120a1dbc9bb0df50bc617883b68aab01a46bc45318d1209ca24dcc6f0935031e3e0893f11c2031c0d543b98a560ee2278c56d09e1120e16584830aed0ee61dc81388a5f170415944f198de31dc27881ee83af349c0eb43bf927e0efa24dc56d093500ce22d80330f71075e11781d689eb0b0c3c344f198b21532177c56105dd138e393872511ad131620f87e489831d3c09c42ef9416091c24182ee829b26940b58171029a1c1a055c233015604e21abc357004a261a257c42d0eba0fec399449b98ee0eda245cd851b19084669382108643282411681c90b850b1e163832087cf34a41f3447f88220a3213dc9bd04f511ee20f8138886f10dc50580250fb616aa21bc2cb069a223c3ed862287f317440ca43f7929a1d7a18cc41308050b7e0a783191815075e37982df0eee34ea0e4c0710936075c0e441f383221e040f943e9835219621f1c5cd05010efe19886e48487090c142414f829e174c2c886ed07c10ede62c873104060ff4637854c829b1dd40a64379911e0d22199cb990ba20f8a0d6c1ad06650d4e20f8574869f07b42fe42ff8a6214aa0bdc55f134a05ea17dcd1f0de60b7c2f38d3b003a1d74693856d05fd01be03785d30b221bb437a411d831615b4605842a80b70bec02d405d83ce07b425c85fd00b9014e029811c85bf355c2f742b39aae1a1a14ecd570989094e36884c0845f1b446a042218d9e1302108c6cf1a8107be64781ee8407323c24541b7836e3192005c1b70015023e0478c6483db023c63341e7811e002a0cec22107ed065611083f883170884631414f83da0fa205bc1ed095d01be05b83e880c30184037806712820dfa02fc07f00bd010600a8040827b08441294049802a0122091c66905bd02e640c8554815b064403b80b90bb9022e03083be810f203c31d406580f60eda02fc5750c1a1a4a02dc4b900b50176288818a80b71b5c0c5404d8fba0132029c0b7095d01362928064804b00942c6404989b6138a012c0251032205c0b7835a804b205c4bb804910320cc40124049809217ac40c881705ae013408d8a090f0a1d440e0852514120e842cf8052809b01242f589711032205c16b805b009217ac09d89710566027419684130099016e2928a09127e016c548808703820cc4283861d06820e842ed405b927e28240e083a1029e1872029c39308261dec19885970c39013650481e7127e156c3c2808a809317ac091897112ee20445608819102e0b5c02e811b003600240248053081a0132029c1a9094a11941c9852504060e8408d871708261f5c2018949066205bc02f85ff0e26008c28d8923124e0924175855f0b52016c2d2834d0c3a0a0402b853b015e0d3a024c3a1129a046c38b8049073a0e7c1bd8689053a02b2024c3a1129a104c0248203023606a409d82150b8a14bc3ba809d00ae0cb42af8705019e079c09e40498a4a046c00d81a9094a11e4201833102de017c011871308a20d4c029855f018201240fd8775040a1c140ca836d069906563c980550396228c21b405d92ee206440b83310049016e2af836900b60d0409c85ad0ede107a02dc3790f6501360d484a508ca0e4c08d847b08fe100c21884250f2501260d484a503220864166868f032a0674315804900b60174117834d056214ea024c793009a015405d84f100910d4e1a986370eea09ae2af863e827b04f422d83310f72141c135413d8eea04f4201833102b6141c1a087430e29048e3878819102e17ac09d8122835f18940d744a980061c82237c4f50efd0ce623782a282cf12a40b3408d811a1fc2117c3390501004e2f485c0801b004c006822f068911961c9847880d31704375877708c900de01b806905dd1cae47281588c3b223c1a645f98a020a0228dc50d0a350b7e2a18729026102b62fc8529015a13ac16f867d0c3e16622fbc5e30ede18721dbc0830bed0bd66cc88731b3500e63b883b6805f00e401782f48667282425183328e3f18a4357457b866215ea18ccc1d08560c6236bc6f70a21130e2f288870bb5029605283f88843081421084428983130426187771a7d11464a686d687c307b41f0431f83121aba12fc25f0915) (ReplayFast.packedGroup 6 0x1b6424f81890e6e0546086842302a110f66d78a0b133217442578c6f01721f2421e44af9a662e14605875517320c642a88c591b0a35bc05b805303da079c0c5851108121d1c2b382bb056e0c0c505819508fe15546c6821f0d220f0400e84690f6a0a8c263861b1c5e11c42358d991b36152419a821910fa120609b863302f100766998b85095e0074216446585a60d32218c3310c4510962ac80af0e050b2e1c982cb0aee12040d484650236067c106842508621e4a320c46318b206522fec1ff00a6126c64c858c8bdb06443c081f88af728240d482150f2913c632e857b02dd0dce4a487dd093e0dcc48d427580fe09d20d6c09f013a136c00b8311035a1a221bbc0b700a607b42fe8c6f03fe17b427883770f1912663b8836083d3151c71784d7093207a220cc4c70ed61a442cb80699a3e01a214ecd1f05e107a620c829d03d1114e24e8499053a07f420c83031c5d0eae198812e81f70b6c174813900ee000c22940f581f60eac45b80f50c2904be4a48529025e19aa1c3c785111e0e1c065463f86ba36342638609053a151c0fe8e2f0831086610c8a0a8c370a7420c81fc887b0a5c21e80d90662282c2af89490f0a186c22380cb0699186e0b7868b1236028c24f850d0846089409c82e30d8d10f62c783ce84331eb443b86188103347c30d40798ca2131a00ac0790101004600880150c81059e21e821902cd05f671a817c893338d424c43c39c6a0f0a301ce3302f90b3e71982ce898f38cc24c449d9c12386a238ce0708e108be694822e883338ec20c41b79c7606da14ece3b0939093e14e824e85770aec12743f58dde131a159c29d098d062e0c583f480d301a415942f180d235ea08ec11d05e1005e0088016822b069408a40498022012208ec0530239102610984088b2b144402d840885d70bac011457d941626942be458187261e8218ccc59170a302c0a78c610c7d067e08d8318833330c46198199033d09be198826e8a63104c1ca877a895f34cc1f284af0ba513e6365853087b31dc41ec41298b1e0854021858103f204a42a142358292052c13f4129825208d221fc043090d003604e800c844b089421f44b58c2624a432a84b480e71b2c504821500e5139e026870f0bd51036299821f1b32366c2a48d8d10fa1cbc20a8d790f1e16521a9c6b30d6e0d4a1afc8190b7501ce039856a80a7014c16f431590ee18cc20642618eba181a120c26106d60c520f9c1f30686223c1ba4117941219240d280ed04e615fc04e858f0dc62524161834d0c3a12b436684130236191430181170e521e7c30b80230492090427c8909120e0dd429d819106be139a05dc34b09de02ea31ec7db02c2142a00ec01d0c79192e161850b0142032a322c645037901ce2a1807287b31ad428983d88c9306f436686888c8b104c3e545658a3604ca136c9bb132e13241368980852f1e142b282db052e1b52220c5650881103609b8192870310341c085b48b2f361415f8532832b2e145cc85d1032915166c28596827b13ac3604005800a151409e463f970a18fa321c6f303ae007c2d481430935159e05b814f03da062c1fa851103ae1bcc2b3878e8c7f1744178425f98de2e140a78b990eaa062c12f45ed831631da12ec115021a1c0412e86888b63154c2d845798ee2184c38244c98cba0d6a221c629137a1d242218656897f26ac26444938ad20ba2040c081088511062ac85df088111fe231837707c9106e102841a88570a8439a42f185e210ac1bb8c0b097d11f64cb89bd08fd09d603c808104e9119623e849308c9104650489bd0d7e15e2205c4110eea07d420581fa88e71f0430f89bb08e5063e6c282bf031d110e31487850bd9097e63b825e864f285c19382050885125e23e84968c1712c432240199b32366c00c854506751816099833105b914161a088f70a09088e21c82228b671e6409945058c0a0d02205c1910a090f5e2f0860a804f282407782150946009a021c10d0086027c014423580020e82037c06f18c22e1463b8731040600841eb412d811e079a095c381081604ac1b5812d068608d434443c993160f2225ccb8509710fe660e8b8518160f841fc4193970a2e640c9454d806a1a0a199cb8506650a662a4863e84f7027404f856a82ef14a44a480b902ee0a6413d43f98a9a16cc1fc4567803e16a40a144b9973217440524013802635e213ac1390f9e159c2c7867b04e905e66c28d3308d612e40bc463f866a18ca2b5c6cb024506be31f8a08818f06bc4dd80c70ad6162437e463f88a209dc0b743f9970a0fe2022ce330089064e2e881928c7726e4004456f9252193c48e4161929205842b74337817e0cdc09c45d39a3e064a2e0c2c30bd10f5e1eb81948ad714a44a481af13761f0444486fd0fe615ac32183408b231ef413dc94d04f5119e30487b50a92119c23442698c522534294878504d10b7e05b82de83931cbc0e482b48a8338cc7038e1b008b0f040224371933226f41ab416786e2059a272c13b0bd513663048e331c0e05f470d81fd1c5e0f0c0a344d5927e14a40b787850e3d132e03b805e897f067439844b98a921cba24cce3b093112ae71983c2894f10a43cb40538a96014a230c14703f90a8e70382a28813347c110421d843a13521e0c64b09a90a8e3258e208513364c6d4424f9b22132a10fcd911b51079e0f384b8836f))))) (q (q (q (ReplayFast.packedGroup 6 0x7842a183010eb21e743aa825f056e0bec2a885330d220f040db81fd028e131c15186091b1a15542318c590329089e18f86a283bb0cc42d541b587820a8c0cdc1b7098e11820aac9dd136a26120a8c3031bfa28244a084b113560bb436485dd00f201dc12886a2821307741838305051e06443be87a9076a10aa044c4c91416157c2be80890266026c09d87a28157041c64c8b851816053c05b805d069e144468f8221000613241818dfd1b5e31bc50589990ba225046b7849104be08440eb87e71a661bf429483310b5615446c280c502de04cc127851b056e0c0432985330d220f040db81fd028e131c15186091b1a15542318c59032902262648a0b133225042af83250afa08cc326816f02660d04291850d011216b409c80ab12361dcc3b7878b1246107a083ca091416000c4cc89410abe16ec149858913ba27641d3898100ee12c44d581510c3e17d4475892311fe168c100887f064a07dc08381090b0e19ac18b87690f8605520a8c003141626644c089ab096216241d3807702fe0a4c6c285bb13b227740358c99170a302c0a780b700ba0d3c2888d1f044213241818dfd1b5e31bc50485d11ade18e40a88665120217c427683510a3a089c1688171030e2e6412f81d705760adc0cd8d8d06ba0f9c2a883e51a66307402181b5087d089e2c4800302fe282c2dd8151120213b44878639133226041498d8519322e14605814f016e01741a785111a3e08841818dfd1b5e17442af8d6f09221f9c12f8d3303ae154415d835d056e363410f8691078206dc0fe8147098e1dac1518e130f4e182446888bd1b36145c41985a684031aec06e81b083ef282c2af83250b5a21cc3b785fa836b150c128419b9bfa087c34883c1036e07f40a384c70ed60a8c3d38609117a20cc6cd4151827e302c2e88c9902a20b4453a866902e2097c2948dfd1b5e000c1498d851ade32645c2814f016e01741a785111a3e08840eb82bb056e2e642c4817f0c72282c4cc8981135612c41d380770b7627644ee806b09920c0c6378a090ba225040c3887f068e1b0c04f86890a86094460e83e507ce0d746c6821f0d220f040db81fd028e131c3b582a30dbe18241f986a882a31624001817f0c72282c4cc8981074e0a4c6c285bb13b2277464c8b851816053c05b805d069e144468f82211bfa36bc2e88d6f0922097c0eb82bb056e1f9c294815080f312c41d186df042a134c35381b707e607f42998079028d061e505855f064a08cc1a081390c9a16b404885a70eea1dbc2b681f71432027c08385430de2175a0b8c09b079d05464d583031bfa25046b78a0b1a6615441ae8d8d043e1a441e081b703fa051c263876b0546384c36f860911a20bd418083f30d5e1b242e781868007000c0a88a0b004a05c41698a0904ae0b140c48411058a095c50584990272091430241898b16163c1a1888f06d601220a8ca0b004a05420bbc5e109f505460018a09058a0b4c0a8858b0b1e0d0c447836b009219740f841519416000c504815082e328244de86fe82a314a416287850c5225042af89a501b20cc42d5816f09aa04cc36c87d90da606240a8413584f20cc42d5816e80230f1c543819a8007004438b8003018f0b4c063836b0699031617187b70c3a1fca008c1a905a600ec5058011026a03143f38a0b12820044169803b0c9e14a44cc80250e2e12642af83c702e218741e941358ee2193c4a0855f0c1e2694080865f0682092420786e1046a19e409a82cd03f5031620e81a90b8a04341c881490dce1d82008c03b002102fe6058b85016e053c0f6818b0a2234cc3a38d6f0ace1034505403b835216242c5858f05a60d0c447836b007500465058999000606a44a0855f05a602fc20e8177042a1714086839103f21dd43b0809d013e08f400882390dc21f0c2f085df018a14a409c82870c3a09320bbc17706d60b4c1a641778a5202fc5058025000625042af84c9036a34cc38b8c0b0ba232640018a0b02ee097c68f8551060636146b78b85016e053c0f681e71732062c28884090b3e0aec6378daf183a26640128e1302fe31641fc847f0aaa00746c68469043e089c3da8229043a19c4229846b1b32152419a821903b506d619885ab0cce05bc099896d0fb2146c051867d11620c8c31385a5066e06d20edc41502f304dc0bc40bf9416000c0d480bf042a17140868775040208140ae40bf9932000c50580250e2e37f468f80bf06d60b4c1a6415d89920b4c4cc8025094a25042af81db066216ac0b781330cce1f6424f851b12da108c0a6867d08b6057438a41db9332157c162845d02fe05ac0678077074613f40e185f303b605b40ae85e10a9e00cc20b8792824b1dbc2f185ac817f30742e88a0b133205dc6d78c6f095d000e00180be822b25041ee8124817f02fc1b582d3069902fe14986fd09e20d6a001c1a9000616242c5858f05a60d0c447836b007501262188132807714a44a085ed03f2085413140038006282c34f400380060dac23240038006045427c4003800637f45058d1f05a61b6c01281a919321dd42e28c1d0879000e6fe8a0b0abe347c29482d30db6266401284a30352250464c843d0dd2033c0b58c1d0c2e03bc086800f0ec20e640248237061a02fc30e80f90b3204e43e6800300750f4e057813905c60f4a2bbc529133225042af862901721e1434584d502de) (ReplayFast.packedGroup 6 0x1abc1e786970f5103b650580091332157c2848a0b0012099402685eb0ee2193c0768a0b1332099402685eb0a521dc44a0858909320e9c0bf813905c61edc3f985b9081e19fc2ab40ed8fb218143428341081e163c1e740099416000c4cc8009037e205c06cc0b901b20e84198857681c3191c0ec824303a9017609b80ac805735bc50586090eda00fa004c02b001201ec03f82bd004236bc64c8b851816053c05b834f0a2201745048a0b000626642e8855f1ade038412f80ad04a608bc68f83e70aaa075c0768a0b00f601fc15e8d6f0c8e0f3c29e827b05fa15c470986910452134c0db81fd028e131c3388609030a122a076ca0b01da0edc6c240ed9ade347c2aa8a09049e363410f803f0d2208a410e81b703fa051c26386710146384a070c21709221d6404d82d10a86046406740ad98de302c64c8640807f34cc2334009807e27744da8008814709ec1e74095846608aa01fca0b099200fc2c4858b074217ac0ee403f805600fc16b87e7141613242f585230cc6206416b8a09066209e43ec80a30a3625a449188af116202542d2826a812b13241988491141601e44a0855f06d2025413d85f70a0e11ea04ac343111e0eac07c877d08f501e64ec892703c900fe056800309920c0c015841d1b5e32645c28c0b029e02dc1a7851100ba31bc5048a0b133217446b7813f00d620642dd829313b236141d3898102fe347c03b84b1135618e4110807909a219a40b88b9904be075c15d809510fe0f3c361827b013e1a24709854304a230741f283e706ba363410f86910452134c0db81fd028e131c33886090c0e03840e181c703be00fa04aca0b0abe08cc24a818680f3326460580030992347c505881902fe18e44cc8981135612c41d38077052636142dd89d900d60c0c0158daf0ba225046b78d330a52012c43f86c300f20b440b88b9904be15441ae8d8d012a09ca03cca0b1282000c264806b10320a4c2dd89d9133226040bf83a700ee14a4025887f135612440628139128201e445885fb0ede09aa03cc61d09ee1df436482a10d8a01e2056c02b00061324505855f03ba05bc3ec832310fe02b419740dd899205bc43f87d9015b26ac45885fb0ede09aa04acc99170a302c0a780b700ba0d3c28882210e8e1bcc15d821f0d2208a46378a0904f6027c3448e130a8609442698c1d036e0f940fe842d028e11a426387b50ce1022604a88090b060a7a03cc80902b1012e2588a0b1332157c1928233068204e432685ad0b4e02443b7856d053e221c43987f30f861eec53a8316805732645c28c0b029e02dc02e834f0a22000c50584c9009617ac68f82210a46198c2c588111b0a206416b83031bfa36bc50489990ba235bc248825f03ae0aec15b8079028a187c2fa84b711d6108c49382491046366c2998691078206dc0fe8147098e1dac1518e130c1212b46c6808906d600ac14183310da502260448d3304f215444b4835d0cda037425d820080f3282c264804b0bd6198c40c82d70fce01e4044c9dd04f101e66fe8daf0006282c02588111b0a35bc64c8b851816053c05b805d069e144426485eb1a3e08842e882d70922097c0eb82bb056e198c2c58819060631bc699833104f2146c2a889d9060214cc34883c1036e07f40a384c7054618246c6835d0aaa35242d483b30c81012e50580031332055403c804b0c3e23ac2fa89270abe02ac19280891b32041c25b87ab0a6e04ec0b782491246108c0a28c99170a302c0a780b700ba0d3c2888d1f044213241818dfd1b5e28242e889411ade02b412c836b01da0b442a1875904be075c17e82b7021226ec42788e2821336646c285330d220f040db81fd028e131c3b58e130ed201c41168283066200d405140ed86d60d0c2fb821b04aa182c18e40ad80f2041c50580031332012c25b87ab0a6e148c26483310dfa361464c8b851816053c05b834f0a22347c6998747027617d449388eb0c3e14fc03f815500ba08841818dfd1b5e31bc50485d10abe35bc19280891b3202b43ce82d103420adc2a1875917321d5412f86430aa214cc34883c1036e07f40a384c70ed60a8c7098609095a36341ae85550e5e0f940388251183902b6505899902aa12441978a0b133217d4491892711d6187c4a084b113560bb410081f70996130a055c9990bea249c47584b70c3e21fc41980dd040226ac25d408990f621cc10040799416041c26481dd0741012e5058107099214a402581dd02dd012e50581070156000c4cc815519322e14605814f016e01741a785111a3e08842e88d6f046a0cfc12f81d705a228240448a7514160d1c04f85430d120cfc440887f05aa19a46fe8daf000626644a08d6f0212361402582bb0f560adc03c8a0b124605444c288ff0b5501e621988e502a20cba025c003099204cc5058dfd1b5e26642af8d6f1b0a0aec15b87d91b0a282c19f888110fe0c0c6fe8daf1412108c491804b060637f45048941096226ac17686c90bba01e403b82510db1012e4c288ff0da605d4112804b0502168428682a9054e0aac180833b0a661a441e081b703fa051c263876b1c2612b40b3876901da02b40fd820503a508d65058a09020e02ac1688089110221fc64c8b851816053c05b805d069e144468f8221000613241818dfd1b5e31bc2e88d6f1a661bf409a83310b561f643a38d8513ba04cc491813b0a36)) (q (ReplayFast.packedGroup 6 0x174412f859f0b2e1a4460e85ef08120afc6c2879d045237f418183c117321a846998c6f1412347c2a8807080f303b43048d8d001211fc62c819480e304dc00f85a900cf050c1f285551b1a182415184c70c3638bc238854518b2007202fc55f0006282403c8067012220ac40b896900be000c123816f06e61b8c1618125128214dc1a2827b0a0e1534259405f81ce000c3718d33058617a464c8c0b0ba2097c50480670122205c0b78d1f0aa202ac70984c90fb2108c1988133093e017c03b80710a520b0c285861d0502161c2ed85df0b350246033807901ce27644ee800314120484048883901a21114504807901ce019c09089dd13b202444cc898101b9034619884c88123000c37182c30abe25040928091083a1b8c00082dd0c46223c1f5809d04f61a2433480d10cde0d04282861f0549024600186e30586157c2f48125083a26644a0816f12362604294855f026a14a424f8091021e044c0a083f6826b04cc31286a90226024417680350b5d0496123852912821f743ed861d09660a1429b81448243019c03c80e713b227744cc8003058617a464c8c0b0ba2097c37185291a662824264833103ba04cc0b7849f0a361cdc68f89230aa202ac70984ad024221fc4c0894113561b7c36486d88243248c21189990a522504048812080bf282425682c30a52250402f82e506e502ae6fe8daf19322e1405b82df069e144400186e31a660b0c2f48c0b0ba2097c3ad82bf1b0a30742f7840905660adc1818b9918de134c62c81b7032a07f423f8419028d0246294855f096226ac17685ad0ede06cc261888700ee19ac02f850105ca09f2033c07901ce266400182c30dc614a42af894100ce01ac40c898108ae117c25880770122091c07e887f02b2017c03283290b360a12048c003058617a42af80e71032115c03b8999130226ac22f806b00ce01e44ec89dd19322e1405b82df069e14443718d331816174412f875b173230742f78409057e36146d78c6f1bfa024443f80ab1a3e1b0c31c855107ca0fd4297842d056e165c17886911b1a04d2048c4b1133214a42af8941024a243c47f861d0bea13b42f8864d0b4e02440a087f2824b157c02f806506560b942d3884909da1eb4211812482b3091c4d589d913ba14a44a088ff0c3a12cc1428035049a160c2808a1902b2230418d415982b21aec0a8c6c5027103f620e824700ee12c4294894101fa091c4ec85291282243c30e84b3050a00d412685af0c9a0bb42db86bc81fb017c032832b0b4e212407e8124826b182407641258272157427740e780f2000c16186a10dc617a42948a09128206a4252800d12ca19cc4b6802513ba27642648125141206a416184a50ce62594294855f128200944ee89d906fa115c03b813510fe20e40a88941121e23fc07384ed041622f20a8c05f00ca0ca4172859b050904d62af802508ae01dc1be896d0352129433989650a52250409a806b00ce157c4a0890f11fe039c2fa84ed0be20244326413580be019419582e70b4e212423c84ed0f5a136c48081390186039a092c33103ba04cc0b785ff093e146c39b81210b42049403b861d0535049625285291282017c17283728243157c09289230846157c090807709861ae42fd8135106e1eb40af874b098104d642484b7098904862af805f00ca0ca419582e5109209f445085010b36201c3a7815e80f3054409a813f141212940d48c99170a02dc16f834f0a22000c3718d33058617a460585d104be1d6c5cc8c1d0bde102415f8d851b5e31bc4cc837d06ae26ac4da844d013e01e4339887f107222046fe80ab1a3e1b0c18186390aa20f941fa852f085a0adc2cb82f10d2236341e086090546131c30d8e2f0a8e11c43d3846b0866316449181e1040d01e62af80030586027c2fb867300f2059c2f281210305059e16189410b5a16bc3ba80350c3a18bc0c881fb0cca19a42e68230826b009409a415186be054440b816f04f213220a8c35f0269051601a824d0d0504d62648134826f28240d48003058612943398dfd1b5e30742f78b85016e0b7c1a78c990a221b8c20482bf1b0a34cc2f48c0b0ba2097c3ad83f5056e0c0c2a8852f0b2e1a441e08b9918de0d746c686090546131c30d8e2f08e211ac2348c59003a065423f410987ce1552083c10d042a09c406d858f0eea0f5c36e40ed9bfa0c0c0da40e98ce2135c181819a8107157c3e8407f9b0a18243da8d991b360cd42348877026e174a01fca0b134a2e142358d991b360cd410c887d02f100ae015807f007d01ee36288090ad9004e361887906a10026699801280072504004864f0006004450584110c1a020c03d80ed0ee226642af82730fce0b4405ec215013e1a242a180e90e2a1c0a001c0ed00060b5c1b5834c800703b4505800904ca1dc4327855f000601343ec81330c0a108c3de834108761b84143858f05220d1a001c003141626640df8a0902aa03b400480bd110221fc32789410b120e9c4c087e7079e01dc25889ab05a2027c344828b0a860944073c529059a1ea435440bd84ca1dc43278a0b1332157c13385130a1e17ac0aa82330e4610bc04a8139074221c443c80e7077a11541a98a190d9202f207cca0b110221fc4cc8265009a17ac0df8a0902aa14a432789410b1212641d3898102fe01dc25889ab02720a2c17180c50f6e0b343f982d10b9e) (ReplayFast.packedGroup 6 0x24fc03a824700e6107470980e90c12363403e85430d1a142c30e84b3050a000433082c90062035c2c380351016201c01383a501fe0fbc158858313b20a7c060407d8006106c20e805f0586091c2e08a0900ce04342e2820f0eea187400186e31a662e14605814f1932017c2a587550936154449f8a09042a188c2ea866b0f6e009c4ee89d9076602b400482f11ae210b42af850b0dc20db42ef81c880eb347c00f84c9132e0c0c02e80030dc634cc64c8b85016e302c0a7834f0a221d1c15f8d8503da282402f8c590b2a152c2e08755093615441598daf09121a44266852900ce0b0c350893f1bfa03b41e08609036e36340fe8147098e1dac70984ad00ea150c285861d0476096c2c385d5050a200c40688d10572194c4c080bb015a1a7400483730c4101d65048daf00061b8c64c805f18b234cc5c280b71816053c1a785110e8e152c2e0875509121a446fe8303003e0afc6c281ed0b2a126c2a882b3099a0f040db81fd028e131c3b58e1300ce24fc161821503d6187403a40278cce009a03ac07701de14a42ea866b00ea0a6c3db88cb11aa025c34c83410e2a06c202ec0030a160d9c1b68d1f003e1b8c161805f0c3a34cc64c8b85016e302c0a7834f0a221d1c15f8d8503da31642ca854b0b821d5424d8551056636bc2448691099a14a4033810d132e1324198802700ba091c20e841b00fa1dd401880a70dc613241988553132e1f743ed82c30bd60cbc22e837d02b221fc07e40a785b212141d7815680fb0cc42a9893f019e037202ec05f1412000c3718d1f003e170403382c30c3a1324198802711fe154c4cb83030a160db429486a1127e36bc15f8d851bfa03b41e08609036e36340fe8147098e1dac709805d0a8608ec142824d0bea0d042ed8563014e04e44c088d10a4101760868a09042a171410781eb0eea081403b816b08ba02bc6b881c906b9009e4cb852909d2260c05480a7135626d43be869d098617ec3ef401f9412007c00186e3009a193c16186a1127e099403c80d1076224a4309856f132e0f6419880a112ee05fc2e4401f80061b8c6998c99170a02dc36d8b99058628242e88053069e14443a381ed03ce102435081a9127e36bc15f8d8500be0854605854b021a108403381f901b6083c0ff85fd013a31643ba855101a212241598dfd04121a4418183c101ce007c4ee89d912da009c709815d0cfa1dac6b884c70c3638bc2a386091b1a0d742aa8d49076602b200fc0030dc634cc5c2805f0a961b6c5cc82c31412174460585fd0aa236bc64c81ff016e014c1a785110e8e316424486910d4208540d481f9013a03446fe82bf1b0a07b40f384090566082418183c101ce036c3ba810d041e019c210893f122e0d5427f869b0d3a1a54493801f141206a416186a1013a03444cb85290db608542bd80e309b601dc03a8017098617640bb888d0d12178c2ef819705da168c26e87530c2e1de40af81b1016a1c0a00fce1302ba01f43b58d71098e186c71785470c1236341ae8555003e0172013ca0903520b0c04e80d1132e043410a80ef004e136c00b868909ba033430b80d304d603d4385856109521c52073c00314120b0c350805f042a06a40fc809d01a213244cb83031bfa036c3ba810d041e019c21086db1b5e0afc6c283310c3a154c37480cf0e12185c057863901ce08540d481f9013a043426d80eb0c5a121a073ce1302ba1dac6b8863e81a306a433a874c80f304fc04e83790091017e03c800300be1dc432789410dc60b0c2e08067002214a42b980d1048e107413289dd01ba115448d89410dc61a0416187710a1618741428587080211dc403813907da109206ec3310c3a0a142a9824d05ed034600182c30c3a265c055c9290c9e0f64309877111761094275407980be25042b7405f80be019e2c7827280bf017c001806680e30a4c37e406792821b8c16185e9111204543e08529011606443f983450a1609b418783110a5222244a08a09035206b413a87a908e617cc0d5885b012d017e60e85ef170a02dc16f834f1932144400186e308120afc6c2805f1ae21e741618daf181628242f485d104be167c2cb86910452019c04880ab0012363430480e91c2609ec1a240679b5e000c3718c99170a02dc16f834f0a22017c6b882c30bd2302c2e8825f0b3e165c3488c1d0bde102415f8d850f3a08a45cc8c6f01a2132400186e300f20cc402f806712ee199c68f862300e2223c04e83ea80cf347c50481a90992000c371807906620b0c2f4852900be037400186e31a660b0c2f48c991816174412f85511b5e2e1405b82df069e14446b8859f0b2e1a4460e85ef08120afc6c2879d045237f418183c117321a845048c6f088e188c44783eb013a04dc00f806681bb05bc038809d07d617b444783650755034607686091b1a002423f8c59032902ae2e88b99181630746378b8508fe31640ca4091858606a4252848d091e0e3c344870c80e3000c3718d33058617a464c8c0b0ba2097c2a88daf170a02dc16f834f0a2235c42cf85970d2230742f78409057e36143ce82291bfa0c0c1e08b990d4231bc0388a0880f336bc00186e319322e1405b82df069e144402f8d71058617a460585d104be167c2cb8691183a17bc20482bf1b0a1e741148b9918de01e409f8daf00061b8c64c8b85016e0b7c1a7851100be35c416185e91816))) (q (q (ReplayFast.packedGroup 6 0x1b6c5cc83190ba2046c62c894d1a660b4c6d78d85122624440d789d913ba1144252801b035200ec63781f3097211fc04e809f065a11e400580010826046c16986db129a07cc04e809f065a100c29482eb0abe0d3430e80c50a760dd40c881fb0eea033c02b83410df20f4a005ca0b1ae20afc28584210596024424b800906da0d9c3ab853b1c2637f40cc82b51b1a0ecc18186090a8e38bc68f800a804b00942c6400f837a184c3b882d30db618742c78929001e0004093800d037a027c196803f0a160d9c1b682d300d1003e50483d70062003a01fc001080e129a012c03f00021b6c02a81bd001a142c04f832d00020b4c30e858f024e0db41b3855b085201a450483d7013e26f4000855b024e24fc21a828d0882265c012832b081611b41e8818c80ab282c000803f024e0b4c1b88a09035208542e282c1094a088c00d8205013a027c196855b08f210a43c98055039a05b2034c1a90036125c193402585a60004175802306e208ec50484a50fc1004600089410712193c008877105a609a42948a09035212941f48479086e099450589a70742157c1b080250c3a0f4c384403f8db600fc169800104d21dc43098a09132e01a40de83e90b1e1874212806280d300fc505869e80c7184c494864f07b2196a01fc01f000210dc36d8b85016e2e642e8805303da079c605818b193214442048d330606307419982d31b5e36140d781a9094a316418c875b007e0b1c15f81bd001a142c16580171bfa027c0b08e13056e0cb463784d3033e11e405282eb08fe35c400180090b2e063c6c6876b0c12151c71783c3059e07f419c85451a3e007201fcc990db630741998b99000210dc0d7831918b212940d484c90742265c08d85d105a636bc5058371004a018c68f8c6f1bfa00fc5058529000225041c9819f00460f5412484b70c3a03141a084bd069500fe70980199b0a307405f8b85016e014c0f681e71816062c28884091ade167c15d86910452282c18180a508fe002400e8d8d08d200ac10e82a30a8e38bc1e182cf03fa0ce401f801908d5018e000838903c60eb423c405d8cba0cc431a40179b0a0afc00b840507e900ae6b7802a807315e4605401f85a61f9a000c0010b19005e69982b31a3e1542001cd330a4e01a2000c0030b820002007c9970e7e196a000c001003e0c4a000c0030b82000c00086e3003e003c00b403182f60bbc1ed400f801e000600182c30d42007c000804d006201744de893f0f7e265c4de877107b600e42b085530e32018c33b856b01e501764de82570ee224a430989970f7e1f143d885f501e20d041dc86770742144c2d8403180061b8c000804d003e095c3b8893f058606a425286a100620e0c4de8673027e02740318677077e0cc41a485610f7a2594283888f011a1b72018c9971252184c45a8249003e09a40394001800200c4000800e8063000c371801f002f1e144de8629089e09dc49f83cb099227744ec83310f1214d403d80d4801f000c161801f001e128449f84c904ee16442218331031205bc2b2400f803e26f420880030dc624fc16184c90a5218a43c28277010a0cc4227818900ee1d0439d83ab00ca223444387e30bf60f3448f89d90b7900060018d1f00021384001801f001e043449f82c30f92005c0d381b903761a342b5834d014200c40b480cb0f76138a00bc01f137a265c0868215000624fc161825d03f2102c146858f0c3a0f5a007c9bd0dc624fc1618451020a14a431480670f0a198c35280790ad616443a480c309260dfa000cc0b0ba22e6400186e31a660b0c00f83fd19322e140008997137a260c4ee89d9002e043462c87c9033a1cc42a8800f1a92170c31c85e705fe156420581810e0e1a343964017800600044cb801f137a260c0df8dfd0dc634cc64c8b85016e2e642e8805303da302c0c585110e8e079c2048755127e0afc6c28daf08a2041400a8663120217ac2fa8d710c721e7437982b70b2e1a4407686091b1a0d7418c8550801f36bc6fe80030dc634cc64c8b85016e2e642e8805303da302c0c585110e8e0afc6c281e708120acc15b801f132e06fc29785970d2203b43048d8d06ba35c440b80d88003007c000800f0f9225dc16284c9066206a410a81f90b1e000c371801f070e142a007cdaf1bfa000c3718d3319322e1405b8b990ba2014c0f68c0b031614443a382bf1b0a079c204801f07fa000462c819d0e62154415982b7035208540fc809d0b1e036c3ba810d0586265c350893f06e2102c3e48d710c72075c1ae85971b1a063c30482a300ba384c26d801709921e143b0800f0c2e034c38585530e360cc407a82e8800306a400182c3094a265c371893f003e18f422881050cc614a431480670f0a199416d86a500ea25dc48082c50bea05bc1c380010b22111c1a18689019a03ea03ac35509fe249c3c286290a5224fc31d89bd0a6a1ce403b856900ca01243f180990905007e00186e3003e2224045829300bd01ce06d8149029609fa02fc4c9009101766fe830303d1009e1ae80091a9216a42e5401f803e009a020c7db074214a43b8864f127e107428a804101b9009e1328771127e0ec4198855307b5007e02e80030dc634cc68f8c99170a02dc605814f069e14443a382bf1b0a07b4504805f18b216542a585c10eaa126c2a882b31b5e122434884cd00ce0b0c350810d003e) (ReplayFast.packedGroup 6 0x7f40a384ab1c5e151c70985b5072a0e5c1208046803334cc2e88b9918b228245c28c1d066600144f18c99023a31bc25c8c0b08fe149c0298519016e023c37b81ef0eb6000c1818001120626642f88dfd122236bc4a68d85003a0a746c682890d2200a4285888f0a76019c00289e3193217445cc8c59170a3074199811d0002240c4cc84130be217d41a089dd13b2244c488894d005a002c4cc85f51bfa14a44a6855f00d620640bf83a7065e13b403b84b1003201944028088803313246378a090a5225342e88b990abe316400c804b1c2621fc46880890c2900b61ba805f05361df428d849f09da17e405780b1097d00a66c28c59170a2e642e880530a3202dc04786f7097207bc699875b0a4e04b410982530006093c15b83c1183a002c6b7802b08d20a8c30181fd028e12ac717847108d636646cd8549066a21f40ed4005800a002c4cc81a312fd001600580051332139c4bf40118002044404f809d0e22109c011823d0a86042c09840058016266400287e705ae25fa002cb851732174402980b718b2023c002858d1932016c37b851100160dc42a58c0b0bfa094c4cc80110a52002c000837106be24fc209850b00ce06f4447805d0992017c198851b093e0ab429d83e30f6e01742c6809f1412000408889990abe104c264805f0662127c13f84cf047602f42a180e48023004416b897e802334cc5c2800b0b1a0dc45cc854b0ba2302c2fe8a091b5e36146b7859f057600a405680210eba0fec39986070a661a4411480110c1236341ae8d1f0aa100a66b7800b0b1a36bc6c280091b1a0a2434882290022347c015401b80620002008c00106e228241af81111332157c209801100360e2c1c684870d1200b408f816507e1006e00084130066132470987cb0a620d0c3e9888f02760122008c0010222104c3cb8593004605b40b98e13006608f400780290fa5003e04f809d0a8611ba002c00b000a0d7c13287710a5225344cc855f0c9e139c137857302aa0f24342852d10fe099a002c371007e2e145cc85d118160ddc5048c1d18de001462c83f90016163464c847f045e000405b808f00a61bdc096821304a636bc4cc8d851a66000c293824f007635bc0088009034e36344bf8289001e1a44114801b1c2600cc02a8427027617ac2644055801600042c68b851732174460e8c0b1b5e31bc64c8d3318b20fe4504847f007635bc6c2800500123634007801b1c260ddc117800305121a4429380b7011e014c37b812d0426094c127822900662664008897f05ae046c0f1823d0a861a82015cd6f001236340154047813e0f3a022cc591b0a18243da8d991b36152419a831508d100fe005803f05ae1f9a01fc99912fd006e0058999007600444bf8a0914ba069c000801b0afe1ab408c813b0d55006e6d78b8514122e6460e85d118de001401d8d6f00120ddc11780031b0a363414486911a66149c05b8c59011e014c37b812d0426094c127822900162664008897f034e000408d84130806006c0118dfd047a048c26484e4807736145c28b990ba20ddc60e8c6f000a08bc6998527016e316404780530dee04b410982530006093c000811b1b5e003415f81bd022e165c04f8e130d2208a400f8031848e109c0f1401f970a28245cc8c1d0ba231bc0028d330a4e002c2c68c9918b2361401986091a3e363400e82f08023002c4cc801105ae25fa008c00b1b5e2e145cc8c1d0ba231bc0028d6f00120ddc11780031b0a363414486911a66149c05b8c59011e014c37b812d0426094c12782290b1a326400780311c2600cc000811b06be14a44a689990abe007c3008010806719c46fe83030a8100c600080310afe0f3a018cdaf170a28245cc8c1d0ba231bc0028d6f00120ddc11780031b0a363414486911a66149c05b8c59011e014c37b812d0426094c12782290002046c209801b1bfa028a007cc59001d00466d78b8514122e6460e85d118de00146b7800906ee08bc0018d851b1a0a243488d330a4e02dc62c808f00a61bdc096821304a6093c114800b0b1a326468f802b003a11a40088daf170a28245cc8c1d0ba231bc0028d6f00120ddc11780031b0a363414486911a66149c05b8c59011e014c37b812d0426094c12782290002046c209801b1bfa09ec1a240119c2619c426b8011004b12740be81fd028e0f0c7178302803f0d0c0fa85ed111e058c03081890755006e6c28b8514122e6460e85d118de00146b780091b1a0004005858d193236bc62c8403078a389c68f802b003a0a8c234804508e200462358d991b36152419a887d10ee1202007c609053201fa005c01f004a278c008800b0d3e282c0074011801600944b280010ee2244c48186db00221d94080861307b214e2005c025001616344b28001086e25b436d8111127e10d448989111206141c00d839d073e0e2423a837b0d121d842fa81f5141207c41a0847d0a3e0e84318401b800210d436d896d022224fc488850713ba27644bb843705a600fc2ad8439003606f4285858f0c3a0d9c0348a090822192c16283a906822a441ff8058803700042ad8439007e25944b686db0826044449f843505a6282c2af80c106820d3430e80a106ce006c05c80c9020e0f5c2df401b9412129406d8215035211e43ba80470396056c019400b804a278c012896512ee000421b896d1932302c5c28c1d07c2)) (q (ReplayFast.packedGroup 6 0x31640478b990ba2014c37b858d193216543ce8511141209ec709811b127e106c637851906ce0db4447858f1b5e307425c80070406244448989d913ba167c29d85d506ea165c07b83b30f860644348846309be13340048543001e363410681fb0c561824170877505f219c426980250a8a003460586130aea02ca006cc990ba22e646378a0918b2347c00e40079b5e000c6b88d8514160afc3718b85016e3164047800109ea2e642e880530dee163464c85950f3a144463785190972080c2cf85970d22133460e81bd013e001404e8a0904f6384c08d87110826002c20d824705860d341b3836d111e34cc68f810300a20744225846308b200240368d8d006e1824242867107be135c003820d004a06942a1854513061f1c00e842d136a26ac3308c0b0cda14b41328040800b0c0c6fe8daf000635c46c28a0b057e1b8c5c280b718b2023c00084f51732174402986f70b1a32642ca879d056e104c0de800d0f96384c269800b132e00144ee89d91222144449f82c3069a223c2c78c6f0a76175405580f7181601bc1d9859f015a165c00486911b1a1dac26c400d8016265c0008005120617d448989111bfa36bc0018d711b0a282c15f86e3170a02dc62c808f09ea2e642e880530dee163464c85950f3a0adc288893f060631bc28c82c3069a223c0de858f183a12e41ba853b0baa080c0c880ab01ee167c60583410b2e11fc14d8691001201dc1e08d8d0c120a8c30181fd028e12ac71785471c261c7432440059b5e000c50586e3000213d42c6841305860d3444781bd0b1e00143e58e131932265c00680ab181500166fe8daf000635c46c28a0b057e1b8c5c280b718b2023c27a8b990ba2014c37b858d193216543ce82b70a22002c4cb8c6f0a32282460e84b90406167c2cb869113060044002855900c6302c23f801e8023002c4cb84f50ba22e643718daf18de282415f8d85170a260c00280330c123634004803908fd00366fe80031ae2361450582bf170a02dc62c808f1732174402986f70b2a1e7415b85111a6631bc504800b04be06542cf85970d2200cc3048d8d0012118c010875d0bce0202002c001037a027c08d82c3069a223c3718e130f4e1b34324857f11a2150c2ea8907055d000e001836f01360d1a001c003001600144cc80011222244c48180110086004c05c81bf102e013c006809d0a05004e000800300221e442c6811b1412004c1c6838b087d004e0008005120626642fa85f10682000c50480110b1a04a410a80830446010c3c8811b0abe104c3f382d10342150c01e820f0b8e1dd410287b90502054c0c0832080230004005800513ba276448189131222000c2a5811b1332104c008850b037a00a43e58e13002602e40df88170019004e1818dfd037a163c15f8b85016e3164096808f1732174402986f70b1a326428884091a6636bc34f8c0b0bfa1d6c00b82b709a634cc5c280b718b2023c5cc85d100a61bdc64c8511181617f43ad8c6f032a1d5400589990bea17c41818dfd111e36142c3812f07661df40568d1f0a4e1224348876b0c0607f40a384ab1c5e151c3048d8d053a10b42e1866d070a18e41cd82a1135621e425d40118002002c00289dd13b2244c488811b1332157c2098011017206fc40b893f0a521e1400a862909aa089c224873d0f12054429a4011800628240098011079d004e0018a0918de35bc5c280b718b204b40478b990ba2014c37b858d193214442048d330002002c0028daf13ba2764481854b1332104c6c28dfd0bea020c1818c0b0eaa097c0ca8d1f0422075c2448551049e1a441048027078236341e787cb1c261dac30181fd028e12ac7178547005618241308462801b157c00084130be207c409983a10a4a146c369852b0299000e00080050006244c22840038002006400280030256046c01489dd13b2244c5048529129a157c1e7858f013e027400684270e22302c0f182950ee2139c2b983c7047a1674007887f09e618ac1798636801b000400c8005000604ac7098daf023600a46b78d1f0ba22e6462c8a09170a307419989e31932047463784b908fe04240298519016e023c37b81ef0422190c6c28d8d05121a44096821304a60aec11480450ce2135c4ee89d9122614a44a68999013e0274011842708d2078c124823d001e18ac17c868f0fce037c16b859d0c32038443f819305e6004a001c0190006002c0028001023600a44898529129a1c3c27383c7005a09ca001cc0b1b0a17445cc8c5914122e1460e8333000a278c64c811d00a631bc28c80b7011e1bdc25c81ef1a661d6c23f8527025a084c1298003049e00646d780010a52253408d8d1f003a0a746c682890d2208a4018800d09c2006a018cc1d141231bc5cc8c590ba212e45c289e3193211fc00e8d851ade11a46d78333023a00ac4ee89d90002244c181821d004609ca016c04d0ee200044cc855f0b1e027c04e8095084e03e42d981e2805300340de809f0035008e000811b0016027c04e827b0e22384c0118671004a08f4235800f06b21eba00ccb85016e31640478b990ba2014c37b812d18de146425c81ef0426282460e8333000a002c4f18c99023a094c00089111b5e104c6c28dfd0606132468f801913321dc43098557096900661088c0b003211fc20286e307ce14bc6b7824f02120adc6c68289008a1a44151821d0c06) (q (ReplayFast.packedGroup 3 0x400280071206244400089410826282c4d28003001217d41c087828013000c5058087134a157c1498811099204cc2ff80350a1a092c1124007800a282c001833d0002160400180c6800b000c00087671222282c00189990c21000e0028629129a002c4de80031416265c2c287bf05ae0d1427a834d0b1e1e1414b888f019613dc09e40058002000c50581bd013e001404e842702361c4449f841b048e0b0c1a68367111e1b8c5048529000e08540b6800f077608fc3e18309061612143f981c50faa040c01781cf06c5001e0018a0b000213d400582c3069a00140de809f013a109c4cb8d711b0a0afc3718b85016e) (ReplayFast.packedGroup 1 0x1012609ca000c0030dc60002001c003099201c2000c0011416000c1db40018382))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x808a40400900000248000a000000004000000188024000810200000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x808a40400900000248000a000000004000000188024000810200000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x808a40400900000248000a000000004000000188024000810200000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [45, 52, 59, 74, 77, 87, 91, 92, 122, 157, 159, 175, 178, 181, 204, 207, 218, 226, 229, 231, 235, 243] 0x808a40400900000248000a000000004000000188024000810200000000000 hsat ?_ (by rfl)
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
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j21.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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

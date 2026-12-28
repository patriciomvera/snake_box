import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x161ebc296)) (leaf 0x1d62ec558a3)) (.fork (leaf 0x101153) (leaf 0x7))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x1ea3646a8c5)) (.fork (leaf 0xfe1ec3585b) (leaf 0xf4de2258)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1f63ac658ab)) (.fork (leaf 0x1b627c4d893) (leaf 0x128e4a276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x18bf102ae)) (leaf 0x1e62d459893)) (.fork (leaf 0x1be17c2d81f) (leaf 0xea1cc32863))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1fa3746d89d)) (.fork (leaf 0x12223c46889) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x1d232462889)) (.fork (leaf 0xfe1bc2782f) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1fa3d479875)) (.fork (leaf 0x1822844f891) (leaf 0x14267d4f8)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x172ede2a0)) (leaf 0x1de2fc5788f)) (.fork (leaf 0x1b616c2984b) (leaf 0x1422741081d))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x18628c41803) (leaf 0x1025fd3f8)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xe21b43584d) (leaf 0x121812))) (.fork (.fork (leaf 0x103145) (leaf 0x2023c4768d1)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x13766727e))))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0xda1a432845) (leaf 0x1f63ac6d8cb))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1d2394718a5)) (.fork (leaf 0x13e2644b893) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xf21d42a835) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x15e2a4538a3) (leaf 0x15069928c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(inc h 50 6 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩,⟨(bitC h 40 0 0 (by decide)),(forced h 2 0 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 19 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(inc h 62 6 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨(up h 47 [45, 15, 111] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 122 [121, 126, 58] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(inc h 55 5 (by decide))⟩,(up h 87 [95, 71, 119] (by decide))⟩,⟨(up h 45 [41, 37, 109] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x168eca29a)) (leaf 0x3b05e0b015a2a85202c)) (.fork (leaf 0x2b03603c0600b21582a048) (leaf 0x12222408809))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1021fc3b83f) (leaf 0xfc5f13e0)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1822fc5789f)) (.fork (leaf 0xf21a432849) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1da3ac728ad)) (.fork (leaf 0x17a2844e895) (leaf 0x130e5a27a))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1ea2e45a835)) (.fork (leaf 0xe619431843) (leaf 0x17a2d4568a5))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1141df)) (.fork (leaf 0x1a62cc49883) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1ba334658c5)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xda1742680d) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x14968b288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x17e6f52a6)) (leaf 0x1e22c4578a9)) (.fork (leaf 0xba16c2681d) (leaf 0x7e0ec1b833))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1be36c6585b)) (.fork (leaf 0x19a2744688b) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1ca354648c5)) (.fork (leaf 0x10216d) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1f63cc718b3)) (.fork (leaf 0x1be27c4781f) (leaf 0x13be704de))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1822e45a899)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xb4561234))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1de3b4758e3)) (.fork (leaf 0x1722644a889) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x15e0c41782b) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x104177) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x110a1f)) (.fork (leaf 0x15e2b4558a3) (leaf 0x159eac292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(inc h 52 6 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨(low h 44 [43, 42, 48, 36, 60, 108] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(prev h 21 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 90 [92, 122, 26] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(bitC h 46 1 3 (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(inc h 58 7 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(bitC h 53 0 0 (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 92 [90, 96, 76] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 87] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(bitC h 58 0 1 (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x164ec2582)) (leaf 0x1da2f4568a5)) (.fork (leaf 0x1aa1642a845) (leaf 0x2402803004003004))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1ea35462895)) (.fork (leaf 0x1f61ec3583b) (leaf 0xf8dea25a)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x17a2d45689d)) (.fork (leaf 0xe21a433829) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x13a26c4a88d) (leaf 0x12ce52278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x2bd)) (leaf 0x1e62ec59893)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0x104139) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1a228448889) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1b63346588b)) (.fork (leaf 0xee1cc29833) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1c22844e821) (leaf 0x145e84286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003405004) (leaf 0x1776e75cc)) (leaf 0x2f8580af1542984702e)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x7a0ec1682b))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x1c23646a899)) (.fork (leaf 0x13623445883) (leaf 0x1318b2)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1c632c61883)) (.fork (leaf 0xe21b43284d) (leaf 0x122894))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x1f63d479873)) (.fork (leaf 0x1be2844f88f) (leaf 0x139e6c280))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1822e45b8a9)) (.fork (leaf 0xda19422825) (leaf 0x1f63cc758e3))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1da39462865)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1e234466851)) (.fork (leaf 0xf21dc33837) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1d22a453889) (leaf 0x148860)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(prev h 51 5 (by decide))⟩,(up h 86 [82, 94, 118] (by decide))⟩,⟨(up h 42 [44, 34, 106] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 106 [98, 122, 74] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 20 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(start h 6 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(bitC h 27 0 1 (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 22, 38, 70] (by decide)),(prev h 56 7 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x16ced229c)) (leaf 0x15e2ac5388f)) (.fork (leaf 0xf61742d84b) (leaf 0xbe13c0f80f))) (.fork (.fork (leaf 0x7a0d419815) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0x2022043c841) (leaf 0xff5f73ec)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x17e2dc4f83f)) (.fork (leaf 0x1d61b43582b) (leaf 0xc8589310))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x13a2544681d) (leaf 0x13466127c))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x16e2cc53897)) (.fork (leaf 0x1c61cc33863) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1e6394718a3)) (.fork (leaf 0x16a2744c895) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x19a3144684d)) (.fork (leaf 0xf21d439835) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x2023e4748d9)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x14ce9228a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x1857032aa)) (leaf 0x1762dc5a8b3)) (.fork (leaf 0x10c15d) (leaf 0xa213c2684b))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x13e2444788b) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1131c7)) (.fork (leaf 0xde1ac3382f) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x14227c4e899) (leaf 0x13f677282))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1762cc5583b)) (.fork (leaf 0xee19c31847) (leaf 0xb8569236))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1de3ac7186b)) (.fork (leaf 0x17627c4e89b) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1e635c69853)) (.fork (leaf 0x1021e43a869) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xb615429813) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1d62ec568ab) (leaf 0x15e6b5294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(inc h 53 7 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩,⟨(up h 45 [46, 37, 61] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 10] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(prev h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 91 [89, 83, 75] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(inc h 60 7 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨(bitC h 45 0 5 (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(bitC h 34 1 3 (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 51 [49, 59, 35] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x14c868)) (leaf 0x17a2c4568a5)) (.fork (leaf 0x1aa15429845) (leaf 0x6704e))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1ea3646a855)) (.fork (leaf 0xf61cc3583b) (leaf 0x12d8aa)))) (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1fa2f45d89d)) (.fork (leaf 0xd219c32849) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x10613f) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1b62ec4d893) (leaf 0x13c848))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x2b5)) (leaf 0x1e62dc598a3)) (.fork (leaf 0x1021842f821) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1ba3546689d)) (.fork (leaf 0x14224446889) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xee1d439853) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xba14426845) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1c22844f821) (leaf 0x144e82286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1518f2)) (leaf 0x3b85f0b015e2984702e)) (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x15a29416825))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1c23646b8c9)) (.fork (leaf 0x15226444809) (leaf 0x1035ff3fc)))) (.fork (.fork (.fork (leaf 0x240280300400420780c010) (leaf 0x19631c61883)) (.fork (leaf 0xda1ac3282d) (leaf 0xce595242))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x13866927e))))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1722dc5a8a9)) (.fork (leaf 0x1ca1d434865) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0x17a0f41d835) (leaf 0x1ca38c62865)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x1a233464851)) (.fork (leaf 0xea1942a835) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x16e2bc53827) (leaf 0x152e9e28e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(pinD h 51 0 (by decide))⟩,(up h 86 [88, 82, 94] (by decide))⟩,⟨(up h 42 [41, 34, 106] (by decide)),(filled h 38 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(pinD h 20 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(start h 2 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 57 [58, 59, 41] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(pinD h 56 1 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [15, 12, 8, 32, 48, 80] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 94] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x14e86c)) (leaf 0x1de2c4578a7)) (.fork (leaf 0x1b617c2e85b) (leaf 0x7a0b40e80d))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1be3646b897)) (.fork (leaf 0x2022043f841) (leaf 0xfe5f525e)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x17e2dc5789f)) (.fork (leaf 0x1d61bc3686b) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1ba2844e88d) (leaf 0x13365f27c))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x17e2e45b8b3)) (.fork (leaf 0xd619c31843) (leaf 0x17a2ec568ab))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x1e63ac728e3)) (.fork (leaf 0x16a2744a893) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1ba3346584d)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x112a23)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1458da)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x181efc2a8)) (leaf 0x1622bc48831)) (.fork (leaf 0xba1542681d) (leaf 0x20230440841))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1b634c4d85b)) (.fork (leaf 0x19a2b44888d) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1ae31c61847)) (.fork (leaf 0xe21bc3382f) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1e638c59873)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x13de74282))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x17a2ec4d83b)) (.fork (leaf 0xee1bc34867) (leaf 0xb6565234))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1f63b47586b)) (.fork (leaf 0x1b22e44c889) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1021e43b875) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xc214426811) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x15e2b45582b) (leaf 0x14a8e4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(pinD h 53 0 (by decide))⟩,(up h 87 [88, 83, 119] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 22 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 91 [92, 89, 95] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(inc h 59 7 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 93 [94, 77, 29] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x102a03) (leaf 0x165ec4586)) (leaf 0x3b05e0b015a2904602c)) (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x11620c05803))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1021f43d86d) (leaf 0xfb5ef25c)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x17a2b44e83d)) (.fork (leaf 0x1d21e434867) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x13d8ca))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1ea2d4598a5)) (.fork (leaf 0xce19431823) (leaf 0x1be35c4f897))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x1be36c6b89f)) (.fork (leaf 0x13625449883) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1d636c6588b)) (.fork (leaf 0x1e61ec39833) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x10e1f5)) (.fork (leaf 0x16629451883) (leaf 0x144858)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x17aeee2a4)) (leaf 0x1622bc56891)) (.fork (leaf 0xba16c2a84d) (leaf 0x1622bc1882f))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1be3746d85b)) (.fork (leaf 0x13a2444688b) (leaf 0x106605262)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ca334628c3)) (.fork (leaf 0xfa1b43282d) (leaf 0xd259d338))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1be27c4d897) (leaf 0x13ae6e4da))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1722dc54839)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1422644b889) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1ee1dc39867) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1f63ac6d87b)) (.fork (leaf 0x1722c454889) (leaf 0x1576a7290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(conC h 0 (by decide)),(prev h 51 7 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(inc h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 90 [89, 82, 122] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(bitC h 57 1 0 (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(inc h 57 7 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 92 [91, 84, 28] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(up h 125 [117, 109, 61] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x16fed829e)) (leaf 0x17e2bc5382f)) (.fork (leaf 0x1b617c2d853) (leaf 0x13a2540e815))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x14622c41803) (leaf 0x130830)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x2023045e8b9)) (.fork (leaf 0x1d61ec3582b) (leaf 0xca58d240))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1de3ac5786f)) (.fork (leaf 0x1ba2744681d) (leaf 0x13f8ce))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c05c09006) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0x1ca1d432863) (leaf 0x1f63cc5d8b3))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x3c43c8730e41c630851062)) (.fork (leaf 0x1aa2744a815) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x10712b) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xea1cc32835) (leaf 0x1288a0))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x1fa3ec798db)) (.fork (leaf 0x3483905a0a814a28842024) (leaf 0x14685c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1887092ac)) (leaf 0x1762d4598a3)) (.fork (leaf 0xfe17c2d84f) (leaf 0xea1cc2a853))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x13e23c4580f) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1b232463889)) (.fork (leaf 0xfe1bc3384f) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1f23d4798e5)) (.fork (leaf 0x14227c4e821) (leaf 0x14167b4f4))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1f62ec4d83b)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xba56d236))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1f63ac718cb)) (.fork (leaf 0x1762744d88b) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1ea35469855)) (.fork (leaf 0xfa1ec3985b) (leaf 0x12c828))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x2023f460881)) (.fork (leaf 0x1762bc5588b) (leaf 0x14b8e6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(inc h 54 6 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩,⟨(up h 45 [47, 41, 109] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 96 [94, 92, 128] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 119 [117, 87, 55] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [9, 15, 3, 27, 43, 75] (by decide)),(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(low h 113 [114, 115, 121, 97, 81, 49] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 3 (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(low h 82 [81, 84, 90, 66, 114, 18] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(inc h 61 6 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 93 [77, 125, 29] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1626bd296)) (leaf 0x17a2c4568ab)) (.fork (leaf 0x1aa1642a853) (leaf 0x4e01c))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1b235462855)) (.fork (leaf 0xfe1ec2d83b) (leaf 0xf5de4258)))) (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x17a2ec5689d)) (.fork (leaf 0xe21a433865) (leaf 0x11d80a))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x1f63ac5586b)) (.fork (leaf 0x1b627c4d88b) (leaf 0x129e4c276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x18ff1862e)) (leaf 0x1762dc59893)) (.fork (leaf 0x1be17c2781f) (leaf 0x2023c440871))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1c23746689d)) (.fork (leaf 0x16224447889) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1d234464889)) (.fork (leaf 0x1021c434851) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x14227c48821) (leaf 0x142e7e4fa)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x173ee02a0)) (leaf 0x1de2bc4782f)) (.fork (leaf 0x1b61ec2d84b) (leaf 0x7a0d416825))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1b235c6a899)) (.fork (leaf 0x15224444809) (leaf 0x102dfe3fa)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1a631461883)) (.fork (leaf 0xfa1b435865) (leaf 0xcd593242))) (.fork (.fork (leaf 0x107145) (leaf 0x2023c4688b1)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x137e6827e))))) (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0x1ca1b434865) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1ea394718a5)) (.fork (leaf 0x1ae2644b893) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0x1c2344668c9)) (.fork (leaf 0xfa1d432835) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x16e2bc548a7) (leaf 0x14785e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(inc h 50 7 (by decide))⟩,(up h 86 [85, 88, 94] (by decide))⟩,⟨(up h 42 [41, 44, 106] (by decide)),(filled h 13 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 19 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(prev h 63 7 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(inc h 55 7 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 114 [113, 122, 82] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1696cb29a)) (leaf 0x3b05e0b015a2a85208c)) (.fork (leaf 0xbe1742d853) (leaf 0x15222414809))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1b235c69897)) (.fork (leaf 0x1021fc2f83f) (leaf 0xfcdf23e2)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x1d21a432849) (leaf 0x11f88e))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1422744a81d) (leaf 0x13e84c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1ea2d452835)) (.fork (leaf 0x1c619431843) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x2023846c8d1)) (.fork (leaf 0x13a2644a893) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x19a32c6288d)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x12789e))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x16a2a4528a3) (leaf 0x149e8c288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1548f8)) (leaf 0x1822c457891)) (.fork (leaf 0xfa1742d81d) (leaf 0xf61cc1d833))) (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x1be36c4d85b)) (.fork (leaf 0x15a2744888d) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1aa33462845)) (.fork (leaf 0xe21bc3584f) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1f63cc59873)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x1418d2))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x17a2ec5583b)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xb5563234))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1da3ac718ab)) (.fork (leaf 0x1722844c889) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1e6354698c3)) (.fork (leaf 0x108177) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xc214426849) (leaf 0x2023f47d8bd)) (.fork (leaf 0x15e2b45588b) (leaf 0x15aeae292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(inc h 52 7 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨(up h 45 [46, 47, 41] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(prev h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 90 [82, 122, 26] (by decide))⟩,⟨(up h 49 [50, 33, 113] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 59] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 93 [94, 85, 29] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(bitC h 58 0 3 (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1656c3584)) (leaf 0x17a2b44682d)) (.fork (leaf 0x1aa1742a845) (leaf 0x3f07c0f01c030040))) (.fork (.fork (leaf 0x760d419813) (leaf 0x1ea3544a855)) (.fork (leaf 0x102a03) (leaf 0x12e82c)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1fa2f45a89d)) (.fork (leaf 0xf21a433849) (leaf 0x11e88c))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1ba2744d895) (leaf 0x12de54278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x63e)) (leaf 0x17a2d459895)) (.fork (leaf 0xe619c32863) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0xf60f41d833) (leaf 0x1c237c6b89f)) (.fork (leaf 0x340580a012223846010) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1d63346584b)) (.fork (leaf 0x1e61dc39833) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x1ea3545a875)) (.fork (leaf 0x10e1a1) (leaf 0x146685286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10910d) (leaf 0x1528f4)) (leaf 0x1622bc568a9)) (.fork (leaf 0xc21742d84d) (leaf 0xf61ac1d82b))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1f23646a899)) (.fork (leaf 0x15623c45883) (leaf 0x105e04262)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x19a324628c3)) (.fork (leaf 0xe21b42682d) (leaf 0xd159b244))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1be2844f81f) (leaf 0x13a66d4d8))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1822e45b839)) (.fork (leaf 0x1ca1d432825) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1ea39452865)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xfe1dc39837) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xc214427849) (leaf 0x1f63cc5d87b)) (.fork (leaf 0x1722a452889) (leaf 0x1566a5290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(prev h 51 6 (by decide))⟩,(up h 86 [94, 70, 22] (by decide))⟩,⟨(up h 42 [46, 34, 106] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 21 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(finish h)⟩,(up h 90 [89, 94, 74] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 61] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 101 [102, 117, 37] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(bitC h 15 1 0 (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 4 (by decide)),(pinD h 57 1 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 92 [91, 96, 28] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(up h 125 [121, 93, 61] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x14f8ee)) (leaf 0x1de2fc578ab)) (.fork (leaf 0xbe16c2984b) (leaf 0x7a0d40e815))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x20220438841) (leaf 0xffdf83ee)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x17e2bc4f83f)) (.fork (leaf 0x1d61bc3582b) (leaf 0x120890))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1e23bc758af)) (.fork (leaf 0x1ba2744a81d) (leaf 0x134e6227c))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x16e2cc4b837)) (.fork (leaf 0xe61ac31823) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1aa2d44c895) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x10112b) (leaf 0x1ba3344684d)) (.fork (leaf 0xfa1d439835) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x14d69328a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x15687c)) (leaf 0x16e2d459893)) (.fork (leaf 0xc217c2d81f) (leaf 0xbe16c2784b))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1c23746d8cd)) (.fork (leaf 0x15e27c4888f) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x19231c62889)) (.fork (leaf 0xfe1bc3584f) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1822844f89d) (leaf 0x140e7a284))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1762cc4d83b)) (.fork (leaf 0xee1bc33827) (leaf 0xb956b236))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1f63bc7586b)) (.fork (leaf 0x1762744d893) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1e636c69893)) (.fork (leaf 0x1021e434839) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xe615429843) (leaf 0x2023fc78881)) (.fork (leaf 0x1762bc558a3) (leaf 0x15eeb6294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(pinD h 54 1 (by decide))⟩,(up h 87 [85, 95, 119] (by decide))⟩,⟨(up h 45 [47, 41, 37] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(prev h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 95 [87, 79, 31] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 91 [89, 75, 27] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 0 (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 51 [55, 59, 19] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1646c1298)) (leaf 0x17a2c45682d)) (.fork (leaf 0x1aa15429815) (leaf 0x2102202402803004))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1ea3746a895)) (.fork (leaf 0x1f61ec3985b) (leaf 0xf7de825a)))) (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1822f45a89d)) (.fork (leaf 0x1d21a433865) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x10a13f) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x3342e84f09c1362484501a) (leaf 0x12be50278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x2b9)) (leaf 0x1e62dc59833)) (.fork (leaf 0x1021842c851) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1a224446889) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1d6334658c3)) (.fork (leaf 0x1e61d439853) (leaf 0x12681c))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x14227448821) (leaf 0x145683286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x176ee65ca)) (leaf 0x3b8580af1542984702e)) (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xde19c17827))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1f23646b899)) (.fork (leaf 0x1922a444809) (leaf 0x103e003fe)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1c631c61883)) (.fork (leaf 0xfa1b43582d) (leaf 0xcf597242))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x1be2844f89b) (leaf 0x140850))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xea1b432845) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1ea3a472865)) (.fork (leaf 0x1ae27c4b893) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1c234466851)) (.fork (leaf 0xf21dc39867) (leaf 0x129822))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1f63cc758bb)) (.fork (leaf 0x1622a453889) (leaf 0x153ea028e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(inc h 51 4 (by decide))⟩,(up h 86 [88, 94, 22] (by decide))⟩,⟨(up h 42 [41, 10, 106] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 106 [110, 122, 74] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(inc h 20 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(bitC h 30 0 4 (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(low h 77 [78, 79, 73, 69, 93, 13] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(start h 4 (by decide))⟩,(up h 89 [91, 121, 25] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(prev h 56 6 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 79 [80, 77, 111] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 50 [54, 58, 34] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x16bed029c)) (leaf 0x1de2c45788f)) (.fork (leaf 0xf61742d853) (leaf 0x13a2340e80d))) (.fork (.fork (leaf 0x720d419825) (leaf 0x1b235c63897)) (.fork (leaf 0x2022043e841) (leaf 0xfedf63ea)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x17e2dc5783f)) (.fork (leaf 0x1d61ec3686b) (leaf 0xc758730c))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1ba2f45089d) (leaf 0x133e6027c))))) (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x1722dc53897)) (.fork (leaf 0xe619c31843) (leaf 0x1de3ac578ab))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1d6394718a3)) (.fork (leaf 0x1aa2d44a893) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1a23346284d)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x14c69128a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1558fa)) (leaf 0x1822c456891)) (.fork (leaf 0x2b83703e0600ba1502601c) (leaf 0xea1942a845))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1b632c4d85b)) (.fork (leaf 0x19a2744680d) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x10d1c7)) (.fork (leaf 0xfe1bc35867) (leaf 0x124818))) (.fork (.fork (leaf 0xb613425843) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x13e675282))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1f62fc5d89b)) (.fork (leaf 0xee1a433827) (leaf 0x11b806))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1f63bc758e3)) (.fork (leaf 0x13e2744d893) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1e635c698c3)) (.fork (leaf 0x1021e43b859) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xb615429843) (leaf 0x2023fc7d8df)) (.fork (leaf 0x1d62b4558a3) (leaf 0x15deb4294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(inc h 53 5 (by decide))⟩,(up h 87 [88, 71, 119] (by decide))⟩,⟨(up h 45 [46, 41, 61] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(prev h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 95 [91, 87, 31] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(up h 91 [92, 83, 75] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(pinD h 60 1 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨(low h 46 [48, 42, 38, 62, 14, 110] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(bitC h 34 1 0 (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 93 [95, 77, 125] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x106a0b) (leaf 0x1686c929a)) (leaf 0x3b05e0b015a2a84602c)) (.fork (leaf 0xf21642a849) (leaf 0x14620c11803))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xfbdf025c)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1822fc5b8af)) (.fork (leaf 0x1d21a433829) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1ba2744d81d) (leaf 0x12fe5827a))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1722d452835)) (.fork (leaf 0xd619431843) (leaf 0x14227c4e89b))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x1be35c4f85f)) (.fork (leaf 0x13625c49883) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1a2334658c5)) (.fork (leaf 0x1e61cc31833) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x1f23dc798b7)) (.fork (leaf 0x15629c51883) (leaf 0x148689288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1538f6)) (leaf 0x1622bc56831)) (.fork (leaf 0xba16c2a81d) (leaf 0x7a0ec1a833))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1f63746d85b)) (.fork (leaf 0x19a2444688b) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1aa334648c5)) (.fork (leaf 0xfa1b42682d) (leaf 0x123816))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1ee3cc718b3)) (.fork (leaf 0x13e26c4781f) (leaf 0x13b66f4dc))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1722dc4c839)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1b22644b889) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1ae35469853)) (.fork (leaf 0x1ee1dc33837) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x10ea1b)) (.fork (leaf 0x1d22e454889) (leaf 0x149862)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(conC h 2 (by decide)),(inc h 52 5 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 90 [92, 82, 26] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 102 [101, 104, 98] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(pinD h 58 1 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 121 [123, 113, 89] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 92 [91, 76, 28] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x150870)) (leaf 0x15e29c4782f)) (.fork (leaf 0x1b61ec2f85b) (leaf 0x7e0dc0f817))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x14624c41803) (leaf 0x101dfc260)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x2023045c8b1)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x2023c4778d1)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x136e6627e))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0x1ca19431825) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1181e3)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xea1cc2a835) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1fa3ec758db)) (.fork (leaf 0x10f1a5) (leaf 0x14f69728c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x15787e)) (leaf 0x1e62ec5a8b3)) (.fork (leaf 0x1be17c2d84f) (leaf 0x20238440861))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0x1a232462889)) (.fork (leaf 0x1de1bc3384f) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1c22844f899) (leaf 0x141e7c4f6))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1822f45d8ad)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1d638c6586b)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1ba3646a895)) (.fork (leaf 0xfa1ec3585b) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x5)) (.fork (leaf 0x1d62bc5588b) (leaf 0x1616bb296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(pinD h 55 0 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 96 [92, 88, 128] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(bitC h 48 1 5 (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨(up h 47 [45, 39, 111] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x161ebc576)) (leaf 0x1d62ec5588b)) (.fork (leaf 0x103153) (leaf 0x87))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1b235462895)) (.fork (leaf 0xfe1ec3583b) (leaf 0xf55e3258)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1f63ac6586b)) (.fork (leaf 0x17627c4d88b) (leaf 0x12964b276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x18c7112ae)) (leaf 0x1762dc598a3)) (.fork (leaf 0xfe17c2781f) (leaf 0xee1cc33863))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1c23746a8cd)) (.fork (leaf 0x14224447889) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0x10b127) (leaf 0x1b234464889)) (.fork (leaf 0x108a0f) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1c22844f891) (leaf 0x142e7e284)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1736df2a0)) (leaf 0x1de2fc5782f)) (.fork (leaf 0x1b61ec2d853) (leaf 0x14227c1081f))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1f23646b8d5)) (.fork (leaf 0x13224444809) (leaf 0x102dfe260)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x18e31461883)) (.fork (leaf 0xe21b43582d) (leaf 0x121892))) (.fork (.fork (leaf 0x105145) (leaf 0x2023c4748d1)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1376674cc))))) (.fork (.fork (.fork (.fork (leaf 0x104117) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0xda1a432825) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1da39471865)) (.fork (leaf 0x16e2644b893) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xfa1d432855) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x1fe3ec798db)) (.fork (leaf 0x16e2a4538a3) (leaf 0x150e9a28c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(prev h 50 6 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩,⟨(bitC h 40 0 1 (by decide)),(forced h 2 1 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 19 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(inc h 62 7 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 5 (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(inc h 55 6 (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 1 (by decide)),(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x168eca592)) (leaf 0x2f0580ad1542904602c)) (.fork (leaf 0x108159) (leaf 0x1322240c809))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1021fc3783f) (leaf 0xfcdf225c)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xf21a432829) (leaf 0x11f80e))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1ba2844e895) (leaf 0x13165b27a))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x17a2d452895)) (.fork (leaf 0xe619431823) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x2023846f8d1)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1da334658c5)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x12781e))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x15a2a4528a3) (leaf 0x14968b514)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x154878)) (leaf 0x1622bc54831)) (.fork (leaf 0x1ba1742d84d) (leaf 0xee1cc1b833))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1f637c6d85b)) (.fork (leaf 0x19a2b44688b) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1ca354668c5)) (.fork (leaf 0xe21bc35867) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1f63cc69873)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x141852))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x17a2ec5983b)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1de3b47586b)) (.fork (leaf 0x1b22644a889) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1b635469893)) (.fork (leaf 0x106a0b) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x2023f47d8f5)) (.fork (leaf 0x1762bc568ab) (leaf 0x15a6ad292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(prev h 52 6 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨(bitC h 43 0 3 (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 90 [94, 82, 74] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 102 [101, 98, 118] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(pinD h 59 0 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨(up h 46 [45, 38, 110] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 93 [94, 89, 29] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(up h 126 [125, 128, 122] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1656c3298)) (leaf 0x17a2b45282d)) (.fork (leaf 0x1aa1d42c855) (leaf 0x640a813024043084))) (.fork (.fork (leaf 0x760d419823) (leaf 0x1ea35462855)) (.fork (leaf 0x1f61ec2d83b) (leaf 0xf95eb25a)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x1d21c434867) (leaf 0x11e80c))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x17a2744d895) (leaf 0x12d653278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x2bf)) (leaf 0x1e62cc49833)) (.fork (leaf 0xd619c32863) (leaf 0x17e2bc4f88f))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1a22c448889) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1d63346588b)) (.fork (leaf 0x1e61dc39853) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x340380600a113826048020) (leaf 0x145e84506)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x152874)) (leaf 0x3b85f0b015e2a85308e)) (.fork (leaf 0xc21742d855) (leaf 0x7e0ec1782b))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1b235464859)) (.fork (leaf 0x13623c45883) (leaf 0x105603262)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xe21b43282d) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x14227c4781f) (leaf 0x13a66d280))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1822e45b899)) (.fork (leaf 0x1ca1b432825) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1ea39462865)) (.fork (leaf 0x1ae27c4b817) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1a233448851)) (.fork (leaf 0xfe1dc39867) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1f63cc6d87b)) (.fork (leaf 0x1622a452889) (leaf 0x1488e0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(inc h 51 6 (by decide))⟩,(up h 86 [82, 94, 22] (by decide))⟩,⟨(up h 42 [44, 58, 106] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(inc h 20 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(start h 7 (by decide))⟩,(up h 89 [73, 121, 25] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(low h 80 [78, 76, 72, 96, 112, 16] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(pinD h 57 0 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 92 [91, 96, 76] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(up h 125 [121, 109, 61] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x14f86e)) (leaf 0x15e2ac5382f)) (.fork (leaf 0x1b61ec2e85b) (leaf 0xde13c1780f))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x20220438861) (leaf 0xffdf825e)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1fe2fc5789f)) (.fork (leaf 0x1d61bc3584b) (leaf 0x120810))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1da3345686d)) (.fork (leaf 0x17a2744a81d) (leaf 0x1346614c0))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x16e2cc53837)) (.fork (leaf 0xe61ac31843) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1aa2744c895) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x2542a83502e0580ac1100a) (leaf 0x1da3746684d)) (.fork (leaf 0xfa1d439865) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xde13c25847) (leaf 0x2023e4748b9)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x14ce92522)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x185703604)) (leaf 0x16e2d4598a3)) (.fork (leaf 0xc217c2d84f) (leaf 0xba16c2684b))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1c23746d8d5)) (.fork (leaf 0x15e2444788b) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1181c7)) (.fork (leaf 0x1de1bc35867) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x14227c4e891) (leaf 0x142854))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1f62ec5989b)) (.fork (leaf 0xce18c23827) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1f63bc758cb)) (.fork (leaf 0x1b627c4e89b) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1e636c698c3)) (.fork (leaf 0x1021e434859) (leaf 0xf15db256))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x2023fc7c881)) (.fork (leaf 0x1d62b45588b) (leaf 0x15e6b5568)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(pinD h 54 0 (by decide))⟩,(up h 87 [85, 83, 23] (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(inc h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 91 [89, 83, 27] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 5, 53, 85] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(prev h 60 7 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(bitC h 34 1 5 (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 93 [89, 77, 125] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 117 [119, 125, 101] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(up h 128 [127, 124, 64] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x14c8e8)) (leaf 0x1da2f4588ad)) (.fork (leaf 0x1aa1d42a853) (leaf 0x79072))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1b23544a855)) (.fork (leaf 0xf61cc2d83b) (leaf 0xf75e725a)))) (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1822f45a8ad)) (.fork (leaf 0xd219c32829) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x10813f) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x13c8c8))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x2b7)) (leaf 0x1e62dc59893)) (.fork (leaf 0x1021842e821) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1ba3546685d)) (.fork (leaf 0x16224446889) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1b6334658c3)) (.fork (leaf 0x1e61dc3a873) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1422744c821) (leaf 0x144e82502)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x176ee62a2)) (leaf 0x3b85f0b015e2a84702e)) (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xea1941a825))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1f23646b8c9)) (.fork (leaf 0x19226444809) (leaf 0x103e00260)))) (.fork (.fork (.fork (leaf 0x109121) (leaf 0x1a631c61883)) (.fork (leaf 0xfa1b43584d) (leaf 0xced96242))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1ee3d4798e3)) (.fork (leaf 0x14227c4d897) (leaf 0x1386694d0))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1722dc5a899)) (.fork (leaf 0x1ca1a432825) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1ca38c52865)) (.fork (leaf 0x16e27c4b893) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1c234466891)) (.fork (leaf 0x1ea1d432835) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1f63cc758db)) (.fork (leaf 0x15229c52889) (leaf 0x15369f28e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(pinD h 51 1 (by decide))⟩,(up h 86 [88, 94, 118] (by decide))⟩,⟨(up h 42 [41, 58, 106] (by decide)),(filled h 56 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 20 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(bitC h 30 0 3 (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(start h 3 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(inc h 56 6 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 4 (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 121 [122, 123, 113] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x14e8ec)) (leaf 0x1de2fc588af)) (.fork (leaf 0xba16c2984b) (leaf 0xba1340e80d))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x2022043e879) (leaf 0xfedf625e)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0x1d61b435863) (leaf 0xc758723e))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1422744681d) (leaf 0x13365f4bc))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x1722dc598a7)) (.fork (leaf 0xd619c31823) (leaf 0x1da3ac568ab))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1d6394718c3)) (.fork (leaf 0x1aa2744a893) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1a23346288d)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x14be9028a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x15587a)) (leaf 0x1822c4568a9)) (.fork (leaf 0xfa1742681d) (leaf 0xda19426845))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1f636c6585b)) (.fork (leaf 0x19a2b44e88d) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x38c398670c818e30843046)) (.fork (leaf 0xe21bc2782f) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x13de744e6))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1f62f45d83b)) (.fork (leaf 0xee1a433847) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1da3ac6586b)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1b635c69893)) (.fork (leaf 0x1021e43b869) (leaf 0x12b826))) (.fork (.fork (leaf 0xe214426811) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x1762b4558a3) (leaf 0x15d6b3294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(pinD h 53 1 (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩,⟨(up h 45 [46, 41, 37] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(inc h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(up h 91 [92, 89, 83] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(low h 99 [100, 97, 103, 115, 67, 35] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 93 [94, 125, 29] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x104a07) (leaf 0x14d86a)) (leaf 0x3b05e0ad1542904602c)) (.fork (leaf 0xc21642a849) (leaf 0x12620c09803))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1021f43685d) (leaf 0xfb5ef3dc)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1822fc5d8af)) (.fork (leaf 0x1d21a433849) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x10210418821) (leaf 0x1e23b4758ad)) (.fork (leaf 0x17a2744d81d) (leaf 0x12f65727a))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x17a2e45a895)) (.fork (leaf 0xe61ac32863) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x16625449883) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1d636c6584b)) (.fork (leaf 0x1e61cc31853) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1c629451883) (leaf 0x1448d8)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x153876)) (leaf 0x1e22c4578ad)) (.fork (leaf 0xfa1742d855) (leaf 0x720dc1a833))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1ba36c6585b)) (.fork (leaf 0x15a2444688b) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1ca354628c3)) (.fork (leaf 0xda1942682d) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1f63dc79873)) (.fork (leaf 0x1be27c4d88f) (leaf 0x13b66f280))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1f22e45b899)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1722644b889) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x1ae35469893)) (.fork (leaf 0xfe1dc33837) (leaf 0x12a824))) (.fork (.fork (leaf 0xc214427811) (leaf 0x3f43f87e0fb1e43685d07a)) (.fork (leaf 0x1d22c454889) (leaf 0x157ea8290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(conC h 1 (by decide)),(pinD h 52 0 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(prev h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 90 [92, 94, 74] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(pinD h 58 0 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 92 [91, 76, 124] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(low h 125 [126, 127, 121, 109, 93, 61] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1706d929e)) (leaf 0x1de2bc5388f)) (.fork (leaf 0xf617c2d84b) (leaf 0xea1541a815))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x18622c41803) (leaf 0x1308b0)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x2023045e8a1)) (.fork (leaf 0x1d61ac2582b) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xca15426845) (leaf 0x114a27)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x13666527e))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b806) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0x1ca19431845) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x10f1e3)) (.fork (leaf 0x1aa2d44a815) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x10a12b) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1ea1d439865) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x10e1a5) (leaf 0x1468dc)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x188f0a2ac)) (leaf 0x1762d459893)) (.fork (leaf 0xbe16c2781f) (leaf 0xf61cc2d853))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x15e27c4780f) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1d232463889)) (.fork (leaf 0xde19c2782f) (leaf 0x12581a))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1822844f899) (leaf 0x141e7c284))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1d638c658ab)) (.fork (leaf 0x1b62744d88b) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1ea3746c8d5)) (.fork (leaf 0xfa1ec3983b) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x2023c460881)) (.fork (leaf 0x1d62ec578ab) (leaf 0x160eba296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(inc h 54 7 (by decide))⟩,(up h 87 [83, 71, 119] (by decide))⟩,⟨(up h 45 [47, 37, 61] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 96 [94, 80, 128] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 15, 3, 27, 43, 75] (by decide)),(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(bitC h 48 1 1 (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 4 (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(bitC h 17 1 0 (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(inc h 61 7 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1626bd578)) (leaf 0x17a2b45582d)) (.fork (leaf 0x1aa1742a853) (leaf 0x4f01e))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1ea3646a895)) (.fork (leaf 0xf61cc3585b) (leaf 0x12d82a)))) (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0xf21a433865) (leaf 0x11d88a))) (.fork (.fork (leaf 0x10413f) (leaf 0x1d632c5586b)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x12a64d276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x2b3)) (leaf 0x1e62ec5b8b3)) (.fork (leaf 0x10aa13) (leaf 0x2023e440879))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1a224447889) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1d236464889)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1822844f821) (leaf 0x143856)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x151872)) (leaf 0x3b85f0af1542984702e)) (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xda19416825))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1b235c6a859)) (.fork (leaf 0x19224444809) (leaf 0x1035ff260)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1c631461883)) (.fork (leaf 0xda1ac3284d) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x137e684ce))))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1822e45b8b5)) (.fork (leaf 0xea1a432845) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1ea39471865)) (.fork (leaf 0x1ae27c4c897) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1e2344668c9)) (.fork (leaf 0xfa1d42a835) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1fe3ec758db)) (.fork (leaf 0x16e2bc538a3) (leaf 0x1478de)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(prev h 50 7 (by decide))⟩,(up h 86 [85, 94, 22] (by decide))⟩,⟨(up h 42 [41, 46, 106] (by decide)),(filled h 14 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(pinD h 20 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(bitC h 30 0 1 (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(start h 1 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨(conC h 4 (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(pinD h 56 0 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1696cb594)) (leaf 0x1622bc5388f)) (.fork (leaf 0xf617c2e85b) (leaf 0x19222424809))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1be3646b8c7)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x12f82e)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x17e2ec5789f)) (.fork (leaf 0x1d21a432829) (leaf 0xc658523e))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x1da3ac668ad)) (.fork (leaf 0x17a2844e88d) (leaf 0x132e5e27c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0xe61ac33863) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1aa2644a893) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1ba3346588d)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x149e8c516)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1816fb2a8)) (leaf 0x1e22c457891)) (.fork (leaf 0x1ba1742d81d) (leaf 0x1722dc1c837))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1f636c6985b)) (.fork (leaf 0x19a2744888d) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1ae324638c3)) (.fork (leaf 0xe21bc3384f) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1e638c69873)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x13d673282))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1f62f45d89b)) (.fork (leaf 0xd219c31847) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1da3ac7186b)) (.fork (leaf 0x1b22844c889) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1e635469893)) (.fork (leaf 0x10c177) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xe214426849) (leaf 0x2023f47a8bd)) (.fork (leaf 0x1d62bc568ab) (leaf 0x15b6af292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(prev h 52 7 (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩,⟨(up h 45 [46, 47, 61] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 102 [101, 110, 70] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(inc h 59 6 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 93 [94, 77, 125] (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(bitC h 58 0 5 (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(up h 126 [128, 122, 94] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x165ec4298)) (leaf 0x1da2f45682d)) (.fork (leaf 0x1aa1742a815) (leaf 0x7f0fc1f03c0700c0))) (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x104a07) (leaf 0xfadee25c)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1fa2f45689d)) (.fork (leaf 0xf21a433829) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1e23b4758e5)) (.fork (leaf 0x13a26c4a81d) (leaf 0x13d84a))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1ea2f45a8b3)) (.fork (leaf 0xce19431843) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0xf60f41d82b) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x12e25449883) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1d636c658c3)) (.fork (leaf 0x1e61ec39853) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x3e83f07c0f51e43905a074)) (.fork (leaf 0x14e29451883) (leaf 0x146685508)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10d) (leaf 0x17a6ed2a4)) (leaf 0x1822c4578ad)) (.fork (leaf 0xc21742d81d) (leaf 0x1622b41882d))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1b23544c859)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x105e04406)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1aa334628c3)) (.fork (leaf 0xfa1b43284d) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1ea3cc69873)) (.fork (leaf 0x13e26c4b88f) (leaf 0x13ae6e280))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1f22e45b8a9)) (.fork (leaf 0x1ca19422825) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1ca31452865)) (.fork (leaf 0x13225c4a889) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1ae354698c3)) (.fork (leaf 0xee1cc33837) (leaf 0xeadce252))) (.fork (.fork (leaf 0xe214427849) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x1d22a452889) (leaf 0x156ea6290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(inc h 51 7 (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩,⟨(up h 42 [46, 10, 106] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 57] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 21 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 90 [89, 94, 122] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 61] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(low h 122 [121, 124, 126, 114, 90, 58] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 5 (by decide)),(inc h 57 6 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x16f6d729e)) (leaf 0x1de2bc5588f)) (.fork (leaf 0xf617c2d853) (leaf 0xba1540e815))) (.fork (.fork (leaf 0x720d412815) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x12622c41803) (leaf 0x1005f93f0)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x118a2f)) (.fork (leaf 0x1d61ac3182b) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1fe3bc758af)) (.fork (leaf 0x17a2744681d) (leaf 0x134e624c2))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1ee2dc59837)) (.fork (leaf 0x1ca1b432863) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1e63ac71863)) (.fork (leaf 0x1aa2d44e895) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x10312b) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xea1cc32855) (leaf 0x128820))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x1ca2b452825) (leaf 0x14d693524)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1568fc)) (leaf 0x1e62dc5a8b3)) (.fork (leaf 0xc217c2781f) (leaf 0xba16c2a853))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x15e27c4788b) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1a232463889)) (.fork (leaf 0xde1ac2782f) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1c22844f89d) (leaf 0x14167b284))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1f62ec5983b)) (.fork (leaf 0xee19c23827) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1de3ac6586b)) (.fork (leaf 0x1b62744d893) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1aa34c62855)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xe615429813) (leaf 0x2023fc60881)) (.fork (leaf 0x1d62bc558a3) (leaf 0x15eeb656a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(inc h 54 5 (by decide))⟩,(up h 87 [85, 71, 119] (by decide))⟩,⟨(up h 45 [47, 41, 61] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 22 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 91 [89, 123, 27] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 1 (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 93 [89, 125, 29] (by decide))⟩,⟨(up h 51 [59, 35, 19] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x164ec2298)) (leaf 0x1622b44682d)) (.fork (leaf 0x1aa1742c855) (leaf 0x610a212422843084))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1ea3746a855)) (.fork (leaf 0xf61ac2d83b) (leaf 0xf85e925a)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1822f45689d)) (.fork (leaf 0xe21a433849) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x10ca17) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x11219b) (leaf 0x12c651278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x2bb)) (leaf 0x1e62ec598a3)) (.fork (leaf 0x1021842c821) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0x102139) (leaf 0x1fa3746689d)) (.fork (leaf 0x16228448889) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1d636c668cb)) (.fork (leaf 0xee1cc31853) (leaf 0x12689c))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1822844e821) (leaf 0x145683504)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c03804006804) (leaf 0x1776e72a2)) (leaf 0x3b85f0b015e2a85302e)) (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xee19c1b827))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1c23646a8c9)) (.fork (leaf 0x11e23445883) (leaf 0x131832)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1a632c61883)) (.fork (leaf 0xda1ac2682d) (leaf 0x122814))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1f63d4798b3)) (.fork (leaf 0x14227c4b88f) (leaf 0x1408d0))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1722dc5a839)) (.fork (leaf 0x1ca1d436865) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1ea3b472865)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1e234466891)) (.fork (leaf 0xf21dc39837) (leaf 0x1298a2))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1f63cc7587b)) (.fork (leaf 0x1722a453889) (leaf 0x1546a128e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(inc h 51 5 (by decide))⟩,(up h 86 [88, 70, 22] (by decide))⟩,⟨(up h 42 [44, 46, 106] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 20 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(bitC h 12 1 2 (by decide)),(inc h 35 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(start h 5 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(bitC h 27 0 0 (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 6 [8, 2, 14, 22, 38, 70] (by decide)),(inc h 56 7 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 121 [122, 125, 89] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(up h 125 [121, 117, 61] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x16c6d129c)) (leaf 0x1de2c45782f)) (.fork (leaf 0x1b61742d853) (leaf 0x7e0bc0f80f))) (.fork (.fork (leaf 0xea0e41a833) (leaf 0x1ae34c63897)) (.fork (leaf 0x2022043c861) (leaf 0xff5f725e)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0x1d61b43584b) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1da394668ad)) (.fork (leaf 0x17a2844e81d) (leaf 0x133e604be))))) (.fork (.fork (.fork (.fork (leaf 0x103115) (leaf 0x17e2dc59897)) (.fork (leaf 0xe619c31823) (leaf 0x1f63ac5d8ab))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1e6394718c3)) (.fork (leaf 0x1aa25449815) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1ba3446688d)) (.fork (leaf 0xf21d439865) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x2023e47a8b9)) (.fork (leaf 0x16a2b4548a5) (leaf 0x14c691520)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x184f022aa)) (leaf 0x1e22c456891)) (.fork (leaf 0x10615d) (leaf 0xde19c27847))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1f636c4d85b)) (.fork (leaf 0x19a2b44680d) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1101c7)) (.fork (leaf 0xde1ac3384f) (leaf 0x124898))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x13ee76282))))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1f62fc5d83b)) (.fork (leaf 0xd219c23827) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1de3ac718cb)) (.fork (leaf 0x13e2744d88b) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1e635c69893)) (.fork (leaf 0x1021e43b839) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x1762b45588b) (leaf 0x15deb4566)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(inc h 53 6 (by decide))⟩,(up h 87 [88, 119, 23] (by decide))⟩,⟨(up h 45 [46, 41, 109] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 58] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 1 (by decide)),(up h 91 [89, 95, 75] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(inc h 60 6 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨(bitC h 45 0 2 (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(bitC h 34 1 1 (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 93 [95, 125, 29] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1686c9590)) (leaf 0x3b0580ad1542904602c)) (.fork (leaf 0x1b21642a819) (leaf 0x18620c21803))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1021fc3d85f) (leaf 0xfbdf03de)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1822fc5b89f)) (.fork (leaf 0xe21a432829) (leaf 0xc4581300))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1422744a88d) (leaf 0x13065927a))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1722d44a835)) (.fork (leaf 0xd619431823) (leaf 0x17e2ec4f89b))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x3bc3f8700df1b43384f05e)) (.fork (leaf 0x16626c49883) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1ba344668cb)) (.fork (leaf 0x1e61cc29833) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1c629c51883) (leaf 0x148e8a288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x17def42a6)) (leaf 0x1822c4578a9)) (.fork (leaf 0xfa1742d84d) (leaf 0xea1cc1a833))) (.fork (.fork (leaf 0xee0dc19817) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x15a2744688b) (leaf 0x1328b4)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1ca334648c5)) (.fork (leaf 0x2d83b03e0700da1a82602c) (leaf 0x123896))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1be27c4d81f) (leaf 0x13be70280))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1f22e45b839)) (.fork (leaf 0x390360680ca18822024) (leaf 0x11a804))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1422644a889) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0xde0c41782b) (leaf 0x1b6354698c3)) (.fork (leaf 0x2ec3d83f0780ee1c82b036) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xe214427811) (leaf 0x10f1fb)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1498e2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(prev h 52 5 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨(up h 44 [42, 12, 108] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(prev h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 90 [92, 74, 26] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(low h 111 [112, 109, 103, 127, 79, 47] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 102 [101, 104, 110] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(inc h 58 6 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 59] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(low h 54 [53, 56, 62, 38, 22, 118] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 92 [91, 124, 28] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 55] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(low h 59 [60, 57, 63, 43, 27, 123] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(bitC h 60 1 1 (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1508f0)) (leaf 0x1de2bc5382f)) (.fork (leaf 0xf616c2984b) (leaf 0x13e25c0f817))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1c23646b8d5)) (.fork (leaf 0x18624c41803) (leaf 0x1025fd260)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x2023045c8a1)) (.fork (leaf 0xe21b435865) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x102145) (leaf 0x2023c4778b1)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x136e664ca))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0xea1b434865) (leaf 0x1da3ac668cb))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1ea3a4728e3)) (.fork (leaf 0x111195) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xf21d432835) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1171a5) (leaf 0x14fe9828c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1578fe)) (leaf 0x1e62d4598a3)) (.fork (leaf 0xfe17c2d81f) (leaf 0xd219c32863))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1ba36c6689d)) (.fork (leaf 0x11718f) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0x101127) (leaf 0x1b232462889)) (.fork (leaf 0x1de1bc3382f) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x14227c4c821) (leaf 0x14267d284))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1822f45d89d)) (.fork (leaf 0x398370680ce18823026) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1d638c5586b)) (.fork (leaf 0x17627c4d893) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1ba3646a855)) (.fork (leaf 0xfa1ec2d83b) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x2a4348390560a814c21012) (leaf 0x85)) (.fork (leaf 0x1d62bc5582b) (leaf 0x1616bb574)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(pinD h 55 1 (by decide))⟩,(up h 87 [83, 119, 23] (by decide))⟩,⟨(up h 45 [41, 37, 61] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 96 [92, 80, 128] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 114 [113, 116, 122] (by decide))⟩,⟨(bitC h 9 1 2 (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(bitC h 17 1 5 (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(bitC h 6 1 5 (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 0 (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 33, 57, 9, 105] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x294c52b81be887b06fc3538353143d10ee4328c16886f2c7c4c68b0a847b08f461a82408867142c0b384e08863302423d8396885b235c4688c16884f213c649884c87830f04604441f9c7e395220dce8704f63a2220bc957143d105651e8c99146d104e51e8c9b147510463d587a0881f40f40fc903e874324141d0440b837e257451044098fce2c3a202cf711f050fde7e881f31fa50f1682f83c487eb0d4c51b43c998f216a21d2c3a520d10f161d29066873712541cd43b78b56317c2d043b58ed2324c3b54135903a04d440d43b38b7a169a1cdcc0b0bae0e6a1d8c85710b6305a1d5d0090a1a402a1d2d06303f641921d1c7c703590e8648c82170561047e08f81be873b206c65388188737302c10885b90b510e5e604839718de0f021cbc3c518110e5648287f107210e4e4ab89b8872319ac593881a871f0dac1b281aa871b136c271807f0a1206f20aaca3302aa28e21c5c2c5013603f21c4c2c5042e0ad21b0ca39174e12542d6435b8bae16821a9ca4106a50d66230844906ab0fe41fd81aa863f0c7c50e8353948a06fa1a7cae310950d262eb85d9117d0d0e092812703790d065ca85a88653275c4ed81ac863f28640c18a1c86330f2c1e881bc8627421484a428f851e3ba2187c28f1dcd0c261478ee486070a3c77142fd851e3b82112c2251c090bee1128e0285e7089470042eb844a37fa174c2251bf9093e1278df685cf093c6fa42d9849e37ca169c24f1be10b361278dee84a7094c6ec42c984a6375a15fc2531ba90ade1298dd2855b094c6e842ab840a3722130c2611aed0aa61308d74854f09846b942a384c235c2122c2451aad096612c8d46853f09646a2425b84b634e2119c25b1a6d089e69482270466346a14ec2271a2d0a6e601896a85332ffc3dc406f980201ba14bc8550f5e208214ac7810f06305a034c06900ca24a43b1429380da06aa147cedd03ba3b7a134c8c71192232c46681bf1396273c60b425d9042323440f42539b9a076c6e7424f9bd61f246f642359bb631246ee42319c0e1fa470442259bf207946fd42079b7236dc6208d8e840b35ec102825f04c236cc1038d671aee361c1028261048a36cc1038db51b3636746c78d831aea09a46b242079b46357461f8d5e840b0a3c14982611af2097c6b5825d1ab609646a68253044a08c411a824f040e0814849909119b908161028cea840f081c67c424f849e340a11ac2351a2108c61188d20844b0894698425384a634fa149cd7b1b150a3e130825f048a367c6d08d8f1af6361c6bb8d6904d3355c6a78c391aa1089e1138d050392341a113c2271a1109866b681e31add097e122825d1ab1091612f8261048a08cc1138d2b1a5a349468c8d1b1a2a342406b8d0684c3096c69d425f84b2352212ec25d04b6094c69e425d84b2352a12dcd3303be34d212ccd4103a6350a129c225048a34ba112c231044a347a118c2350462343a11ac24f046a3402127c24f04a642448478cda84a70814674424f840e33da122c22504663472112c231044a3432118c235046233fa11ac235048a423c8468cd8848b08146734235840e33d2119c225044e342a112c231044a33f2118c231046642348458cd6846708146724231840e33ca113c22519f6089c1189089210e334a118c20519c1089e1038cee844b0894113908b21123352113c20519c508966788207980233b2102cbfd19bd08060048c8b001507f60048c89001507ee0048c87001507e60048c85001507ce0048c7d001507a60048c690015079e0028c27000d07960028c25000d078e0028c23000d077e0028c21000d07760008c1f0005076e0008c1d0005074e0008c1b000507260008c19000506fe6018bff182506f66008bfd182106b65ff8c03181d06ae5fe8c01181906860058bf3001106665f6800a831f2fac005418d97ce002a0c5cbe5001506265f1800a830f2a8c00541859306001a0c1c97f000d05fe4be800682eb25ec003415592f2001a0a9c977000d05464a68002829f2524001414d928e000a0a3c93f001504de3ec8006826b1f4c00341338f9e001a098c7cd000d04be3cd800282431e5c001411f8dce001a08ec6e5000d046e371800682331b6400341178d42000a089c69b0005043e34b800282131a4c00341058d22001a076c68f000d03ae346800681cf1a2c00340e58d12001a070c687000d0376342800681b71a0c00340d98d02001a06bc64f00050356003864d0009034e003864b0009034600386490009033e00386470009032e00386450009031600386430009030e001864100010306001863f000102fe001863b000102f60018639000102de0018637000102d60048633001502ce3108008815f17bc00440ad8b0a0022055c359000902661aa800481230d4c002408f86520002046c3130011022e0c7800481130634002407f8316001203dc189000901e60c3800480eb0614002406d82aa0002031c1530001015e0a7800080a70534000404f81ba0012025c0d90009011606b8004807f0354002403d81a6001201dc0cf000900d60658004806701fc002403180f60012017c079000900b603a8004804f00d4000402580620002011c02d000100860028027000d007e0028025000d00760028023000d006e0028021000d0066002801f000d005e00080170005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x386471842fd9c3238aa16cc2d90b2e3d5216cc2a30a5a3cfa151c4f305460b6417e8ef289e713cc79542a38c460a8c3168eb88c4718843148ea28c43187c3118e8e8c3f18743108e788c3b187430f8e648c3b0ba430e8e5685d30b341748e40859b08c41668e2c84630ab41188e1a806f003c00681c900ca0e3c01b468b926e1efa31dcbe112dd14ce5ee8b9886272f743dd40718b0601c2113c2270c750a761138da9053a14cc6df42ad844e0ab41898daa8a33144c28c46898c6e1462343d00520311a1680390168d07401480b46819fce3fda33fcfe71fe919f67da830e8cdb3e547d346599f2a3e92327cf491ebd19367a58f608c970c0c79a428f9d5a0a3a324ceaf051d191e7428e988c8b3a0c74c46439d0a3a6a320ce5d1cdd08161028e4c8c7f0814725463b9b520ab2113c63b044e360231dcd7d1b290986836826085f741ac13042e7a0da41c2164d06b20e1096612c8e34853f0964719420584b2081471b425b853e387212cc63b05920bec173825b04b2379a31dc29f1c4118e614f8e1e84c341bc13043a5a0c20e9228cd04f0a31179e82585e68a27409c2894637a04a144a31ad02109dd0c3e7e1830e86133f0418446339f7e18cc2918fca8c670fdc7eb45979e7614b62798f2686073be418142f39dee0bca175cef505d514ae77882d889e70bf4295852d1dde13cc77f452d8a5a3c32295c52b1e350a3e75f828e85a73af416942b79d760ada297ceb705450bf631682fd0a5e3ad42cb8ec48a5f14bc769462d9d3e18a674586239cea1886730861f9ca6187671e82e99c520b361188e16855b36f414e42318a6608c417482cd1bbe36ec15642318462382a299cda7062735f46c842339a2a08ca154cd13046509861898261055241ea130c26121050c4e1898533055241e2299c2612101144e289903b0a4240c2289c40f208913be27790390a4240ba277c40f20850c3e18785231f9d0c3e1fb8fda86130c242918fcc86130fdc7ec430386060c242798f06861314b478a43038a563c8a179c2f3060613cc78243038a5a3c4a179c52b1e410bae17582f309e63c0a179c52d1e210bae2958f1e85b30b6417584f31e010bae2968f0e85b314ac78e428f851e0b642cb8ecc85b314bc76d42d3861e0b4c2cb8eca85a714bc76c42b786120adc2cb8ec8856f14bc76b42a386060a8c2cb8ec6854714bc76a429f853e0bcc12d8de305b10a7e1188e0e853b0a7417582d3056e378214ec2311c1908ce15184ef0a260a7c119829d0a6510ee5218a3f08760d4a30cc45d0b85184e0e986a70d45055e0ed849902c2055a274c85909d110460ed84108c23076c0d1817702ad0c1649883048c1f0ac462982b481bf078c06f45a98b52302a2d0c5a1181516ae2d58c0a8c1b07744a9460b83f22d1a304c1fd0c39181e0f186ea8c0b07cc553460383b6055a248c1f3092118060f287de8bff072401b436383ce0d8a2fec1f90b0d17ee0ed87a0877f0efc60445f983fa2fa21e3c3c718110ef61de8c088bef08045f845a38b46302a29cc1d30d4514561008626857f143c28a8c14854f1f9c593881e84b70afc12d8dc11b8636e46db8207025a368c6d482a684b717dc29c8d7b04b636546be82a309de144c14f82330a660a746898c2d1a2917de29c8d8f054f364c15345f184160bbc15d45ef88ce29dc22545ed9c72217471d45e9962232fc58445338a66349a28cc51920b1179e28c90568a7314e46d745138a26354a277c4ef1ac1178e4b18a8b14311766819857d2069175611f8c4b0485171e2bc85671829170e23385bb92c628821e9cf4d07a63d3a2d3ce87119e3a222d2cf99148e3e6a2cece8711aa3a222ccc9270cea21422cbcec312623b022c2ce951d0e319c744447798120d9c23d84768b03290c51f8c168ad327741adc35b181515760808c2b01f915564c9854d8cc626e22a5c2cb056108ae1158229035511f623d847d0a871b443b143b7876e302a2a0c16d04790aae0728105136d097e33d825387863022127c1c90cad09163fe87f7035908d64f189df035908967a683e31e9d081611a8541044a093c12c8de904a608146bd82451b060aac1038d96840b0aac103825f1b3636c41028dca8a8308c470942359c4a388c2a082351c29150612c8de505ce0bec164c2311c21096616485410a7236c412c825f1b3915066e385391b5a368c6e28db9188636da29cc2591b320a9e6bd825b844e35fa12cc227048a3612113c2a70a72150412c825b0a66089a2a0c5131aa914e62778d628a67349433d8d228a5f3b3c0f48ed08a5b3c240f38f0a8a57302478b837d1e31148e7e28a9d1f8d14868148b292055146660590550b76414a154d07503fa41da130d07d040241fa12fc2451b120984277825f1acd091615485190a26091228cc4ef1ac9144e6a780a91aa113ce6048efd06a23bea278ce8705163a22277cd5d0daa357a274c6651045139e5438a83182d131e58f8b0e898b212c2628109037d131642381311095129649487c7108d122e5858cad162512162d38c0a8903249c3b1447798120c640de805f072d11c65558aad035904663b3811908df1dcc0df446d88f6112a234c90501f9118e39d82dd01f9117e284850b0379116e60483c7153911664e489d3037d114e50e8cbd143d04663b381190ec5111603a808b09fd110e13b81bc887f) (ReplayFast.packedGroup 6 0xade15b82ea853f0a7c72348a784b23922415c8a7105518ce4538ff2860718cc7ce8fae85e70bcc3ab83031e6d28be1798f32915b0bcc79846338c6622b2184cfb3061128b62be8c08945329dc4ab898b11fe105a4e4c4711391256e060895a92ab12fc2618954901b1f9440641198196046243dc87b0d5a1a6a513c5cb172d13ce31c84f2944b26644cb81ac941f2c9c0bf4a0b92c62c7c4dc45518aae154460a4a059f620c224fbc1a713bf019c2ff49c9835a09143e388730f5b1eb42fd49af972217e24d5c2230f71269e10b89a3858a08fa250c4a1094606aa4d0c47b08a11b4e4b186d2933f11c4245499b8cfa22ba4c4c3dd12e230524c2c035007608fa4c1c0a10ab926067cf88ad12ff3eb43194045808a013c11f497d807a012c11f47b390b21eca4bdc7f1120a23ec4bcc885110606b24bbc021003e1d324b9cb8f0bf125c67a683e11e9d256e238895b0c190f767a78f4d07ba30221f0c3e1181125be53d8a7092d71b2446e8969917e329445e495f833606740d5437d86fa30224acc7210276050422f495588be00fe11d803f04810f3e33583ce92a7363c1564951805a03ea221c2750885253e42a87c5109d253659a8b370b01252e60585d7042216a24a4c7cf0ef2047a4a3ce871d12167446f8c16857f04a409582bf06851ede2a287b68b0b3a5c2c28e731cf525162ff81aa9283089c3c181be927f229c7f840f781ee03c411d493782f21e8249ac6b3037d24b605380a90d31248649288b8882f29dc20b491f82c608ea48cc15f122b0b5c11d490d87be3052484c2dd047523fe4e080eb030a06fa479ca8b151220d2478c0f9007a03ea14ec92105391afe29f86be88df1dc4237407b847601ec11f48ed825204ac60a48e782b623860b78602919f1ed4590881a916f0d4460442ad840e0ab40968da2916b16e43dc47cd8f9a286a33ec7590cf918ce3ac86328c73176431c452b8eae14aa175c75705d50bce3ab82f28c971d5c325429f8bb20a7a12dc5d904b509662ec8258854708cc2ec87570545187e2ec82330c3d22ce11985d90eae0b647b448b1846617643108ea0855b176411982ac840f176411982068c830814320468985521a2228cc2a90a3118d61548634905720ac34048af905619fa184c75906110c3e3ac8fb7061d22b64158fe2914f20ac7f248a588ae03f244cc1790c05224e0d181a7035522360de845f066e137243ec1af036206aa436cb17163a305a08cc0cf0cea0462274c4e90cca21644364879943632ec50e486f904621b6651881c90cb118402180f890a70b142ae484986da0dc40d548458d9228da421c19b0a9521064938850879f244440d43cd879a0f3c60a483986320d2c1e34837814e02a450c483581f630d407f483387a63d047928f2c906316e410b823c904f22ec65888b88c7f0b14307406980d217fa102c5d90c7e20c471381f7104e0812418c29f040907de0fb8e1490573f742588fde8bb3376c0b68ddc855317646044233846619bc154482784b6096240bc7010d9614e2409c19d0fa920460cf880f8ade14f2406c705100f19dc35447f988b20e5a3fac2cb008203e23efc05d007217fa096cdb9025a36da3edc7010e0a06b23ecc8590faf1f9c39247d580ca1f4a2d5cba70b551f4e02085fe81bb037407687648f9f1da406d87628f9b3254510405b8072016c2ff417f937605fc4dc47c38fce0a5a3dfc18502a628da3bdc77d0ef6305a3dec8550f8a21423a7c74f13811eee1ec81bc8f73175c2d6429790aa1ebc14b8c9110451ede29f8c148f6721540df429d90ae212a113ce8711b23a22103c227040e0a723d3c66f0cd603e2302cf2d1e8100c607e803101f107de71c81f71c7510ee21d8605182d1e963e487a189fa31bc280479d948a1b1c51c479b91ba06fa3ccc0a104fe1752391c723103d1e5e72f8e668f231f14427813711851e3e3e288c1026e213a3c6c16b04751e2e2dc85ac8f073a1c46e8e88887f3e6421f8f9a8ef322fc09988b88eeb2c9c585477385a20b2c59382968ecf0dec1ba81aa843f087c11081aa8ebb084c10a81aa8eb719a4599870e8eb33ee45458fba8eaf3bac4b28eec8e43141c3904753859e0b0460a4745918e1d123a7cc91137d1ade35d86b701f11d366dc8db70e8f04f40a181bc8e8b233460b47439f223e823a0c10901c2214239fc0cf018a0384262419780ce065a39ec0e501b21d92396c35314711ca622e84488e4f206c07388208e4b0a9c391cca110391c862828c148e3f232c0df471985ee305238ac37b06ea08aa389c44d18ea1122388ce671cf51c3e4dd8cbb1379047e3688a3902aa047c3b4470d8cc606b2375c8cb0d9222fa373c7c511922302372c76d19321d9a075c9b901d62702205c31f06a61ad420546e386a606fc4ae8a1e8dbf1dc436387688dbb16f42d146d992c62e4c50c46d38cd62cbc4dc46bf8aca14f235ecb930bc51ac60d686b1049d1ae63f188fa8d631fe43fa81ac8d5f0bb415d46a98cc6093a258c4b118151a963f584108d43258c34c469f92021a763f888fa832f01040cb85fe895b12bc25681aa8d371bfc29c469994ee286234bc1bd08be05bc27f46939eee3e3a348cf771f111a3e7a98f6885470a8c79e468d9e523cf2297cf291e8514ae297852a8c5b3a3475046299d1a3a9a311ce631ced14b67318e7c89e7))) (q (q (ReplayFast.packedGroup 6 0x1b4a66ec9791241334e473834b037913462218cd30379133626884cd04791dae3b58c9f0ec9336e239839681d303a403d4cd9953a11ec4a44beb88160d4c5f54bf586522fd265ac90112110a0e1438283037912460958490917b22ec65a88bc99af11e42254cd58e7a037440f4cd38142295a667c9250a8533361a18091812202ac1df4cc984ea3322665c09101562a92664c1690479330e56e886e997b3a441694adb91b22b6c5ae4cb9809a118407d4cb388ae1c82658c5b9042e168a657c6d1147132ae6558934995b08943cc8988898f2cf4263492b952e2e9449585f6995725743e64ca79282077c2374bef8b8a2fba173c2e704c1328e4c78bd71619328637888f099372f5c3838c4c8dcf248c43886e6992b2e4c5f3c6b517cd324e52286a710f10466065811899233e7c1844c8d945e3d1261ccc3915451b9e3e288c90dcd04de09b81be9917326c4614c898f8a230217dc5cb0b450b2616482fa8dcf230c64d86e687671ad4364860680b3016464183b2990f320c2d14c85840e0bf2640cf5b173131f61fc83fb186931ee1aa835a87670fbc1d94c799cbe14ae30f862d170a14aa59cca7716722fae64b8a1e87d317345f543e595820fa41f2427f84fe09f41e64c738152114a638c0d1018a24d2637c319072d31a633a884a98cf06fc1a98606949f085c32346499506293a308c49904261842179c64905e5319614782f2975b192432542e7975a0b9a164cbad05912e665ca8f7e853f0a7c5cc425984b22e62169ceab05a52e5e7228b9688d30b742344adf81aa2b7a4adc0bf12b52ae62588ab890eb278c43a47ad90e61eb2155c0e505550a660b68298853722dc14d4c3185160a044768c3098c70fbc22e871292431b444904a8d8b72168a4b9c9250f9d22c654689728a5722c42954c5f86ce11842364c599d2218a21f2c3e508850466067811898ab16e425085a2989b2a646014c498d8e181a622c5b90f19310e114871506aa111a620cbaf0a5930fe1b3846c987b3d645d44c259b7236dc612874c9877138c62384dc85bf15642d9846505be182261cc1e5044930d64af82b08c6718cc8004c3386ce3022618c8a5182904fe09f8958985f0dec4094c2d9d520b4a5a1c16b168530ae7218b96984f2c346668b0890eb1ab443a4c2583ca1dfa361c6c30c25307e7488c1e87cb0f945604c23843608740d5487590ea205a610c3cb06c5307e7a08ea5056e3cb2589cb0f195e2c4a60ecbaf1cd1306e5d7862290db21b45884c199e5e3d02609cf5717523dea608c46f03ce2502607cea5056d30365d78e691cf501be33d806e980f12843c54c0590aa1ec440f4037808600da2f8c2c50be1300e53b898f14e127f65c88b8d182d1af62308b1f17261af430c86ad167a27f25ffc5cb106d2fd60d6887b8d9a21ea151c2a311661a3c5f9c3d31e492fbe232860897db119460a4beb8b6216a25f3ca4510f12f960b1860297c719ac593813497c32a7454c844697b3258c50b4bd5948a21125e9c8590cca20723fbca9114f611223d6c7f70f8e1eb25e7c3530d66114a5e2ca9114f6112a5dcc2e105752ece544876d92c626e20afc21b02bd1b764b0893488df3a1c5ae8e88823311bc08c867519321db20afc15f0c05016660583ef0db900e601c80589763232c46486e28bcf179c5d545cf981616bc2e785a88d1f2d8c347440596c61012151cd7b16b60a8a30fcd7b16b6187a458cd7b16b622c2103cd7b040d2ebe5ad841e8c832d6c320420596b6081472e8e70975b2dfc1d24bab96fe0f125d4cb631ed92e665ad8e5a972f2d6c72c4b9596c63dba02cc0590bfd1c7e464871e82c3058430148b396b62d8c6bd8f3911652e1620d8e728c5318a415b469f924a21c434f4b818cd206fa5bfd05b174e41725b1cf6313ba3d92155c2ab020a32fc4df4b5d85120a140de4b5b9c9e08647284b4d981616dc1f785a2822f045c0898a1a968f11842244b45927e4002204cb27081118b6316852a968716e41204b4187fa111a156cd7b05592cfe4568f44967b26344c981ac967702a411d427f863209fc1e64b3994ee2882406c99110192cce05480a714352c7640085fa962f11cc22b844a960f0adc7488ea495d705e40ab42b7914e0ada295c8a70a550b4e45382d28c93229c324428f914e0a3a151c8a7054522ce45388b28f5b2ab43d6479782d2142c27045859d2a16142d3879693fb046c50189fd11fd1e463c88c9b0f1d2b9e4918979035a1f1c46142259e9a3d3c11287ba95cb208c410cc9110412b7e06780d30dc52b7647e8907182d2b6e0f381be95af25f44c14ad18142040a03cc0790a0524d649a831e92c329044b04ac184f209cc60a46c58d8a184a552cc09078e30c41294aa39e9a11647a747af8f5e232442a8600954324c44918388953f04944c14a4f92ba293c50f4a8f919a22f2453ceb305ba3ac212cc8a704b22a04717425984b2391a540ce391c7631647134a7d87de1ca23bfc77f0f0a06fa53ac6d10f9d29ce228846508ae3052467c901119d29ae37f8703035928d65198cc31469295e4be8a55808a261406f4a5384161aba528c93105da22fa526c8550f622082525ca9914772a74225496192c21f32323c2c50561190e32386431d0e3a2473f8c671ce5252e1628217057522be2e5894a8c23058c308482b861e20aa175c30f115d) (ReplayFast.packedGroup 6 0x2e7c54742298452055a267c66b151226ea25bc4cf096e16a221bcaab086d36ae2dc8dab0719016e3b3805a9b5b16e46864dab8b721e5a6d4c0c501962a8a356c3530d59036607080d9136d362e0708d8a8d5b1ab44ed88789b4f0d0436483489b4b0d540c949ab892a26aa6d0cc3d1ef526ae1f785b71355367e6468a2e98eb3cb463a4d9d983a31026bcc3791af131d66b48c74961328b42b78b089b3721642cc4a2f990220cc5174d9988362c1a6cbc16d15c91f6633487d89b2b27542054d938ba6173460a4d558ade3552505cb3d14152c263fd8b089ab7356c72f85849b232c9c5e94d738cf635ca6c6c7b3037e19a440c429792020a5a297cf2f0a5d362e06c89bc990713ec64184fe9b13249453a4d87844a30226c2c5ed190a306a63aca2f1e723d02129c25318ea0efa6c1c19f05860aea6c0c2dd12020ac26bfc1b10fbd35f611a84529af30df43ba41138226043c6b64d7791260b14529443388660e326bac41b1add35ce035884691df23bc47b88b89ae334dc60d4d6f9ce6306a6b6c923117121ae51f8581085a21ac3004c21866e30826b5c4e118d613726b0cd6118562e5c5408c849a8335746a24b998c823502517cf5d17311936517864c9ad328bc7a34d67915a1932169ce9305a5303e7498c0e853f0a7c7354d65853e39b2102c29f0409096612c8e6a9ac709641024d61840e13ca35ec45d0d7934ee41c8c08843f257c10f46b194d61ac248dc7e3123623f447d493786f224da68ccd3b181514461068510916b128c68c4193892a22d20abc19302ad1b164ed86c49a4b1b2c442869a936b003c69249b3936a26cc40d49b18cd226d44d88bea9abf0d042054d418c8635046324d5d840e18e26adce730b4e34b2673cbd719cd356646588ea9aaf249c378847d089535562498d3c82af05dc0ab4d5384223322074c46106de112a071c34301c603a2045c08b0479228e0b680a9114624226a8c5db0a2925ce535897297b32e4c5ec4cd786f2335a6a7c66f009a206a6a6c8d90f8a22ec3684d4b9816085c2d44c3d987a3ce43464483890615e428a4aeb83ba21f240cc819103d087e10f8aeb0355283e5448a0e9a933ce4604864d0c9e2fcc456493786fa24da6a3c127008e040a568c12515a135167138d438bda34ca6a0c585185934fe2338712963b220c58e4d3d869614244ac4d3b8b7212542d4464d8c9a3ce47a24d398f8e337269bc2ad05f934d623d8c4284df2e9c137496f93aa25ba699ce2f185534c625884a7161534be49186b88f9b288454587cc996711946594a0f8cd6283a413c9290da2209a696ce7f1d2933ae5938cea9a57263c49b47af8f8a1eba1e4cc0b04460f222a1c9290a8509be3e4826f12412cb649286d1165934a63688a9902a9349e49286d10ef133ee02f83be8793302c2eb83c898f731ec6054c498f6233ea4bdc92512f523ae3598c4891cb239447585e89953302479c82250c9d0e4e5448392879f2cbc3da83ce98931dc45228c4891332e9c2d4451793ba2a32288c16311310afe15f85110a2e23b240ccca9103134960b18017184616e401f4d2382da05ac1ce4d21892a1c842704cef8cc633ba5c0c0cf018a1ecc334881c8e472e0439143b38e3e0d4c1d981be9a3f0df44c78d1d88da302268dc2170c7d18261b38cd6859f0b3c30447238fce1ecc3914d198452058268bcba7079134561b78b469a2729dc3b647cd94361f3405480f89a230b1407e4839907206f2643c95f0a9512166058c870909343e1f78cf8991f323c4e0405b80b606aa686c79718d633b2546ca8d18151d2637886b315121dc433589050e91315e3798a9907691ac60d686770d610a7e14f8e3904b2096c70a8c571c7532ae5448caa916b084445a4c5598aa302a02cc05918150fa61f48c0a98e3034c63843c998160f242d04ce986fa33a2685cc8b1181342654e8ce8832f0dec0cb43cb922e0f2a56dc8dd15b50e6e1cd8c0a90f7276c43d4d078cde03e2149c37506f6087c1ba876712be2baa047c08f004e0a4a682c3c7005e0ef2184c3090b4a3e7a671c90519c5340e3d8825c989f2e2c5c78c1692b3140c62784fe890319dc3818480827f0de4604413992b204fc09c845e9a0319bc40d4cf589260de467a4c8f991e26f267fc865035513a648287e309d1338e3f18a4c8eeb1fc43ba4937963e122a03cc07909f10fae51c8ce3146d0f9e2eb8936871b06f419b838c85ab0b54140823e87cb09d413b83e507ce0fac0de4cfd837a0c641a58aa48e8b1d144e282688b0b399c7408584852f1f8c14b4cfb8cd62cbc4124cf988ba268267bcc0b0b7212542d14add81362452410c3b10fc6337c56e882099bf1f8c1d88cde90232a64657454f8a9e204267ac549102133ce00c801b003a11da678ca9d08f61b7a4adcb3d12b606b24e3c7790e591eee1bc87ba8e8b1d144e3826899df2cbc3b64ced82d2142c26e4bef9992134216dc54505b62fba48ac16b122933ae335881c8f7733ac60543e387c61eea675cc9b093615dc0d4853d042e2c5c4a582e305ee1edc1f44099878202641de4ce9916e0ef264dc9d51935339e383869e965b2a6467248b1880a19621e5cb2d116109fe1e583d104fd33963e7811e921b3a1c74484f108de0a041ed890c8e330b8c38c427f850609fa671c8b708b5338642c881e99bf2b7441146d39512)) (q (ReplayFast.packedGroup 6 0x4dc4948e271c2a096c6a28d651bc60f24605849507562c9c3ec85a11f5216947b983411ff2169c7c38d690bda0e6c73985ab0da20f2459387d906a61684604846106ce26c42258a9d14722e945cf83e710b6215c273840b17d62e4464b89fd135a10ec3be86e28b573c945d685af192e16ac6b48bad1ce616947b985a71ab2363c69b8c0d197a359c458899b0d061a2416485e71bb22d14502874318ea2c1c10b8de71d3916ae3718a890b5516be6b48bad1fd22c9c3ec85a51ee6169c7c385ed1c2a2f9c65585ab9b1e34dc6068cbd0ad3359c458899b1ade132679c8b3e87cf2c9c3eb43cf964e1f642d083c9181630243d68b930d5a2cf41e783fd06521c9c38943cf826e389c70a825b1a8a35946f18d690b4e1f9c1e78d8f1a6e17b460483c9164e168435a87230fb22e4c35683e71ce6303465e82f31546258c3da86d112520eac1a98fa90b4a302c7b983411ff23e1c43c8beb0c3202a468884c9092a1f9c3048db1136604e444d889506921e9446144c99e4a359c4588f39167e32043a1882b13023e346098605160e3a746f288ce87cf1eb460584950446175c2b485a909920f9c63d81c912b6259c4e445a1826e2f1c1e483b3964e36f45c689d50fb229dc64b8353082e1b8c56f83b2879330241e48c6318150f26605898f164e30243f385a114ce0f246988d0f0e2a2d322d0cc0b07de2c9c4d584950b6e16ac69487231b9e08645a6434198160d041adc3fd1b8d0d061ad8ded18161dec253821706810d6e6048c0b06f237b43bd8b170da20d6c59387d906a6129c2b78827147210543e48a9d116e13fc2f78d0508be2fac0f1895d0e450d065cf8ba5174e30241bc8b17164e1f641a987e70b4222641a083fb07f216bc205887910fa119c5438a830d7e360466b83b10ea6374c40e435b894e0de46a882230bae0d6c2e785a907f60fe42d98dea8ef704dc59387d906a62f1c6de8a7713aa2ce45c68c9712ae257437183b387661dea43ac2231abd1dee4d787e7101a21d43be877b035a0ec459a87c7084d37b66df8c0a879329a41e44deb90fa2ee435f8c148a33316428c4bb985822ee26f4ccbd183d379e43888ca86b7088c1ad4cb19962302a6d3c3530f99232e4658da717cd0afe15f87a09bcb0b146e94d9f8ef6367a6e9c0a90e62341a6c2ce151b0936c623585571b6131a642c8c689b7b2c9c3ec8d7e9aef15446de48a19252253c6e945199ee631d421f8dc10a3110fe7b98c750c0a3dcc3a188a11aee10fa6eecc851929376e0b6839c9b4302a40184d958cd21cfc4de4ce18cd233826bfca771b2935be7f48aa30756376a44ec29f113935a66b2889c992b36745decd991ade303a1e5cbbd079520ae50286338c6620aa297c52f1b41168e3168d6889ab12f426a85a2916b3e344c08fe9116a32546bf4d17892a0d02436ca43147e25344364d03964211c2415c82b1bb911c63d98d03037d1046238841087932a642db84950792085c49486d1090a345c1f988270f8a33926f1c39b1ab537866ce8d74882325e42084ddf966a182a5e2c0d101a633c45e28dba983f2cfc640874305d61a0c34482c90bce37645a28a0519223ea47c68bd718263a7460f4ddb9902376a6eec68719ed35a66b48c810e8628144158c1918263e344c086330d0e35fe3448d7f059114664cd8a050a3135fe2f3893f8756376228ccb45127e14646ec8d7e9bb71a0c3a18689140a0b245a28dd90bcd35462bc82f11aa1146680985189bb3404c53c4d699e5e35a2344d01b0d113706202866c83db24c40f68dc09baf0a8c604497b8de225ea5e3cbc71bad094e1298c08935f2c944d74dd7966e24aa58ecaad0f8e2c725a0c9d5168135f64cc8a7b144a1aac6be4411882206b21b4c4a706d12b3e5678ac7161d37561a58c2099c7338c36e454f89d224143f18c4919550da61b4854e88231f1c2084dd398d20d4a6e8cb190e1d357e24a85d70ad2357a6e7c6c9119625a26e6c941138a251a6e5c80313262c2a6e4c09916b91e6e46c879a9893215462446df95321b7a6e3cbd9181537162a98d2099fb33f46044dc382da0e421c9c98d0725370633d88509b7f085c02c4dbd8b8e17f26b8ce271ae136ee5e781be9aeb32f46ba82d29ae338542f68d7099570d4c6554db596421f9c5884137826e302a5d9c66f1765354623c8d509b672c9c59e848a99ef406c67b4db18b660b3a4d7cbbd135d367e14a81be94f3406c31a40b5816a11cc53949af94f2244c4d74ce7940a08a43a141379a3604dc67344338ab610ca6cbcc3b1b2e13726bfc5e705cd35de7c68da9182533de3449013059218d42f34c95875624fa45acfed11690c0e7cf8302927f24fc34248b5927e400a336cf910cd922867c88fa2840b0814322489f9ac6190a44ec2050c851a2682486888a33412428c45e7a092179a375c0a90a7116461bf8d7e8a23126428843b7833622d2114cd9f181104de09b8c0a82af283c6c7413782ae0fe41fd8d77026d055e0c98137826e30240cb8229026e30240cb8bd90b22055c1aa4229876e08a41aa43b7892a0eda09bcc0918c621c449286d112021fc45938c95092a2e9c1a486eb042e145c44f88a1113a21e45208136992b085c68c4bd9842e33da3b5c6d10ed51c9e233846119dd04de5728727026d1ad652286b5192a2f644ee8d3e9b5f041439e870e951f) (ReplayFast.packedGroup 6 0x21ba073c0e707f6003c25688e712620fbc1fe8a9d08962f1c52c8a93181202ac1cb867b1ae607b43de8a2d166a216442b8d3b189e02b2073c0e703da10c2073c7c91296293c3fd809112620ff442c885506a6104c45b8c09154a11ec1ad40ad8dba2a7a029c5b900d2293c4a582e50122302410b87e707f61c9c00784ad058a24c4073847b01562c7c2f883e9077e0ff444c8d4b086a01a41fd8727001e12b4527809118120fbc2f882c5042e252c49880e708f61f9c0558d4b11320b9458f83e9077e258c2f788e705f20ff4083815f075a133c050803f123205b402983951906022c45280ad17d9133e0de83e307ae0f544e08c1508ca347a0afc069058a085c05589631812076c55288b719a613dc5ea80a1007e057c4d3816d19c235342aa83530dc6256c08783ea886b0ef445b8cd309ee028401f815f134e05b467084151a9a0d4a1dfca2d0ade328c58b846d08ca171a055cc0911ce16e44da816317ca117c0de87c909ba02ac665835b86b60e5a073c091042e1c9c1fd800f095a239c4a582f905ca006409383e9181211ec02f839707c60f6c1ef8033182a16d423282cf1a3e20d459484ce812330241b3894b042e1c9c21a842b06fa0fec00784ad11ce0b140488a2d01ce1a5c1a5810d163e13d44b18c090ea60f8c1df81148d2f0b141be842b18120d9c0738b1f09ea258c0488a2d086a085c39383fb001e12b447383430ea606f42768c0906ce039c58f896301222cdc59a82170fce10ac1be83fb0e4e003c2568a4f07fa0b140ef869702be011c6a384f711e62ffc2d4469792c61b4c68888350cde30144dc8353150e2a0c5998b8b0762330a27acad11766022a276cc0907c633ec0de40e7812228b4604836700d2252c17a82170fce17c4393843508560df41fd800f095a239c16285b9136a058c5f28d19106222643e484ed09ee2c9c26e80e712ca30241fd800f095a24c43a983e30e820efc02f81ed0d2e2b6c0f388bb0d921eca073c10719990246604836700d2252c10b87e70e4e10d4215837d07f6003c25688e712620b140488c0906ce252c17a87e706f2293c2f8872706fa0fec00784ad12620ff41fc8c2711ee1e4410b8be509ea1f24073835289eb003c03482c50b722b3c2e78b3316422b2458940918b7226d40b18be51a321f2427684f709ea35cc59384dd04a6259404883e306861a5c647803310691d4e3878c8f0cde20d2393c3fb0e4e1d163b38c088e4f1c9c1aa8069129617c449883fb07f2085c1628037164e302423d80650bde25141cb866f0e1e1db44dc817f0b72274c1ec8965092a33b444c804587c60d0c0f180a1130a011406f8d4d037d00de01b8c088e4f252c4988a4f06aa0fe41fd86d105f2085c2dc8727092a2262393cc0906fa00e40e480690db317c4162847b00ca25144c68d1f072e25e423280ef01ea22fc2ea8c3107ae2d7235ec08d015e02cc60a46b59aaa2fba2e7c75d123e06aa2d9cd611c4e17b46ee45af8032302418c804908c225441cb45ab9cbe17b46ba45a19cbe357412c8d410b0a389c70a85ed190a3782045c0a1024a03f203fc07f011516660688bce87cf389c6c2426b875609aa1e7cc9107933e1c7c64369940a09ae3418b4519ed04de60c852f17e6304a073c741163e258c4de8d8b01ce2142034c3cf10e209ac6058dc71812326c0348c2f1a6a0d541db826f1a3101a603483cf026e1fec1b48d9b1816371c09b83cf04d630241f383fb08660f24264c46710f61f243e383b7167a0d540e48bf512ae2c9c07544338ff60df43b383b70f9216643a080e7084b2c9c38743c9826e19d46058dc7079e326c36883e70ff6302413580418596112c6ab8a9d01ba1dac2cc87850f9203ec1db804106a90da660584951b8e0fbc1e78c9b0b421b4443d88710dce0ff41f38c0906d2119c212840b17d6325c4ab86e31762232c57381c918850da603483e7079e16844388c0b1b8e1254604826b19361b441fd83fd06d2172c1e48a9d138e085c44c43c988961c543b38d1704de0eda1b4cc0b1b8e0f3c2d086e707de0d4c368887b10e20ff41f3826b052f0b2c6558879081602a46e98a870fea0d540ed83b7167a1f246858827151e231c5d284e70e8a3742034cc0b092a371c1f783cf19361684373826b07f20fec4af83fd07ce30241658461009a0d9c62f86b7089601a46058dc7079e168437383fd052e2e4c604826b06d21322034ca9d00d208ae33a8d5707921daa034c6d110e20d4c4e38879174e172c68b822b0fbe01a465084328b4309ac1658c0b1b8e0fe41fd895f04460aec1788bb907de0f9c09b83cf0ff630242eb8c9b05be1254149821f162e1f4c390867b0f421f244238841145a25641dd85ef1b36215443a44c99816371c1f78963163e0f3c43d83fd07ce09ac165804d0d6e1f3436c83531352132447c8703133d132633a811907921b92102ce27040a2eb46d18d410e2232f46b388b113361a0c34482c90bce37645a28a050e863204264443b8e0e2cb21f3c923079f302c10b8c0b04d60b2c63e8dc687931e1465c43419b3e1b9214bc7ad0d7909ae604813706821f0c42a83e70cc61ebc14b87e70ee6302c1358495042e242c48987c511921f9c15a8b4d1262253c685894d10e6225c44a832910f109ae11182b504d6099c24a850d0f410d6e5168d728683302c1ad83cf1fd2)))) (q (q (ReplayFast.packedGroup 6 0x17b46998711164e338442c8669103a228c0b68ff9053e161444e8f25175a36a432780cf01960df468f898f0bde03dc7d480d9136e28646c784c5139e272c0c68d371ae22cdc579818f928e16ac28c418787de061c5c58b8f0b960a747fc811700d20fe41fd805311262a846048f3900f21fa47c383fd042e0b145668ad5073611c40c7894f10aa1f143008b35166e236446885810baa139c639418f9ee616940348e5f1126389c14f895f1c2a096c2f68d330b0a22747928bad0c9e22c41cd8e7310fa2c9c3f48ad519c22b1c5c58b8f0b96258c23d82c506a606fc0f3818f0152283403d85cf0686009c0cc418f80d2397c7138e1504b617b4699871108f60a7c2c28f7308a619245458a77151217bc68f8fa91b1e24dc2048d371ae2063c59a85ab1042251c74e8c590b4511a64c784688333009401187f9020219ac4db4187853a3fe41f7807912c6045c03483f907f6014c4498aa118123ce472f8e27053e257c70a825b0bda34cc2c2889d1e4a2eb443e8b270fd216947c38f7307fa085c16281a11f52061c6a48b3f116216e41d5839b1ce61c442388c810e8620ac4c08f8d182618140cc82270b3a12940548b33106e178c1a98a871a3e25346ca44a592be2c9c3f4823b0b9e05b40118ce11b4d11c603483cb98722a8c0508d4d134d061e72f829f1c2a096c2f68d330b0a061a14ec21706b5061e616829d1d3a061c6ce429d9cbe0a7c70a825b0bda34cc2c28c2d1aea061c74e41a192c62c9c217898f125a1e9c6894187830e34da0cccc59160e3a746b881878a9e363a08bc06907f20fec0298893181211ec79c8e5f1c4e0a7c4af8e1504b617b46998585113a01e47928bad0fd221f41f785a51f0e3dcc1fe8217058a034406281e301a6291408b837d1326347c4c6898f0bde3ea40c389631b761864229843d1b1e172c05484111a6e01ec74e8d9d0b5632a46c38bbd1162181421f8c131ff23e342384187842e0d6c1fc83fb00a621f408b898f07de302423d837d0bde26343648a4500d2034c06280d111262a844af8b270fd20ff410b82c514722f5414d806d12da18ec516853306262aec5ef8761108e1f1c59e8299192610f44d2839d031a2ae451385e911ca06845ed411780d20fe41fd8053112601e443e8217058a045c516806d06b5045e36483ef148a034c5508b270fd20ff45878b0d092a045c331835b14722f540cc8151053618ec55d87611096211c42b885b0f8e06b455c86a719260f2c22941178d920fbc52280d315422c9c3f483fd0e1e16e444c8a3917aa061c0a8829b0c762aec0cc81170ec20a7208bca450ebe1d84252884b049e2ae442d81ad12c6313c08b446992c610bc53b8d131ba6287a036c6c9148a302423d83fd14722f5445b846900da018c02b84f90b1208ec11e80a911ba181c3aa447193020eac415446998120fec1aa8767004a0ef21e5ca83189d0d6e5d38d18822f045c3624079892a01e203fc07f02d235aa03cc05307f20fec1f783fd00f202b421c844106b60e2449882e505f211a4274815b8b9616d42d8858912be224c59087e91812056c1e68a7b079625841cb8c710f6619ec238884b17a61ccc487894d08a513a603482c506b60e240568441087201e42308053099f085c11d807b00ae0d540558023020511a603482c5015a110421c807908c2014c21ac3f907f636b41df435b815a110421c807908c20fe41fd805300d20b141ad83bf06b602b40298441087201e43f48069042e0b145908c09012202b41fc83fb00a630244af8b21054a01e4218c3ef07fa172c2da85890906056c53d84e919c5024611d816d00ae02441aa8125004a31ba1dfc5b90b9e008c56883be86b702b41fc83fb00a60a9403c895f07de0ff403482bf842e0b140f2807b1b5a172c2da85891812120c0ad8a7b09d21b720adc2c519fe214c03182be815b317c604407980d20fe41fd8053042e0d6c6d6895f10fa2c840f280a908c21fa41f783fd07d2302423d8367187e10d4218835308a602b452c8a2d082622dc2228079077a1624012823d02b60d52218cbd707de0ff4218443588c230241b3847b00d2085c1f783fd07120b9417c85ef08a6291c2dc8db11a32142c0b483cd047a12440448d770d7910c65908ce10d422b14695435b98660fe41fd805311260d6c073c38910fa118405081070152248c2dc87e907de0ff46798c0906320e5c012835500ae039c590888c877f302467983ad863222341cb8057004a0d521adc0a100a6057e1fc83fb0fd221f444983ef07fa24c4083835b00ae0d54012815e86b702840548461164e039a0afcc6f1811041e23d8c0881cf112c6048cf319fa0c645168397129e19ec425885906a602b4229831f0b962232056ca5d14b62c32029c3fb042e1c9c00784ad00a62f92055cc09020e0494637409188c20b142348d4f0205014e3e4872700d2252c17a8a4f00a61fec2308091042e0b1467980e700d20b14527894b12621c9c10b83fb001e12b4473809100a633cc3fd846107de0ff40af885910aa215c42d835b153a112c5e38a59152630240558c4f015a0c621adc069058a293c4a589310e4e085c1fd800f095a239c048805319e61fec23081db07de216442a8353181211ec61f831901562f5c3838a9f1afa25ba0afca4f0ff611844738c0908f60c6405580a1024a2b44234866f009a) (q (ReplayFast.packedGroup 6 0x8c1d3831918110c263688811147628e2181c5a51aba09646a08585185a16cc79c82290e8630245cc864d116217b47138a41194e30943168dd7026e1a4c34883091ff20c0c319408f8b5212dc25d808f0942008c1d343ad9b8e16947c380531b4601a474e8d1b023a085c3f38dbf1ee6363c1fc83fb190e3c942998f8d058a0ff413581a11f52260472f8e150b66357412c8d410b0a30b463a874307562e6432688b11ff220aa0d0c963164229dc4c781a108d22b3c5668ad5171e291447f8b35166e1f14435426b9b7e3dcc6e38f870b4a3a740348e5f00a6368c6ae82591a3635042c28c2d17320fe410b83fb190e38542d9864d1162363c08e8fe904d601a47f48dbf1ee6371c7c385a51d3a397c0298da31aba096468d8d410b0a30b45cc83f9042e0fec6438e150b661934458811d0a3212546e38439088201a410b8a4f058a0eb228ccfa913361462135cf2518ea1d0c1758533079e3fe413545338b72389c70a8e5f0b6617b4297852b1b7236dc4bb87850286304431683e71ce6354c6c384f48a3316947c38ff907561a0c34482c90bce37645a28f3919cd0eb660485b915ae01fc2d783ac89eb16cc266cc131e7218121d1c0af011a0b7c0598c090ece02d46e286bc82af1b440ab84810745063e627861882af1b442408cdc823b01a416d849b0b7230241bc81571542085c16280530a2e063c1a984cd149e1afc2b7880f193629f458b811d00d20fae2dc8217058a061a08ec899005f1b4420a8a3907d622dc6848a9d005e19ec2f7895509fe140c3e4826f1b2622ec47a82d50dca02a408e86e2899b055c0c783530936085c28b84c598120de40d781b106aa2f841aa85b9042e1b441b0418f8936085c0c78c0906f2215408b82db0936085c54683f907f621f44a586bf101e326c58b8d1900d216e410b8ba70bae1af46938831099a238c26984c31b2d063e52781af03620d5454641878a221ad42c88da482af055c3f380530cea2a840c784710742216455080530cea0d3c2628851030e032c0678c69031e13a63a580e50efe335440e812111d2293c0d781b106aa13a42308d1507162bac3ed44e995ee36ba262c18f0cea014c2a144718da21d920c7c18f074333d4604418f953a04fc5508c69031e0a942538ae3153a014c1c9c67515422a6460480e906f2203c57b8b810eb623a408286e4827f293c0d781b106aa04fa0c7caa1042e0e244a58d83035e06c43f4835518d21b440c78369953a04fa0c7c85900a6063655087cf0e7a23a4571881c827f2a6409f8446830f30240c3805302ae062e550867519ea046442c8665022e1c6c1a7881c830f01a410b8117030e06261fd83f910fa30241bc83a1149e0fbc1fe849b0b720b144078cf516521d243358a8917c6348c59d86e2830f126c65841579a361eec604412f98122f146788b40822f1ffc3f18a4e80f329043cd8c8906a5014e6e3811700d20fe41fd805311262a84604847b1e72397c713829f12be385412d85ed1a66161444e80791e4a2eb43f4887d07de16947c38f7307fa085c16281871fd216e40c484b1113204bc1cd84711ff2193c458815706fa264c68f898d131e2bbc57c85ef1f52253c371899b037e02a46b781e70b9e2cfc0718023185a04044bd8e9c82af0fbc1fc83fb00a6224c4af887d0fd201e4604847b00d22a8408b8189030e16e410b83fd1f0e3ce40978ff91cbe389c70a825b0bda34cc1cd8e730e220a7c2c2818b197a0b4c4a081571ae1062e1f78f731f0e16940348e5f07f20fec02988931c4e0a7c4af8e1504b617b46998585113a01e47928bad1a9222c479c8b3f030e045c10b83fd10fa1fa4604847b154216e40c4812f075612c444c8fe9058a39cc2388c810e860bac34186890592179c6ec8b45140a0f3c7d48c13085e29dc302818b044e250460886e3141e36820c5ce271c2a096c2f68d330e222c1c74e8c9a825f12c47f480691cbe389c14f8e1504b617b46998585113a3c945d68b27058a032c0ef8da910b23384334864f1ff205b4097881d07560e6c01f8299114639cc22f868b0e22137455e8965157206341c98a291b2a03ac6c78fa9166a2cdc5768a83150e34dc6b8818e831301a40c385b91fd2045c1fc83fb00a6224c5508c0908f63ce472f8e27053e257c70a825b0bda34cc2c2889d00f23c945d6887d164e1fa41f785a51f0e3dcc1fe8217058a06240ef8da910b23384334864f1ff205b440e849507560e6c458803f1ce6117c38884dd12ca06346ca8b0b01d62cd459b818b1506251c6f4418980d2061c2dc8fe9022e0fe41fd805311262a846048f391cbe389c14f895f1c2a096c2f68d330b0a227403c8f25175a21f459387e907de16947c38f7307fa085c1d58ff91a320e6c5d385d31ce611c4388864f11620da47b985a51e7201a472f88931c4e0a7c4af8e1504b617b46998585113a3c945d6864f11620e6c739871107563fa443e8b270fd229044ae818903ce03540348e5f1126389c4af8e1504b617b4699839b1ce61c447f48c0908f63ce414f858510fa16947b982c506fa347c4c785ef08ca3ea4371899b015235bc2e78b3f004a32f44868396831310245858a0f166a2cdc6c78d370b56307c7438e890b3a237c2738a210e9e06246e64369928232f459f8c1f19022c2c3a1898f05d63ea41b4418d80d2397c7138e1504b6) (ReplayFast.packedGroup 6 0x97c47d86eb0b7231142ea839b1a322b2c65a8ba719c2058c66c80790ece1864225429d94d625cc33a84d70dca0aac3c28a8b08c5097e04480b712f1063e044811d029a1f9c21b8b1f1b9625e408e814d163e02246e5818f011205343e386a4831f0ca4044811d029a1f9c6048db5166a2cdc3ba8d79086e2a845358b3d11f6246c366890710da0a740c78a38829b05341cd4205967a12120a6c05300d22a8404487f10b72085c16286d106b6371c1fe814d0392097c5938c9b0976081406086ff110a1b0c69281131812252466c8779117e1bac3e4837b149617bc62285d504760b5458b846505120a2c0b685c707ca0bae6c6805d12ba1efc3a789790da21f1c0d68a6b0dd6175411d82d5051605b42e38ce119d20fd2102c089023a014c12f8c9b1f522c9c792814d0392371c1f78f7307fa01a410b835b0da239cc72f8da31aba09641758d410b0a16e47f485a51f0e0b140d68b3d12ae3fe424a8c090756352c1f4837b0ba613dc0a88a35082a2f5454e8a4b0bde119447f81e5044e32b410244f7823a01a42dc849501121fc45938d4b0ba605340298c0906f6255c6e383fd042e0d6c3688aa1058a10243068b0b145a22dc47b88f904de252466c8c831496341422f87991965097e0a681c9042e0d6c368811d0112135c51a825f09cb220c442897902a223dc6d9425f85d6014c034821706b6371c1fe814d001e0fec4248461061202243f884d70f3a1b440aa87b3114228b45508c090b720b146b688bf138e25243e481df0de22b5c1f2414d9b8e0fbc7b983fb07fa0fe4034821706b6014c3688e7305d616e47f48089023a0b1472f83550942173c0ed89b50152349427288f711ea30240a684d700fe0d9c18c8a3502ae333c45b814f02a22c2412f414d981223dc6d18d5d04b235042c287f10b4a3e1c7928b2719362cf43ba8b0d1f522cdc59a8ff9075612140a8814d17aa089c61c8204829b326c7d48f251b46357412c8d410b0a16947c3814d02a210545ea8a4311fe2a8c102859d09cd139604480531b8e0ff403482c506aa058c41889b507de3dcc10b835b0da2397c6d18d5d04b20bac6a08585154204747f485a51f0e227c6b6877912d63fe43e4843b076e3ea42d082f309ee371c1fe821706b62a8426b84e489ef3c942b444858e1a1ac2175c2eb1296068c0d3835517b10bae2dc821705d60ff424242eb80d2085c176835b00a61b4462989310b72022416282eb09ab074c44286ff117e349c37589490876175411d8a9d0516058c604876717c2292c58b83f906aa119438c805b00ce15ac6e442eb85da1b44629811d01121fc42dc821709aa145c47788bd164e2cf45858b0d096228b45468d4b0c220bac1fc83fb06aa07240d68151146a302454e805b0ece0f9403384f70779145e49882ed09aa184417587c90da2314c08e80890fe230242bd8b27167a20fc5868dc711ee0fe41fd88bf00b60f92272c069042e16e424a807f00a61b4451c808905f71fc41628ce506a623d40ef82fb02da223226bc46106050bae04486d100d20b1410b80a10baa0a2452888e30b7200fc0b689b505d61fc46e383fb06aa30243b389f7164e340226ac2ed0112134e05e84bb818634e21f2c49500d20e8e22f84ff06962d740de816910610bee24a8d270da216e423083031292271c13586f103be2ca456b8daa85d70bac0cb8c0885d7184403482170b722b741aa8c5481130bec0348d1b074612541628217023a1f9c04483ad1d3a014c6d18d5d1cbe09646a08b990b0a30b46a48f39181236fc7b9838912623e1c2d288b1073639cc28b8a8915be1b442d285b91fd23dcc72f8da31aba09646a08585185a38541f385b304521d0c17583910e361cbc08c8c5712823ea43168a05026e22d21d1c06905f60e762dc82170712293c1628843033a2b740b58b4318fa0e8c6034391873a0e446c888eb0f3615021d6c5b901521ccc6228dc304750e763d98cea85f702246df8069042e1f9c1c48931058a2c841d6830b09760bec097c3fd07ca1c7439c873b025e0e746818ad512c10f961fe87e70b32340c06a8a4107c90bee03484bb0b72014c1c48931042e1f9c6df8089075a302426986f313aa1b7c681849505f62582269c71301ee135225dc2170fce36fc04483ad06160b1463e87f7097627544b184850b961a6436e8733189112ee0448069096f085c1628c7d18121c4c0788c4486170c2c60443e587f20ff41fd8c870dba114c2e580a90e621ccc6ed823a875b2c8404482170fce0e244988a4f00a60d66332811910b2302438d871d0dda1bcc412886f06161eac421819d06b2282a185c37d06ce1b4a0c7ca95031e292a181cc33149509ae66a872c811309ac6e383fb00d2085c52782c50b720eb42308ad708d20eb46e383fb07f2293c1628089011f015c11b8cfe811301a410b82c50b720eb456b8db1023a371c1fc83fb190e09ac6df8f731a360e245278e9d1cbe014c04483ad1b6211842dc826b1b8e0fec1c48a4f042e0bc412583e5011d02260448c0904fe02cc68c40899ce6023423085b907f60ff4047858f01660c14185807118662e9c6d183e708c20eac2dc8e151f0e363c18180af0092008c037845f0112336c60440899b2615442728337037a02242fe856718110c0e07d813918120c245238dd5060511a6418816900ae135c26983551092))) (q (q (ReplayFast.packedGroup 6 0x38408287648ee71f843f281ac8ed719a4212465d964e26ea134c2af18a20ad20fec0cf03fa19a413489ba852b197412740e58cea03940768105109626ec59a8b3716460a523adc48f091a23023aacb1f12c603aa36fc6cd0a711b0616082e105691ae648286b88cc3198412746138fde1fac0d644d98932125c0d5449f8d82184a24ec49d093d0cee0b5855b06761b7c63f84d88e730b5c332c09b01f118ce5c18aa916d9185e5578ab10359185614482388b2f040461b80fa8b0704f405180fc8a473fac7ff43f79fc23ef41fb45219f3a3eaa174c2e91ca908c61188e3085b308c471542098412165c7c542098412148c7bc420985b214847b541f3950a07cc319420390c6080c10441fd922607f45438b3117222fa2243cbdd0f29052e243814a8193121c0644055890e01521a2c583068906e62c181b88bc3185c2f043078c2e0c1a148c6170521060630b81808ac318542b0433f8c2a0cfa31bc6370cc9144e28987388ea718dc39c474b9f2e3e923a4cf711f09199682886648e73413c33246eda09a1bb2398d04b0dd913be81184ee881f407420745979eea148e7b385219ea2165a207c40f206e1484816440f881e41021fbc3f70a463f221fbc3f71fa9195e2dc85cb0db518be4c78995020f041c2234627858605ac12045c388ba2e0c2e1409383a6026c04946078392195a2d7c50b0b5d0cb60ee8331092e0cb2100c2010c0d18960e986248b57074c2d54587840218ba287c56703f2143c1eb85868aeb15d410084790c4d07ee0fd8bb482fb1f240be40bb8daa300405d40b98daa300405c472783ba0cb234ac1df0d291c760e98092832307940c8408783be021a18ec1e906391c3642d8b2b103d127e24f81aa825704ac07d46f780fa06f2332c66520b11bb6332905687e3085404fc1d307e2027a104c869041206fc0f381bc8dd305ec28046e186aa16b236fc33b0b92136a36ec3370a12137a36dc9d916e11b5e36885988d8b1fb43f981ac8d7b200440181ac813f027c04946b5932229fc33089b88d632dcc5ba89f30bd51a9e0ee836d06620cb232bc6ef0cbe195a351c6ed0dde06b2350ca17198e287a107cb6b198e2dca106c20d041e06aa34dc27502ca090a2e0c5c104f208fa34cc549093a136a25ac4dd08bd12ce25a84b3035516be0b385ae8d2f142c0b384de8d2727fc7b9468b931606b2344c6f314e119968298b8920a919564c68ab316150216042808d0471194e42a87e10f46207a328c7c7117118f62df82408c672714319463b98c20ac2319c777154d18c62258c77088d18be5e18bf08c570acc62e82ae878730242b783c28c4b1bb4351461b961e3344586453f83f214fc28285630b0d182e448888f0359179e4f785e68c0f2f045f8460193d216645d18155117e04cc0df45f58ec632743b245f3882206fa2f5c88b111206b22f3c9ed035916d64ae89b68b5f137c63684e08b5727d444586f70d4516a617a82b88b4719a442c88228b332e8c45c458f82f613e22c4c0a71a2115ae5498a97182d15a61f883ed035505f6600817c80a32ff4028400b95662ad40d6400980162fec004455180162fe4004454f80162fdc0044007930e001a28cc975000d000e4a180028a2f24f400544f79276002a258c9390015123e3ee8006891b1f4400344898f96001a231c79f00051046374800687d31b8400343e58db6001a1cdc6d7000d0d7e32a800286bb194c001435b8ca2000a000c0030c7a00021abc0090c62002a1a0c0090c5e002a195c0090c56002a194c62500110c9e30d8008864b17d400443238be60022190c5eb00110c6e2478008862f1234004431589120022002c35f00090c461ae8004853b0d5c002425f865600020c7c327000105d61928000829b0c8c00041478642000208ec31b0011033618b800881130c54004408586220022041c0cd00090206042800480fb020c002407781020012039c07d000901a603b800480b301cc002402b80560002014c0050052001a00ac001002a000a009c0010026000a008c0010022000a029cc0b073602240c788f9029a258c58f87e700a62a841ad80591b1219d43348a9d09ae1b94155810507ca17ba02cc217023a02240c788f700a6016436888f9177e2f240a689630fce2a8403480a90dd60a7419486d1018602fc555895b098e259c59a8175028e1f1441d8340828f22e45158a3108a61da40a384e682eb1b4468587c504bd01a602986d10112063c47c88f7023a01a410b87e7154205341f485cb02ea268c06180c1017e2aac4ad84c712ce1e6c6858969107628c42a1417580d2085c044818f11ee23e43688bbf1792053458f82c50b96268c11d816d163a081434d8a07092a05345c585cb00a61b4455082171a9622641a48949146e23543cd8a950f7e05d462783b11bbd0fa603482170112063c47b80590da2053455082c5092a16e44d18d4b11320d243bc807915b632ac30c803087cb0df4387435b93b6275c14e43299716290c599429d882202f4102425f9b3e319a0c7c14d12c6047458f8069042e1f9c0298aa1011210dc0c784b1155a29ac10289db0d9a097c2e58b8f171622bc55f8d4b174e221469788bf1292246c3758a9b152a268c14e8c4f07621e6c59a87bf0c15097e08e808900d2085c3f3814d086e063c55682050d9a276c0e98a6b18122c7c64d8aa1058a) (ReplayFast.packedGroup 6 0x12ac0d544b389661c9a422c6fd1077248c44386b8905712a40fe42c7858e0af460a482799822664410c00b16d520062a9850509c51fce593866b13711fb65548b8316e91f964ec8b8710ee02523e1c9d9174628e23ddc9d90f751f060bf81be8c4b19dc31246bb8cee1aea3ddc00b0ef51e363e087a28ef72e1c43b86368eef19f433f45658aca0f022b6cf9f0ada25fa290c92511f5098629082608d172644345476b8a1605cc3d047639ce6169c73d8e90840324cc10047598d9e222c2cc475793d61b3c29c4373836200341b9804312891d064dd817f0e8206fa2e0c20b0b811d563f2824f8cbe093a303c7e50c0d1d4e28a8ff08e1715c427c47098e161c240d6473f910e18de5d18b768c43012441a45d982c6136a1f9c049037904a6094831c809711741f98712807b012c01e823887ef15a439442a9855218da130c2610eb20fda207c2a9081d08ce2ec82330c423a9a118c2330bb208c2104c2330eae176410442d98466176416c42e98bb208cc17442cd8bb208cc166461d8bb208cc30e8e7c8e5b0aa43a945138552144a277c2a909dd1a0613086808cff098433f456d84c23f8a28ac2611fc911fe2ed856d08fe0c0428a4725824e011c08046f98dea1be400546ef8a622ca430d46bb8dde1ff41274661835a17944ab8a188c4b1bbc3fe86608beb249c3fd88fa81ff03fc61480fc8bcb27944f381ac8bbb3a1c1448e8886a30d4451e45d1979a183a2c5c88717462daa20fcba310890f1617782b4874b08cc2ec82cd0bda107a0ecc16b03b104262e4810883b301342ad81d881070e9439883c5010515fe593877a84c33f7455b8fde810741cc1304035810600d407e440d8ade13e2203c40d080e03e22bec57f0ae22c32275c1ad048a1c1433b824e89971174228441194ee1f0a1adc35b01ae1d8a1fac5710a790c9e26e84db064e1c821a2c6cb0c490b465828aff16d50abe0d4826585ea18aa131c33303fb0d3439341c58da217d20bcc2ed055d059e5d186d114650216042871318110426053878c81cb3ff4807408989961402042c08518121cb42308a8b08ca115c04480e501122e1c2e5845708ca0214604872d058a0ad417886c10e422c9c3f382b10212177412582650ba2033431385410b8e111c27f8a9d10aa0d44519881f0f9e1b34331800b035a1f042fd410988ae11940428c090e5a0b1415a82f10d821c8413387a081cb0b1415a860f0fce0bc415886c10e4203942be8b870b960b140b385dd0496099412084ff10020d440844167964e1e8428187c902f2098c1a6835101261dac0d58353036210545a48b4b161503965c185cb164e0b143f382b10fda186c1bc8531088e13842718a9d100225941a989c1082a28e40a980e482130d4c20a40e58d8e06fa044c0850e5a0224415409597461e92044c5dd0bae1e92043cfed1ff902162308a8b181202145c38b83058a172c396860f05620ad43f388270f76111c22e8b8717060b142e580cd011a2e8c044837506f60de4230846508ae021c05980af012a023405785c6812b1c8427f834b164e0ea42ef85e503720d1419e84e309ba071402b81b2810f2e8c043835102661b441fa4085981210440ef846115161d54396863f0fce0b441588ba30f4a0394223873f166a2cdc2be883b0b160214275834b06a21fcc02b8767021211845458755012a1b5445f8a37118e16040fe409583be1c94545845d03361d9c38e80950d7606f450c81670fa104260498169013620840de40858c7e1f9c5d187a50b160b4415a80b303be021431f8ba30f4a173423087e705a20ad40598a8b1746119422b87770e4207a436888bf0212233454a81fd182d021604286d50b321f2427f845f01422082042c1df08ca115c04987770ece117c39081630142021241dc72d10572e8c3c587a4904f077c400823b0fe62096050845e900305b40b583b98cd22164153433d92ca2ff419e43a996aa2d4458540cd8baa090404d80570ecd02263e4806311721d9c36a8092810f0b142328457100215e41dc83a90ffe13f4284850b0e4203340448799037a023404380ef0ba91eee54e87ba904300ec2ea477788c213fc3e4876b8e821daa168c2d105961dda0fecbb7164607f2400c4f90fff1f2436b473f88c21f9c39f876a8fef38e44348e3a81cb2a7423d86d11472290c0724411951611740998ba308211fd604d85d488230d4c510895d037e1b2420888be8fe7138426e8b290f851fb65a48b4b164e2c523eec2f505651f3e55987ce882310441f48a1c8faf05ac27047d192ca137208dca21023628623e7c9570c191f2e17282f90e411cb6604872d17461c4c2308a8b042e084c10a87a50ece111c54e847b0da2038451c873d140226fa396cc0904162e8c10982150ece111c54e86d102661cb23e1c96501d51eee0998ba30da21cb23dac2cb032a0aca3d7c6c91472104445f47ad92c62b623d1c7a30bf504ce5d186d10dae04cc45f47a596e233445b7479f92ba27040c28a208f2b17ec0d647918d9e06b2157c1a9055d1df658d8b25182d1dee3628b0a8e4b19a459388590e4904265198a39148604243f380e50ef602cc17782e5117230543e483510b8e141427f477b856a09a416887778cd22c9c42c881c81cb19d407287648213183c16882cb0cd22c9c3b5810901c2207417a87e9055d041623d844681c3)) (q (ReplayFast.packedGroup 6 0x5b440f43db88860f6c560448f891e322c3ad4141920e050210dc21b0235163e368858e8bf30b742fc440b970e102a2c7ca350b1e2522457c905115d214e4438852932306a429e45db80c20f020a0ca870bb504ee09d81410379242601880a48bf3244c48445db97762df42fc454d932215322baca8915750bfe2ed82ff0ae92b2e5d1888713b22f445b8870715321b443e189fb158e29c2564c28304712b1e5e68afd0b1527263a780eb0aaa1efc4e44ac5910e2e8c49087c913b22a740b388b709fd163e45b858e81cb3fe41d580e49587274460b40518cde014210ec21d01252afe0508100957b0de40824281850208f2385ca35124222dc38546798cf21aa24f1c48d091e22ea10dccc513c608d4345854c834b13cc2f68c2a82ef069410d817717c92aee3358b27167a26e239fcaa90e7d2ae65e68ab3156a294a4cdc8ad13352ac636888be91971d744654aaf9eb61d224d6c9631359080e3c185dd040527f64fe8100955b115c23a844c844b08940f18aa295570bf415686251b1d2a36498826890cf0d4c43385808dfb248c3fd86fc92071d7432346fd92061bf21d3c04d074d046e08d88ff14412586176896094b3067c52746b38d662a324d2cdb90efe36da430c6250359217e42f8861182d1c764d2871c93cb0b2c0ca8a5893373d1464048cd809a118407c423f8b7a029c11f47639cbe399c29687628bef2e942fb46f58dea2332278ce871d1213c44cd469d80ca31ba101c2031c7118de5e588970c6d0d1606080b70689192e482869c8c2f030c444861686e700440078372851f0a3c3254749972a1d22467cb951f011f865e688ce89d7289427546af84161aba3c6c7e10f19098e24b82628f9f27943e74a538d7a2cf458649bf843a026c11d42958ce60a524a1cdb91b6e294c3a647279f423e1c7c840b1868e1c9a04bc0b1012d14960ca8942856f1494804423384660ada4dbc9bf197e26da553c37518112a5e2e58c3a92c30b0c4b04a8f88ba15a43894a8d948a287a542cbb716fa2dd2344cbcb131e2a643444a838cea1d9253dc6cd0769299e22f87a093af1fec4eb4a5d8b4e3a421d3c461074d296617a82ba94af01342ad846110920e9a529c1e70efd1a9e4359000894312843534a5185ca28ee3ae82ba946305ac2ac85c509b528ae2df850709b91d8e3b1841b1d21289e55985eb0d56002a50bc00b048a17a228dd0090a36402a453c8a705f91fde3fb8940912b2aa444a4203840638ea4ffcf57175127f6337804d1371269612482428a4b149480546ed9e9a3d3c33e89cd182d103e20786ed175506465c181908ec739a473987631cf626924fbcf8d0ad927ce5c18b76812f025c38e45278b8a305213cc20b0b7e09e431345258a4a149c0de46678cce26ea412c835008e209407f48e792c62e0c08d468f8ce6239a2ecc5b90bb11a36346868e9097329442549ef8016083a1a2c5eb068927b65bd87a48d3b221c34e45fb8f8e17ea4f5c56f1811233644288cc93af2f5c49188fa938b389c4e249cf8432221c16182b0919b1b3c46649c585b227124e4c43d0359020e2778082938b17b45d745f7953617da355c6ab068906464b18a1881db2a6453840db81b603b4425417382e606424e0c67b109526ce0b5895293630b8c15947318e622eaa4a9c5cb1706136a453cd7b12a50e965ad8d7b074908ce6bd8b5b04651d265b18748846335ec118420996c62d6c6bd88a704110b666bd82d885d335ec5ad82e8859b35ec166461d96b635ec30e49af8b9616e45b649ad82d616e426d46fd97ae1bf447d408396fe144c04149a59d26397c311499f96421fc4585499b850230524cbc7c9108d26564478ab51135262e0b1851c82df2c7c5548b0a82b305bc0ac8602930f05ac28e49818f922e9c3d044e3953a111a26fc4e31896137a4bfc4430ba925ee05085d48f131d4c80047879b7236dc3c48787182d25d627389c08faf15243eb48f791ee3a722cbc1270b2d258610582b892a31fec493884a8b2f011c2cb463793d218da4a1c2c314a524f65e889e916d514762e4823a8a37146c28e81bc92772ca45618ab709b524e6522839b147122060bf87b28ae72144427867b0ae60ef242dc85710b615aa13ac2750481185e05e80010fc21eac3e386168e171f24385487f90fe22040d64937981215ec03583bc92670b1454f458f8af6163a13bc2770142269a44dc9f116d51e565548bcb1135185e30b8794923f029c16b823b1227316c11c490b94ee2702479c6d1129123be49889250c55163e2eb858e91cf264414a48e5981201ac23d83bc919f2aa43058b76919b1aac29c40a5837a110c0528a56919706a415d48c9859618ee31d82b2918f11ec3b38630917b0b0c3ae82b08d3b2f3449286f10d3922d65e686bd124a22be37888fa914b029c11d46798cf20ef244dc9e11129226674382851d11225e4cb89990bd522565c188729107026c43e487594ee2784538487396da32dc5ba46818dfe1c0c005467d9e9a27447a745158cfa1452187c30f0a2919fe187867e8a2b1454340486b8a2a3fca434c2c50eba0ad2357c2c503521aba131c37507da098a3bdc9d90ef5080659b820083b30b5c0ec47cf931a1f3a374c5d70dd120ae22e858886ef0ddc415462593261892303c6770c0d16ae35586cf0b55218e092858890a72e8c5b844ab8952) (ReplayFast.packedGroup 6 0x81c70a81a4919720740b68b2909b522f633b89270dc9197659e865c915f086404a451d814e14723d4c1ad0f5217ea430c461134120f654c85428d57026c483469b91161aaa330c2d70d350d164478927115d0b765d185eb16d5071e1bc846c821b049c02f812281271a2404940f587ae03fa049c0f51c2a241441e8c0901ea241470a82dd185e071c1ba88690eba22f44af8111021a072c04d80930856040a0e3cc0901ea385448289110e6611ec16e846d0c622a440e38c0901ea0864105810513e21aac70a8c2f12521d740ee86d70f8e21820e3c54b056a071c31280f70b960d1436881d10cc120f66d182070c723514397871b032a258449489cf107a1b921a2c9e7068920e63ae809290172e8c55846bb85ea232a2f9c1ab03a6026c00589af122903d612d82dd10161aec2f981a5040e368c12d80f51811202e482860f1a8903d623d8213042a1d743b3844b01ea277c6a2476f832a16a235dc1a5040e368c12d86bb154d1cee5ce89ec8e6f302423d88388d7717b46158c091c5e11ec41c8e268be706942f982071b4624141e245f38e6e1ccc2f9873b0016266435d473b960a2f2c12d89e90e7638bc6158e3b0ede1ccc2f98a25112e201649487c70dad1dbe405880516151cee38d872f0e76389c4948a990da229c43b78897107b20f436b4b098b962872582c1a5040e368c12d8905055e3512161c2c3186927164e2862295d734140de449986f630220aec49902b927560cf89ce85c30b841788c148dd32f34374499f93aa2882461c357060913ae05f892909d62a6457546bd92521b44461416f8d7a2cf40b741f5979a267a0f8c88716e5018603081f503e120e6604834d126d1cfe5e6873e8bb7302418c857b0bb620e249ac5cb007d248659e8b0a91c312e425e823a84eb05a413a489b8fe222ba0aec15d11c10fd62a383f48dbf2ad400585e70dbd1dce1fc889a865f221c49040b1865e02c21f1cc09037a0f8c1a5845a8bf71dcc2fd45638ac614144ac43e591820f9445c48c391862d7c45d40c581a6031406885cb0b9224d44ec4aff81b62a0a203c407004618ea57cc45d0f4d213642c86731099179602189de8a7302a42f285388a43221c29042b39262248c1594a51814e2a92051c45d014516be2d78a5086df0dbc4c84a3b858628ea576c5eb17462522575c6d106b52b9e1bc8d0e8fdf1fbc3544ac58efe05224f9c9d9155227ca52ec49514a306f422f8ac490371f240bd88b88c27184c40d49ad92ca26b250dcbcd00161dd2051c343014606f2084c2d70211275e44389d693bb0314068835313b2286a45ac0d301a226923ebc5b9042e189a210ca47084106ce3f481b28bbf2e8c2ef43ff93ba0ffa2afcb290abd1c7623087d6868f0d1c604422184421c7215ec2bd14a1187644388b485d30ba430e49df8022277a4fac9d518991bf61bc8a5c891f12342474177897e05da1a4c6f106910d9643886fc865b0d9419645f393ea17ca0a0cb31028117de49785f68deb276c37a4ad58e02002a565cb270fce186a564ca2d162129260188bee83e7292454a81f28107403c8238082958f1af40d68b3d14d61aa2562c339187520263e385fb1012213a0a9c51902a626f20e8c88912620bbc3e38598839f07440e780f891970b144654667837e1164333421184222b04120499f9552267a259c4b303550cb61a6832c8beb2f342fa48a5858a16f410b88a4954b085c2de807a8be7222c40b458f981215bc1a683bc81f7163c0de40498092049c07d4347954a0f0402f8065037a0d1c0d543d582aa17ca07fc3d51581028e05180fe813b027407f44d185ae110c268816504791a660b5869893bf224c4ef4ac386fa263c3184a7f88be05ce0de844302e529761be816e939316fc564461d855a18e47178c2b1cd2187452e82fc92132c8458547df924a04ca3ebca8b08ba046a3ddc28b11811d8e249845f0fad1c2e1ef85fc8dd3221c5b5468994fe27a434446b9842a18fa314c2190c7d187e1f7889a878b0b1410583c485fb0ab431c8e2f18560bf45d787631cbe08ce30f8233170a18a234fc87d0be119e6334886e8b2b22644a140ef86f203ba2c7c45f0696140a2a2c16d02d6207a231c9cd158510767b9845d0b92029c66489088693249c35c40ef8d5e124c1a4857713221fc4594854701de2f344ec8887124a15dc56581330da2214c5d186d7158e162c66c8463156618c42f789c91422280436f8415001622dc33c42ff85fe13c21a4c8f501de2f3434083259746083a17fc3d5121903be077888681db27540764281883a10620bbc4c3064a08f2079c169050a08e2077cc9b01de2f3434f849b01de15dc0d4853d02ee0b1410b8b1701e60d543ef89550dd224944a582e305ee1edc2e6859481e7126c55e84470f162a744ec8ba7124a163a077cbcd01de1bfc38187ba81df0a040d48577093614f42dc8c9f02ee0d5403387df0bfe0bfc54e844b077a03cc077834b0b3e164c4aa807b09a2165217fc5b9162e15dc24d81a90a7a151435f859f0b261c2c17f8ac106921ba22cac5010ffd0d26261823c8503111c23c8a9d03522c5c2dc8c9f0aee126c29e82810422165438542818f161ee42e68ac50f6e1b44261828106911c2e5d186d10e1529560508a548c2b028430a4acf924a221c4574acd8c162db2483c2d71199236e46d81be8eb7))))) (q (q (q (ReplayFast.packedGroup 6 0x1dac07d427d84fa305241ec00515d51c7e41e88050fb519ce42c884d0ce6212a068c0d501a2032c494871e91b7287c46d887896970b645584ad39b463612557c45f0fa118ee43e863a81071cb40414a8d9826028e3b880a294f3304c46bc7710c5921ae2f68c94846b25e411a81ac83f7235c0fd4771964623ec23747538b4a1d0a336c74303a9148e3bb866c83ab1ddc50282e68107148c1d58082839707540e582b08d8f1dc4363474b8b4a1d2a02ac75310d6148c02a42e78f121cc42a78dd905cd24fe396886b11a7153c164893f07ed19b63a18683140a153c3c48dd911a5103e7d48a051f0e29e2154c66d00ab015415482c9081e0eac807415992be056253cc7891f1a37642b682a9010e0b24807840e8e3f1c7c0df891f8f8a2312467c2a9081e0b22328cf870ca1080e72f8203123d19f66d480d30cf91286008801509410fd600683f483ef18e40fb8900919735046ae88ce80ab405453c405180aa0142336cfef1ff9148e7f68522881f406c207454fa036153a154d01b05511946328866c8cb32abc32c48af8ca219623a5c6510e951d2661e874890df30f47be47d18b962b4c3e8475590de232a101c755040509965e682648fd7248c5464551915e2712100ca9b040100262a880088eab08c43f5417b96f22e6c5bb406182f615ec030424f8df6093a239c6730ea911561b3845508e52a5e5c388770db508c6118890091b7259454b41839552060a33ecf4d1e9e19f4004842d11b6305a5a4c9d9170632aa417c82f19d516ee5c185ba968b054c0df428396460a0a322cff907561a0c0724183979634aa0a9c18302a6105202dc05b03790f261e4864496831fe44db4b3b9c2a397c6b88623055e368a151ce150bda0a8a163ce150bda31e2052c3dd12e202941638274814b25c459180a48c1b0de4407460394021832141c8fb0506262228fc1630426180a188c55309b61384188851f03792ce60d689790f8e342a212c66b084920464f48ba310212cc62a38b12912f225c413491f9cbe38541568e67059a397c2f6891e89f713ec63f84f894ff143c53f48cb91962b92548c47b0c611b1e36383b488e711cc225480591122012459ce5f0d1a2c8c47d8d8708de22ca42bc7e7121e215c6754a2f990228bc59188fb08de2c1a161c75d058522ce4bb88b28677172419d489b8ff62c6459a8ca2868b249c5e6889b11220d143128a9093df1a6c4f74235846a1b0a596c1b10c5514460d7851082e705a42858172963b17ac04a40e59fd20eac07249b180160b72041d01301051d4e7f787528407080c2f68b1c814b082c1ee88fb058e0292484c3ef0325080e7398e7b160e080c48f49018c72351236dcba30db5144e48087e481071cc404144ef95522422072cfed2026039428984ef11a518d680d863492df1bec4b7420197420802160c2c113612cae3ed89f485cf0fdc1734b25985a323253ac6071b1d260e54c8a7487e720d44c183f283ef07dc15649019a3624024ddcab7092a162a0fbc1f71a6508c66b081f7046118d6343863491a70fdc164486b87561cc2396cfed0e5918d62a79013059218d41fb468590d61a123a9c86b20051cc63a986848e5b1d4c80146459f263e8a321cd630c89190632086448bf71904321454fa08e1cb2289d0470a250fde8238730830b28fc0c243f580260fda07fc00107e903d607a80fe801300242a789cd11a610b422c44eb816e02f427544f38002030c2fd43a5874a0ab42794571858a25821b7c4930ae20dba480c7f112022f344f6877a846308c46154405880a1d2a25ec66f137512be0338d0886df151c1b740a3956218b200cc021003e00640514159895e0562044c4bd01112c8e01480211b0d034e06980d5154523ee00c801b1b0d0c36064830c86bf0d7c1ae88fa963b31046cc48cf9c5e233a58dcf2518e927fe4ff8748962b27642054b0d8fe22c9c5e68b0c9627117c5124a4d93b22dda09acae3026919e65978a4d0f6619e40df4b0f824a2afa189c55d020224e4337876c85330c4c14c452d9e5a14b239ac0a90e6a24e2582c7190c552be654c87071b112b165448190956317b460d4a91967a286a1b5c36b03552a066168b3e8e6f302400b80150ece1cda293c5bf0a4d289624984de93cf363c73d8e67055b0ab46158b97150234da1b8c3711b4925860538af8923f31045de476f84b6357470a8da305ae1dba467cc2b03ee3582457cc1b03ee188a456c19512c121fe2e4891e881b12a41a6840c90cf15bc4ac47ad965e1eb20c2ca4310be219a0c1c183030a26f207fc0ff07be110a1edcc2d1a9103fe07f83da8c7b3054560863c86830d5c1a08ac48fd717b460e42319aba08c23a4cf5d119d19467ae87488a5b22b47a343a5874a14b2311c3a50c4513ce1d28e68855b0ab42794639855a18e229cc87f0ca10fd605b8538868b1fac1a242e989260fd2119c2e9046521165e8884490c3085c45745e586ce21821b5c36b0bc91a6e4f3869a882729044b3841293db2f34340852093bf1f9c4e7cb2713332f2c4c78b0a8f53192c6c745e78bce162a328c00b0f5116c64918650848316c4145824092732a2c07e45d99272287a251c4a30bb1246600a800d18462b72259c0a7123111364b284b287d3119c52f844c87370e6c1f488be9223008400c82c508860284482c20b0ba9081e3d98822834b) (q (ReplayFast.packedGroup 6 0xfe41fd83ef07fa01140568439088202441c4893105ca0be4073815b00320b140488389015a110421c804508c200dc26740e780320b1405684410872011423080370869024605684410872011423083f907f600dc00c82c501ce0efc07380ad006e110421c80450fd2006410b82c51642302404880ad07f20fec01b8c0912be2c8415280450861039e05683f907f600dc152804512be0fbc1fe8019057d011601b83f907f61fa443e80451b5a2e0c0568aa9179618dc277404598660fe41fd80371126039c050803702bd00e64b289630b7226d40b184b4806f085c01b83fb001e12b42f88a4f17462f943e4832e806f0fec3a2803906aa00644a585f112620fec1fc8217058a00dc5938c0908f601942f78945072e19bc387876d137205fc2dc89d307b2259424a8ced1746011201cc94b1262293c1aa83f907f61b4417c8217174630241be80390392006436c41778032085c165837d02ee06740cd8355181208440bb819d03360d546048019042e0b2c5c1898f12c634fc41b8c44842316e45a18c4502d62b7416f878b015202844af80af0162263c58b8d3f088e2a7423c879d0dc6077c188827d037905de604837d0032293c4a582170fd60b2c0bb81df0456006410b82cb13262634622846108ca115c5458019149e252c10b87eb059602a405085b9048208442f18b82842319d40ef816b06222f3430580d1149a280415586e514d6201417882108483077c336422b8482293c10b87eb0fce264c4c6822b11ea23e44f9422b84562bcc30589f2848316e45a18c4502d60b7c04680a10622326c4c9898d162e112c23c8ac1182a182c120880a82ef0df400c894b042e1fac1a9817706a610541be84530a32006410b82cb1516287c0548c4488a7114c536844b153a32ba229c019042e0b2c6228353082a14641be80a9143e296c2258a9d023d05de0df879d153a298458b844b1516119435680a9143e21e42dc8453135a236c2a98c47047a05dc1708b5912d51ab600c82170d0f0b2c622466d943e114c4d6895511b518c630581bd17de05a411e8ba312460a1445f86cf1671187e42c8ada83e32e8c0f843d79252006416280a702d2172428e82390432082c1eb45899e72357412c8d410b0a2e646168d490b661ab2199c6d101c2037439e86750d2a07142c4404b9746221c49183330032117405382c5179a172403d820b04260854389804b118e2a3c3b3861f039218c455986810da22a74576426f84de13fa199c019110e0b145d185c90cda2adc5548ab3156a33b438480a702d2147419989d7047217e43ae828503921e444b4466d858a029c5d18887154a24f21ebc28510150bfe17f83d71219196640b800a8c873414319ca2d159517ce53b844e8b6f1a9c34388d28b5f1be441d45ad80321d742f944b38032084c25945a79b46397c64a8b0705b2165611385948b2f084c4c54513979a18ca287c2ad0e22006472f44c98c86227c2d38e5f04b1120e65c88f10ded10ce54f8b30881724c449182b4877716e448c429798320a5a1d9c50f11d90c0679c8228852f27fc5f98748852b196441988ae845719d406d86e484470c042414159916219b2094c2e50251034634086de813b22c4640884a80830d4c0df887903ce0d0c39a401981a2027443883b30fca00643ec8c09008230bc1aa83b70ffd01060ac80d10a261fec1118d9b0fca006428980d1076630243ec83fb0866132428986750fca00640688c9b0da21f643fd8c0907660102111c7e500320fbc068809d0dce0ff411184670815088e0ac8b870fca0064068809d0dce0fbc1a986d110f621c41fe87d907660a5a0acc7e500320fbc0688c9b013a1b9c1d983fd18120b2c230804d06ce317c35b844b153a08ac1a98879170d02761d982cb0fca00641fc83fb12be088c15d82f117720fbc3ec851301a21fec60485d719360b7c24a8293043e2c5c3e987210cf61e843e48847108228b44ac83bb0bde366c42a8b148033302404e815901a21b9c00c8d3f179a1dec58a8ab3156a0d94223837d05290d9654e847b0da225ca0acc1930fc902760688c9a8033006460487e518c627a200ccc0904c61f9424a83b319ea16dc16f887701a2318c1b2845d0596259c38a85ad03062e9c2e985cd0dce10ec00c85970b5e29742a988ed013a05643b349678fca21dc6048c6308ba1f6406884cb13422a7457c86e717461c1c08f487793561f923ecc92301a1167e1ad8a0a81a303443f283b30596167c6048b870fb2318c5a684950fca085c3f283b30596167c43b89d90a261f9c3f5808506fa18bc2238a9d0da219d43b280db15e62bbc3bd47d997961dec5598723956a2caa356c2290a4514e64c48538852b2acc3fd8681052a2fd229ccf391ff22cfc29c45af8b2e00642db85ae8b3f167c63e45399902148e4588522876703445ad8b270fb20d4c1d98c0913b22c545c3846719761ab45f3872317462c9c36884150f861efc4b38a9d0a72112c4c9866306ce26f21d9c513178e0ecc5adcc0916b6318c3f24b5b93d21f9459389ab174634a43918dcf10ed1e061a987810b011ebe5818afd05b918d67fc8fe907561e2431a40d1974621dc36880d08c031ebc3004b4d9afe34fc58a4aeb8ad233e22c4c77f0b1121364588c7510971ddc3a18a050ca33fe41d582e683ab27fc328875303a90dce03283728ed7) (ReplayFast.packedGroup 6 0x360c0d781b10fd20d5463486d106d2216401b818c812f302404b803700f2062a04bc019042e045c0c48c09012e192c52c4097806e01e41bc86d1012e126c4ec82170f162e9c08b8aa101c61bcc54c8c5719ca1cac09a894e81c700dc1bc8097093600644ec82170f162e9c08b85b90e26111c07b8a9d0cd605b43ce8155040d025e38d872f076a315c27140799a3603bc604406d8ece0412022ca771a7d010623282ce806f00dc6044039951224e201bc019042e0b1402080a1188a00dc2dc803f02da025c0928911136a179423d8767088e00e423d80370032085c0208097058a26d43b3845108ae111c2f285b90142269c143879909361e2c2e9856f0f6e14f4593898f00da21f201cc0390c5e1fc4593839517ae2c2c651831316aa2acc07d4041806e010460483791342115c10b849b08f601e41c482e5149e1fa43c582db008a079442a87c50ade07b404c83c1037a0f7c6c94045806e30242f2804106f226845458019042e126c57389d9157a01e41c482f905ca293c0d881af008a2e8c550878b0b720b140718a450d92107c0e88361116e29840cc8b5902bd0666522896b0736175450f809b0899038e0208019093600dc10b807918122af42f2837915ce268422b8a8b13b211ec1c482f905ca2e8c3c585b9058a06642e68cb30f6e2c9c4c78bcb13e628944b284110fe6038a0ccc21709361e2c5ac888b11121a2c0afc4571516126c2e68cb30f6e2c9c10d896512c6137a03cc0370032085c020849b008a221c5d18aa10b720b1403c8b5702be25ac3f18c09157a179423d8ae706f2268442285ef170605fc07181df19ea15bc22f8b2719c22e040b688a311d21374514868f199618c20bfc7c511b22302071c6e3037e02a40f3807b01c606f4080805f00660e5a0afc0370032085c020807916aa2d5c02285b9058a08fc3eb85d51062150404d81631812221c27980a9157a04a41dc8a7715be0d4c0df84170d421c244b2823503920ddc0d54129910e1f7a03cc0370032085c0208045110e2e8c55085b9058a04a43f1815f008201e45738c0880f3011401b8019042e01045d1888712d604a43f18aa10b720b144ec814118122af45e880790196033c334817f033219a442c8ba3110e27645e88b770fc6126c2dc896514061d5447487570d1e002a0ccc92d047605b46c685a30e1a2b8c47e892b0b0105fe334885910f202a411d816d054d01e653b896b00f2267c4ae879b191206fa0afc23f0baa150405489d9028221e45228a43147e29043d98ae511fa302455e815f06a61f7a0afc7e30cd233843868cdf15c615ac2c34129806e006410b804109360b142a48c45135a27644968109957a3022020c0370c5e01140208bcd0fe22c9c58681f50eea0ea432a80cd181203ee23d8019006e2ad45b3862f179a221c10b84950f16174c5d185b9058a050407d8129006e18bc07d801915422c9c3f885b902da058c0b58ce102122cdc59a8b2714ee1c243cf8c0312362a4c4a68c1710f20e6c0df848f03f504260828d3f0ece1e7c04d821d0212269a094c23b015221e44a681e912360fa43848837155a1c4c4b2832682131b543cd88be81f72c9c00c8217058a2294084823f0ae2318c0b6896b054e29dc44040cd8bca3022020c019042e346c3f3838905ca24c45278045006e12543c585cd174616e4162862f019a003400983bb013608744df81b3134e01ec36a816d036e2c9c5658ce105220ea403a8c09051a25ac2cc85e513b21e6c41480410ae20a9a066c037008a30242f280398032085c3f380370b72125460489d90c5e0e244988b2700ea02145658a2d07520b94527878b0b9a174c5d182c500da03ec01380cd0ece173c05480a7125a29dc01c81df1a9a0c7a07dcc09006e1f9c593810517962664073c6550e4501d65b28b69091501b6604847b06ea0d340fe810514e60f1c4b283e1121501160c98037981211ec01b83f907f6257c3f488930032085c1628aa100da166c2c9858d008a2c9c3f481df10b233840b68541007e01d2022c045078a0bbc13b822301aa017c0868c9b04da09543d080cd08960e5c6598081025101161fc83fb006e224c4af87e9008a302423d8019154201b45d1858d01ce21f459383ef07fa085c16280fb164e1fa44498019058a0df468f85ef02be26344c985eb129e1f1457787590f462cf20afc1bf0dc6079c4ae80a901c606642e740fb8c360ea402081bf0f6625041d580fb08f617bc0668d4c81f703ec42b8be3122e25343998a1c81f72a843e287590f7a19ec1f78b270c363fe451685a51f0e3dcc79c8f251ce6056c59f8c810e86397c713829f1c2a096c2f68d330b0a22745d6864f11621c445d1858d0b26166c604847b07fa363c6b88c590c0a304c1e7830f0d0603ec217842b077a103c45b8fe90c2e33bc4ad40fb83ca022c07d81271a9a20d42a0866f054d03565f7876b03ce28b44a781be80eb117c3d087c900ea213c51680fa80830354520895d0f3e2ccc03d804082b7397c7138e1504b617b46998711053e161461682d31d3a1ea46b840e780320f2a036cba307f20fec01b887d01ce0fbc3648a450032224c5508b270fd20ff410b82c5147201b45168761108e1f1c59e8c9316a22d5458840e780320fe41fd803710fa085c1628acb145a01b45d14045892a0112048c849070e0e142514045806e))) (q (q (ReplayFast.packedGroup 6 0x54458540879a4e04c424488e315c901d6176800709a5014624a8019074500d65938ac7035a2cf433880d71689001e03a80190b7200d402882170fce0e2449882c5006e0eb400389d90cd632fc544837d0fce2b7c1c8871b0e5e04640438c99149603c407b85d502da1e6c12e885518cd021e65f86c714f61b8c3298b3c80eb006400382c5042e00bc3f38035075a01444ec8a8915be16e442b8391122e01d2003c019000e0e7203acb2715960ea44a6887880ab0234124803b01760c341824007806a014400c82170fce0e2449882c5164201541858075000e04ba03ac02f030600d400c84b680ab2c8401a82170fce0e244988a4f006e0d6201fc9d90b7500d602a803507f6006410b8a4f058a16e401f846115ae11a401f803507f60fe452782c5011e006410b82c50b7208ec1c4808d042e16e401f8db100aa00d41fc83fb07fa01440178d1b0fce24c4527859b0b262e0c554807505e2091c0c18087181228b428084550e4101d6054802f00aa2aa45c18035007e16e41fc821707f6321c59083fd00a2346c3f383891262293c4b1819110f2021c4ee8a87135229044a680750cf212c4405403f80aa0eac00c85b900a23dcc01a8f870b4a3a7472f80371b46357412c8d1b1a8216146168b9907f2085c1fd8c871c2a16cc32688b10bda0ff46c7802f0fce0e244988e27149e0b14792896318ea14cc3a183cf1f1a0c3c0d08fa90ada1a142c98b83155208046048f391ff21a9c1548261010e28b459a8ba30da202247398091007e258c0b682370f5a278c252403f847600fc0548097106e27745218a3f150e30e44a387870411024601b8da30032397c68d803507f2085c1fd8c87071201542c9802f12621f9c1fe85b9058a01440d08a4f17062aa40438a2d1d3a389c6c78e150bda3c9479c8f731f0e3ea42d285b31aba09646a08585185a31d43a18533079e0eac5cc864d11620c3c7c6856d0d0a3fe435382a904c21a440448e7307ce3a1c418862d02d222ca044c019049a099c0448830810f258c00c82c518d2021c1a980970949021e3d888550f5a12342134055805e1f9c02b8019042e16e401a859b1f52015403f82c515ae36c42308fe900a23dcc7c385a51d3a397c01b8da31aba096468d8d410b0a30b45cc83f907f6321c70a85b30c9a22c43bb8e270bda0ff46c7802f0122302479c844b0c120c641148a9d0e863fe41d58683081e04dc29586d102ce36dc3a687c3116e04e419b808680af2f2c02b4087948e0d8a03ccfe91ff20eac20740559fd201447b980351f0e169474e80191cbe00dc6d18d5d04b2346c6a08585185a2e641fc821707f6321c70a85b30c9a22c43bb85930b3616e471385ed1b1e00bc3f3838912620b147928c7518123ce43a18605140a01e44888d531b0e304c7c6856d00aa0984348868d0a5636e46db88b502861e1406a40799e4a006468d8e5f006e368c74e83f9042e0fec6438e150b663ce430280511ee6357412c8d410b0a30b463a8fe9173219347138c851ce6021c60980a30a5d00d601a8f25000e006410b84950f160e247f480cb0fae02bc0468a4f0b7201e416f816b0166073426d8c09028e02d4690408780a23dcc01783ab1f0e169445887430eee28143988f8d0ada1cb46ec88cf201e3fe404340cb80323a7472f80371b46357412c8d1b1a8216146168b991ace01447b9802f0fce389c70a8b270b66321479c852d18ea18143a580cb1796273c07340cb805e006479c8c0900a23dcc74e8e5f1f521ddc7fc83ab03261a0c7398f870b4a1d0c50287891bb2233c80780870ada3e34064cc13014604da03cc01915ba257a003c963005e2c7c0288019042e1f9c1c482c513b2060c5c18aa918121c4c69f861911ce20dc2ea800712c62e0c00c89d9005e060c10b8c091a7e20dc34340078b72238411d878b02da092c6708ad9000e1e6c0df87c50d7900d601a8461089200bc5e587e700af273c4068ad513e900d603c8461005e346c52782c5006e009c1b6807b006a00645278057106100d64248371036608740dd8035019202ea03dc04d0e72257a03cc461003200dc1628217005e01e4619844901521f9c593898f101a27644e780750cb101e62dc8ad7071202342308d1b149e08ec03d803101fa341c483886502da015c0de81b303ce06ec0db814b05220a9c42a88590efe0d043cd8149051a0c541b8845080a300641c48d1b149e00bc10b82c5006e0fbc2de88a508ba08fc0538a5100ae023403c882b01f200c44be8023038606f40d981e7037606dc0a5805105220cd420c828106360a740a484a10f0a33fc3cd821d04920a3203cc68918c63022017c01905b6126c2dc8c0906f201e45508217058a00dc4ec80cb06a6041452786bf0ade203c64d8a7d162e00bc00c83ea805f2e8c017410580f2032c1a989d90989032e00c8c0901962a8410b82c5022e041400c8c09093616e45508217058a038c1fc83fb10fa061c07d4105949e06bc0d88da5100a04cc3e286bd0f7a222c46c8677035a17540ee888281f7221c09940e38b721e2c3dc8ba7110e349a065c0ef1a35025e5998b8280f301e43f380370cea2a8407184710742216455080370cea0d3c07d8851012e032c0678c6901c613a207dc0e30cea00dc2a140e387422a7409f8aa118d2038c15284a715c62a7401b839281c72a8410b83891296) (ReplayFast.packedGroup 6 0x19920afc717143105467c381498b4a27da0a0ca2d0bd104ae23083f2824f2e0c5e68aa914990326593855480f32e8c2e1830880ab2b042ea404995321c7c5d185eb125219d403c4033953201e2018c0191222117a001c0c911ea00641628003014e032410c85d50c8e06c415a863f181206bc2b4837904c62bac265887d08f201541f840038192086432380071112000c3ed81dd10fa026c3798705058a0ad4498863f0fd200645348a6f14ca2e8c1d0841302ce20443ce86d1181222dc0a887b306f21ac445085cb15c608ec0b6881f04d6341c3e284290ae5000e01880070192086432387e9058a0ad400c8a6914da29bc52f8a650742000c0648219058a0ad4498863f0c8e1fa41ae87bd0df6053c0038a6914de297c249803308c2049c49980490866172c4b2887314422bc40ab40338192086432385310a6a14ec24986fb058a0ad417c82e5029e06bc16d8a5f164e15344b284df0a1632cc3908139011611d4095838b162600cc1a340038bd6077443e809b0baa057c2098ba3126208642e58b53029208ec001816d1a9a05045938ce082bf21cc0a8816682af19cc1a9414f800e1e52018c0c904321c1c018842f0c8e06c43828157058a0ad41788019078a05e40a7809b107201542ea403181921c1c3798c090e0a00c404d814f02af07742f5403180320b1410c80311aaa25fa064c0c91745053e162863a824f049c310414b8c0a02320a4c603147903260038a6914de2dac55a8ab30fb501260248d0d0191051e0b5887e82830d4c2ec81be827f2aa42c5407d806601f408141359c4e096c6998c951a6e29d2098ca1713262b2a097ce271555048624288870b61046654e81178da20d4c3e14113979a191a071c01901c62dd42e58914820b038c49a8b7481f7175411c85cb04322dc207cc5d5047203de2e5886081cf3fa4396864481c7086419240d588ea1242065c57b1a7903262a3838c816b2e8c05a40bb858a16a205ac5eb16e102be0458b0f08ce12f204bc7c5085a22ea048c7e90fc60ac2046ce5f0191021e6078b070b2a188a03fc00d002a240a03cc9e90da2180203acda311961c446ae82590b0a32f4169889912860172028cc7500a2320202ecda3169501463b88c58807f02f42cf40358da225cc4bc89c6805f264c4034007800e2f3401a802f155100de4a68185114100be003802f006a1f9c64d8c0918c636d459a8b37163e372c604843713b22e0c0a0860b0fc205ec01b8a6b123621b4273803e806f2e0c3d586a50f5a12542868980806b001c0178051179a00d44478b691b6500d600c802f000e00d448885b91aa6014424a89d9174630245e685d703261fc45938655040a076c55a878d06aa2b2401b876b1e4a077c02e84d706320d4c1a88252806f0eac7fc8fe9000e00bc01b8c9b1f52169400c803512123dcc7c385b91aa624446c38075092a276479c8e5f1b46357412c8d410b0a227c5d6864f11621ddc34181410fe22f34593865500a22e8c1a48d8f040217b47138a4d0bd215fc6d98b7b166a1e343c381771c2a16841198605087e304c03c4051974600dc00c8aa1000e1bfc60486cd13b6074c01a85b9042e0b1444286eb0baa08ec13d827304ae09440b188c50ece1f1467284951aa2292c65987a0806b00dc00c8aa1000e1fc42dc8217058a1b445d1808707fa00d40e4807f164e326c25d808d01821bfc44286c31a4a044c604894919b21de445f86eb0f920dec52585ef188a175411d82d5162e1194144828b02da171c02882ea811b001c0178b27006a07243f881ad011901fe01a81c917461b44017800709ae28d42728075006e006410b8ba3010e0ff401a800f07f621242308309000e1fc426b879d0da205543d988a1145a2a8460485b9058a35b445f89c712921f240ef86f115ae014201ac007110e001c04383fd00320fec16283f90b72173c0548d2506aa058c41889b503b62e8c3688aa1005e1fc46b6877912d61f241db8035010e0ff45d18aa109ae01fa01ac035164e02365e68654810f006410b803700ea00bc2dc82c5010e0034009809b043a0eec2ea89850176031c0dc81b31296015405984950dc1021e5d180370da22a84003808d011e021c4ed86ff110a2522043c08d03922e8c01b86d1000e00bc0ab8a35010d023e24c8be0811b2e8c01b86d1154216e4003802f13b2023444386d100320b1405b80c10dfe1bac5768c090b9e0dd45f0408d811a2f341be8c091af21a0400586770fdd02365f0815714661204043c14f143501d60038217006e01d44a581a3034e0d544ec808703a602dc06086cd0dfe224c603860b174e023403a894b0346069c6d2408d9a4e24946728aa717c1021e03a894b0346069c6d289d900ea252c0d181a706aa0654003802f006e2e8c0438c09174600dc003892513b201d44a581a3034e0d5404684610e2610ec07d408d803216e416289bf02da085c04d85d5174600dc3688007124a276403a894b0346069c1aa8195005e1fc4593849501c62f34443865504d622fc5f088dd1af22ad401a4087924a03ec19786d10fe22c9c604876717c2021c090826a80eb276400c821705da2e8c01b86d118a624c42dc8007058a13541768007065e01d40178007167a022641f8b0c80ff006410b85b9092a01fc01b86d11472001c17d40878da228cc3f88b27167a021c67288f914d6)) (q (ReplayFast.packedGroup 6 0x302479c80e6818f290c51f8bc1176e368c7c387e70762031c57a88a081bb24a406ccb27138e037433480e10556036434a407980020fe45e58fa907563fe40028da31aba006472f8259113e3a7436883ed0b4a2e8c7b98f87029a05d40c7825f13e2135c5258c091e723c942328457051e01e431f857b0432082c4308e730b962e0c7f480f11c2a35842c28711185a352459f8a2f0a4624a40d4881b0c560b0427f82f7196501e66d18d5d000a006472f8259113e3a7426b8f25051e063c525846507da3ce4604800107f22f2c7d48f731f0e05340ba825f03ba27c46a08585185a352403c816b19ea039a03ccf8707da3dcc2d28da31aba001400c8e5f04b2227c74e84d71e4a0a3c6a08585185a35244588e27031e292c22b8f39181200045e58fa9058a38542d98c8518ea18143a18a050a2a01e40a880f90a5e006472f820b1ce6028c26640f9811a304c15a8e7312e22c8c47d86c105e2049a03ccff907561a0c3f3892900020fe40c789f10b6e1a9c57a80e5129e31a41a9807881e305ac3da880114561c62073cf250032397c6d18d5d04b235042c28c2d167e2a2c1d58ff9058a16940a18fe91456148c0738a2f1902363c3888b2311f603c4739844301f1050e5938b8312c6155458e41278a4e2fba07bc765010e036e3e2885f10a1021e5208a4306a6367c59a80da800327c40a68005010e097c1fc83ed17461fb406f816b145628c474e8f731f0e05d40c781dd024e363c07b8ba309d62cac2f58001104103de0a187b505ee0b8c0f781eb09fe03dc60441439fd2039a07bcb170e41039e00c8e5f1b46357412c8d410b0a30b45cc8e2707563fe42f685a50fce015c6048f391a923ea458b85230452169c0cf87111b7236dc73981450286171c01840df831a03dc34c408787f227c444a8fe9000a3a7400c8e5f1b46357412c8e151ac216146168b9901be359c1d58ff90da20fe45d183ed1ee63e1c0a68175031e097c0ee89f101ce135c7f480051d3a006472f8da31aba096470a8d610b0a30b45cc80df1ace0eac36883ed0b4a0fe45d18f731f0e07744f8892902a618fc1b782190416252473988050fb61a8c3888fa91b1e021c426415387da27c41fc87e712523fa47c38f730b4a001474e80191cbe368c6ae82591ac216146168b991ace22c47fc81dd0b66064c63a8c091e721d0c1e986050cfe304c3418f8d192218d43c48af101ca0b742b684eb1f51039e49487e701ce3fa42d28f870c7e086410586570266206c4028ced1656302479c8fa90af62c5c1128b3f09f213fc04e83210a0a0b6c0d48b0481cf031c0938d8f1ff20eac7c385a50032397c6d18d5d04b238546b08585185a2e646b388b11fd216cc63a87430cfe1a0c3f389291746039c00c8e5f1b4638542d98e270fce24a45938fe91ff217b45d184eb1326198c33b8fa902a61ef450289a50f1214ac6048f3901ca04dc0a840e78bd6208416e865700022bc46768b2b129e30241128fa909ea28140a880e6824f1a6c31289b081bf0fe45d189f10fda2c9c7f48ba30da227c479284d702aa059c002801903ba24a43f380df0c7e08641058133100a0a6c135829912d9037e1f689f107f22e8c79284d70f3a1b440aa87b30fce24a459383ab1ff2001400c8e5f1d3a368c7b98f87029a097c0ee8193018e151c578887305ba254c1ad875a818f38542d280571f521622018c03112b102e600c8e9d0b4a3e1c59f8a2f0e86281430281a1127d00161fc89f1000a01c65d1818a800b0fe45e68071145a17dc4438ba313e21e945be873b181215ec05c800507f2221c03889f1181215ec2f683ed0fca397c6d18d5d04b235042c287fb0bea389c79c8a2d113e24945e682c51746049c1d58fe91ff21e9437486d10b4a3dcc7c3818f0cf619dc068800b144e02a45038a0d1422127c6c788110f863ea454e87511b720b646ce8d7505e635240ac822905fa385440a88cd129e2d0205ccccf152a28b41d8895080e30fe44438ba3024e05344f8825f0f4a172c6768925179a0b145be86e9156a1cec0ba818f03ba0744284806f153a2a6c54a845b077a341433d845f0dca028409e80710fe21482038c9f10e5e13dc09581011272305c3378b1913a226dc3878a111a4a2cf2037cba30dd2221c3d28bcd124a1b440b38ccf1b121f0c0aa879d0ed228fc50387470dbe0d7c14d872f09ee25b42438792800b24944438175031e097c604856f000a19ec23e86e5078e34140e8845f027a01c40088015038602e4063806e80e3249444386d11746008405080df004215bc5d183ed02ea097c008831703b60fb4010817504be0044433832300e1076e19787c9081a13fc19080718842108c037c07101de01ba06fc0df08860a2445f41d184de140a0e1c26d04e21032002c9f104be063c6048925110e1b445d1817503ba163c1e18a9d19b2059c6c487c302aa33943ce876910ce0a6c51f81e5000a25b4243874703861a6c397861c83871e4c468891e837738542d941b98dea15d20d0c08d02a1067e71382d9040506260c482c8833b2a74531844a8333276407787e312462f342c58af10327253c26b8c69022d064643e8646831b067c2a5418b8d021ba20c4c00707ed061e4c789e117a22c343ba8a2d156a116c3848c028307304c0a8417b83a61b2c37585ce82f3006410a8adc807b00f455f4177858a) (ReplayFast.packedGroup 6 0x1c2a7417d800e07520bdc2a31811050600c817a821715bc0a040ab821602aa0bac1f70b4d054e5d189ee829b006411041458032173a09fc2c515a100be3f3802e826f2e8c44b4129852a302207cc20b177103de162810281e32f3409f40e78032165a072cba30dd1037e00c89a281bb00642e040d98032189a06bc297181102e609b8c08815f00644884079803209e201bc0191cbe096414f876f1c4d00162c28b9907b500060008737181200dc5e683f9006e001416289f110a6172c2c5818f000211ec12f814d02ea01e40b589b318761a640eb893b0b5e2c3c22f87251a0a02a45168ab91a4901e670a80791e4a389c1f683f9152e397c44e829f04b635142c28bad0bda00dc4438005058a27c44298b7b16fa172c2c5818f000211ec2f7892304be1fec7f485a517463dcc7c3814d132a16bc6c78f3919da34dc6ce8d751a922cfc05c8fa9015e02741128d87122204a2057cb27000211ec5d18175031e097c2b7858f01ba2bf41e38d051ae6253c3e484ff08be078c22c80ae817307744c7870914e2246c42d856b11362cd44e0858e80f300dc002825f07f2221c0008ba3029a05d40c781dd13e2317c5e8893d10a6172c162819919da16bc54f8319030d00de7c383ed1ee6169474e80191cbe389c14f80371b1e24042c28c2d173235244588f39000200141e28e730e220b147f483f903ba0eac03c85090a160d0c0958f25167e28bc3a1867f01723e1c1f68f730b4a3a7400c8e5f1c4e0a7c6c789010b0a30b45cc8d4911623fa41e28e730e223ce4162850b0a120d0c0958f25167e28bc3a1867f075611ec09683f9029a05d40c789f101be2cec2b78e15181e341469b860508be02340458f8d085e32447d4873102a21cb407240b98172209421780d880f300141d583ed1ee63a7400c8e5f1c4e0a7c01b8d8f120216146168b991a923ce400083c5058a11ec1fc8ba3029a05d40c7825f03ba137c03c8f2501ae15bc2c785310cf6191c15987e7043203744cb84fe81af3e1c2d28fe90032397c73989010e223a74713829f0b0a30b459f8a2f09be2ca406b80d99f523fe429140b99ce63fa405c8b2701ae3ea205cce9d0032397c713829f1202161461687111c2a35c469b8c0f0171035e5e5898f09161c8a03ccc5f179620145954037800a0eac7fc8e270032397c44e8001078a39cc74e847b1fd20fb42d283f917463dcc7c38175031e07744f880d71c2a056c3f3825b18ca351438880d90a1200dc0ee80e6806f00dc51683bd1a0a3ce46a4867b08de2c1c11480dd0a463ea42d58bcb104e093c4d8403787f22e8c4f887a5000a142c28483ab1d3a000423d8fe907da16947b98f87029a05d40c7825f03ba03c45d187a516fa1cec3f381dd0b562f2c5e388271362197c4b7824f1526216c01b80790c36243c3be40f19f52317c2368b171e4a11946b387cb0c5603c44c98f39167e28bc3d7852281e32c9c3f38a0f084a1bbc565895313d605b412e87b303c613b206ecaf515e21dca06cc0d7000a00041fc814d02ea097c00b801103ba27c426f80dd0a6206cc0db81b5030217842b080d901cf17ac06d860681b3137c29887e7078a2e8c3d285cb19da05f427f84fd145a15e42b385df0dde0cac06c8c5f0abd03760a6825f000a137c59480191cbe00041e28e7301ae385412d8d450e22389c44e8e9d07f2056c63287e707560b147f483ed1ee63e1c0ba89f10c8e0acc10c88610b9613740b6822d04ba3a1c583864d0dae2ca47fc85a50f9220a427f85290c3603647d48c5f1636148a06dc88b11122cf206ccba30b56209a06bc0d7058a053412f89f10fd60acc43081cd1365035e06b81dd0f8e031a06bc1dd00020f1431285eb0dad031e312869b035901e640e8823165205b44a9400587f22e0c4f8800517461cfc3d28628806f19ec2c7400587f200045d189f10fda2f2c05683f913e20fb45c1873f058a2e8c3d28219056a24c40ee8b1d0fda2f2c000818f000a2a2c68e400593262c7c4b187fd17062e8c3d2888b11121fb45db8bc1141616ec08d80d7147e290c06d400187f22e8c0ee89f10da200141628001176e2f0403c87c3147e290c01b8b830f4a2c74430888b0c7e0ad436289310cee03da01bc3ed13e20fe45d180790da21f0c00083ab1ff2001400c8e5f1d3a3dcc7f4803701b2031c31f8219041621844fd80dc81b3001474e80191cbe368c6ae8259006e38546b08585185a2e647f483ed13e20fe45d180790da205543e1800117963ea41d58ff90b4a3dcc7c3814d04be031c31f836f0416218473985cb0e2233b406c8b070c9a148c18040d99d0e1774653822d003a223201bc0e7058a0fe40a6825f002e077400a89f102d600dc026855b14ae26cc34b86dd163a189424140379e4a0534002825f02d628ac51889f101be00041fc8bcb031e039c2258fe90da20fb403c87c31f522f045db83ab0032397c74e8da317463dcc7c380370c7e1ed4292821910c224c44fd8a0101b100de6ae8259113e0a3c2d28d410fce161401b8c09185a07a423c8d670a71039e7f483ed13e20fe403c86d10f8600045e58fa907563fe46d18d5d000a006472f8259113e3a747b98f87029a05d40c7825f03ba11842328f25051e039c002846115161b4403c87c3174627c431f82190416218406eca0101b9039e6a08585185a359c063816b01be)))) (q (q (q (ReplayFast.packedGroup 6 0x302403f8887012a2f34041407f88f60de42f7822d13b20b145d182c115d6041c116849d0a6e01fa083c10712c62cbc47385bb012a08642058091026a097a083c083058a041c10c8647056a2f2c0964107845a0de4041810700320b6c4ec82c5174605fc000875d035621a4205809b05ca0be42ea8bcb162e1b444b488b9051623543e48c150ade1f2c5e08bb709fe07e445b821682ff020c5e58abc826b2bd44a78b0311fd02565c189d9012904b61bc8b1708da0b1410c809108162d3c16d89d915d2036c57a8531129e1c744b287cb09bd041e10981af0225020e16d810704320b1444382b505ca0be40bf82c1045a222c44483a1181211ec1bc8aeb0bde08d47928e271c2a096c6a288891116221c74e8219058a0ad40418c0900323ce41bc847b0bde0be4172864701220b6c0968b17157a07b47b980191cbe389c44e8f25053e096c6a28d5b175a30b46b38f871ce61c4459f822b1fd228bc108867f058a0b6c7d48abd140a000443e809b0baa0a0c4c9813483db00042f5887d12ae026c2ea82b31d120984455805f0c3e07b2159ce9d003239cc3168b3b1576363a130cc0905fe159427840839ee6302400c8e5f113a0a7c6ad8bad185a359c7c38e730e223ce459f822b1fd228bc108867f06f211ec2f785a505f20b6c3468691046a3ea458b8a0504c2020c0a8852f160e0bfc27881150ac908d6001868b01d905fe00c82c507ba25c45918d870506149c1a18a54826b3fa479280191cbe17b409a860503061cb41434107803208b41d089d9058a2e8c11a85cb020e1fa411e82b3181211ec1bc8abd0bde00043ae887d0816026c2ea823b02fe25ac0b689930cc62c9c67087c085670424000887d03a62e8c4ec82a2820f041c11ec00313e9041e08382c505662e8c1078ab713b208d42e583a1003208b43ae82bd12060aec17c82cb165208f43ae8ba313b208d42e58019058a074c04d823b0baa05b40bf896b1b1a079c4ae834300721554151423d8356147c0b187c9047a230414587b708ae071c60442cb9746083c55b860d1811041e0008381020d08be72f8b0703763a1c2ee822f0ec508b60d88011039200344ec82c5174630241b9837f0b2201942ff866f059211ec15985ef026615bc593822d06fe2c9c2b7800d00220b244ec8ba30d9e025416782ca845b02541518b030e1e08b416542cf96062bf411b42cb8e1e26e43fc8a0103c60f8c3e142c98432221c0c842c18026005c1098190857f2f3455a820e855702fc33b871e855316d43d942a78b8a0b3a0ebce1503ad00865678d8e803b008400e8337166101be72f8a8d0171001e003806e81f7001c07d41f1800e07c20f7c00703dd01f6003807c8287001c0a14071800e01c2082c0070209038e00380e2816b001c05a42a3800e208209bc007026d03c600380f0853b001c2c4429b800e16da14cc0070a250276003809c852f001c4264295800e148a148c0070ca10a3600386348107001c0414289800e0b9a143c0070c890a0600389b082a7001c0a9427f800e2c7213ec0070bcd09e600382dc84ef001c39d40e5800e0392138c0070b1509be00383fe84db001c2ef426b800e2b32133c00710a5097e00387ec84a7001c542424d800e2252124c00710e5090600382d0847f001c3d24095800e0252107c007041d08de0038b6a846b001c5b840d7967e3e1c06b821084673dcc63a8210845b1b243fc414990de0522115ca2f1b81064e5408a2e81af397c64a860501ae235c0c9417b9ce60b1c0bd414b9cbe21ac0a5417b9e4a397c346877102f5028e72f89ff01461d22101cd5d04b2161469685950461011672f85510406181453c80b8807f111c54e847b008a00fa111c83d078d05667398e5f15a60562086c47b021906267398e271ab634b43fb8d3282b3368c3168595058d046672f8c95029501be0458bcd13b230241b3857b03e2221c5d189bb0b16195c5598ab51a1a176c54e847b06ca046403887df1a7a01ba09ec00703122f5c4f0858a81f73e1c2d2815881bf19bc3358b0e8117001c4ec80fb0032397c70a825b04b217ec64d8fa9014217745e687f10b4a078c16280af1ce6088c0f8888717462b3c36880711a5a32f47f48d270cae08841798aa30512185406f8163042a022c4ec8071110e2f3436d87f1159e2e8c162845d10c6160c10488bd1041022e7b9808b08c23c946b38f39167e3e1c04e408b858a028407e808b027a0ed460487671495088e7398acf13cd0886492880a83e32f345548b8303e103ee0038bcd13b2006405082d7110e05ac05789251746202c14480fa83ab32340ea421d9e4a26244cd421b9872320210bc581146d08462d28726841328544fc8d24840f3ce409441fb9c2a096c6a141f793fe1d2a0fac16b05ae244c48a41ef8c16144a0f5c31904fe25ea0f4c5a50809076e308836a83073dcc0c141d78bda0bf2049c2ad0126363a0eac60502f906d60ca88ef041608643688133036a045c3e180e10e7a070e4fd81b7940226da0daca9d1812065c3b3875d0002111a0d9c03913f9068644980ba833306fc1a9895d0f99064e4ff875280fb00142c28b25013901660fa888f11222cf2016c2c500fa0e5c016805901ed063e54c88f283132acc55a87090311062e62c8ab083132f5c4fa41879746195c5f7410593b2006408240a58416006405241818312) (ReplayFast.packedGroup 6 0x2e0c7f48d1f08ca11ec5618f731f520df479c80191cbe0bd417c8d4502b61c4459f8a2f03d21ddc1468a050792304c3028b07022a0bfc1cb406b8c5621a40d38d4502b61c4459f8a2f00cb07a43bb828d00770844502402380fe0bd44988c09058a004c5d189d900c6036c11f85cb004e263c01b80a1028a019402180df03c6347c5458cbf06fa11ec0118cd115e62c04035878f103a207c3fc880902da00ec32e402398120b140098ba313b2018c06d823f0b96009c4c7803701420514032804301be078c68f8a8b132632fc1be847b0546083c5778afb007605b440f806b0c56008c0a98b0e80ff302416280131746276403180db047e172c4c78037014205144c6862b00462c3c40280c680d72e8c49882f50f1e1fe4154403b824a006405082c51746185411c803b0d96048c49888be80c72c9c03180a100d5018e0358c0900c6004c013801d13b20b14045812501be183c3ee80391372224c4308a01006e2042035c063058a01ac3ee806300261cdc449406b80c60bd40668c0900d6004c09e8bcd0fe200dc2be847b0ece224c04c805a80c7004c0138f251e72302400e89d90032397c1628e731c4e227414f8ff90756018c09e808b03e22f341338fa9006e361c7f485cb00fe007403187fb0c362cdc59a89d9179a099c5be85cb01ca2adc44382771812004c09e80371246022c01382c5174630bc0b5895f03561d740a284b302c2036405487c9118223542738c170c921e6c0ef8aaf01d501fe0ad81fb167e356c5d68ca900fe051400788c71ee6320407d407f93b203945598ba3110e0afc0548d250409018e00e8013004e30244ec82c50fce018c7b980a70b92117413180e7028a231c0e48bcb14ee1e9c32a80b5142626e2031cc0908f60074009802713b20b140318ab700fe010c1ba834d000200dc32181fd016206f44b28343014206cc35a8a2680ff00740318aa91fd2334460480191cbe389c44e80271e4a3a741478f391ce638540ad825b1a922cfc6a28711145e01fa041cf250032067c3028e271ce60b1c0bd80a310de1d2c084407f87563fe407d80579f52015a031c01d0c3628b4604847b0032397c713889d004e3c9474e828f07563fe40098f3913b239cc4cc8fa9006e010c70a815b04b6352459f8d450e2228bc031837b00ca17bc1de8f87116e16943e7829502863fa2031cf39181200640138f251ce6007400980370086056c59f8e9d1cbe385412d8d450e2228bc713889d051e35247d483ab1ff20a7c4ec875d1f0e01042d280b701820a5413f8b831fd1010e61782c2806f005c000806c802b2e0c4b1811a8027302400e8ba313b2085400c809b004e074c0068013058a00542e88bcd1d3a00dc5e58fa9151e3dcc1d58041122a172c11f80db0b7e171408982b505f20b944988cd10baa2c9c0e581cd0382102451680430072353408080f70f3e03143338457196617f4293404f9d12089c2ce88df09ce046a021c3b3068501067fc8e270b4a3e1c7928f391812006472f85ed1ce63854020815b0e22001459f88b1145e084414a8a051fd20c3c30b829b167a054436988a70231005600c809b042a074c00e89d9058a2e8c00a8e9d110e039415f865705462acc59e81790476200c0b68b270cc62c34309881911d220b435440159ce6006472f80430e2200744ec824d1fd2003400985a51f0e08540e980271e4a3ce460482c50bda005464a8b070ee2013c00c809b042a0b142ea8e731cbe010c3888015160e3a2446f859d0f06089c0e98027003a27645d1891501c6279432b8ab30016036c45588a9048a2c9c09886630e822cd459b84e6809f385412d82591ab600146168b3f009e183c09e8fa9151e020a027cb2713b204bc3f386550501010e04d821513b22e8c02080e313ca2acc55a80d5120101061628e1504b60ab46a28d8f0c96183a00ac01d13b209347f4800d002616947c38f391812006472f8ba3002a04f4443808b1f522a3c32b8d871ee605e403e8e1504b6096200ac0271e4a3ce4302801d13b209347f4800d002a16947c38019042a397c43480371262356c0028c2d167e04a402080190136085416285d518122e8c1128d4c808327fc108867f052232447c68c131ee6027c08840279812317c09e8027042a003400a886905f200743f389d903a604dc04d82c508f60d9c02080ab009e15741cb867b049e002c4e740279812317c5e58ba3004e08641098657020d009e6048c5f027a0b1415880630086009c012847b08c20e5c568831880c700646048c5f027a0b1415a82f90562053c26c807f18d633cc2f28955000206ac0b180630a3a28ac3d0826f027e09b203fcc0918be04f426c82c5056a0be403f804f020a058c0d5812b80020cb2082c14f0fce2f2c60489d9058a2e8c36e834308ee11ec1b3812b020a0e5c2d5867b001604dc12740418b8a155c020410798120e3c23d85e5000206ac083869c827f1784201412d80020db45a3410987921ddc5028290820f118416280a115a2010c0a240d59b1e031a010cd3700410336162821303460aea041cf73013901fe23582a6809f006416281ea803b01fc00e814f0159007603f80ad027a01fc116801d0eba0004066401d80fe151c2498019003a0b6c23082c5056a33cc0de80a1027e17541cc839f009e137c06a87ca80ff08b403f86bb055e000409e810880ff)) (q (ReplayFast.packedGroup 6 0x41bb8d3f17c2259401080c90bd5008600986d113b22e8c1208085138e2bdc57f401f8eba06343f38e150376321432688b1003e135c5258f251e722a2c5938233023228140a885150d4e0a1c12f89630b86239c09a401f8026080436889d917461f0c0aa879d147e1ecc4508af1166a094c04b801d810e006e5418116802b30243688379110e0b1449489d917460394038823f15662bf466c85cb088e00040a0812080270074009801d17462c0c57e80db041d004e4c7801318120f5c7b9801d06fa39cc00c8e5f002a00dc70a825b1a8a1c4444c86411c4e0a7c696815b05e6352479c801f13b22e8c7d4801b179a036c62f846d1d3a08fc7928a8b160e2e0c11486051fd207a43bb828d140a0f24609806f1e9e30e469b899d0041006e00983d71ee63fe400e8e730032397c00a80371c2a096c6a2871111321904713829f1a5a056c1798d491e72007c00d89d90bda2e8c15b80ad1e4a264c4c68b3f0bd608dc55a8027183601440f4803a80431acc6c7401d9ce6006472f8015006e385412d8d450e22004c44c80211d3a2c1c00d801f003a0adc7f486411c4e0a7c696815b05e635243f38f391ff201041eb8f73045207a4108867f0d0606046ec8789140a015a020cc0906f201040258bcb15223dca025ce730032397c00988990c8200dc713829f1a5a00540ad82f31a923ce470a825b1a8a1c440108e9d160e08a40f48c0906f23fe400e8fe908f6007c108867f00822f2c5e08bb71f522a440748a051e4a1e243028287030605447a68f4f187202344e68d370cfa363c4754041981211ec1bc85ef003a124c0108019002605a401b87e7003e006c0f289d9058a010410c888b0a3a191c2988b130f2e25942e5824914422bc40ab800a8083004c2858b2702d207944ec82c5174608fc11b86570fa22acc68689b90aaa03ac3a7828112c210f436787be8043004c01b8f39002a3854739801902b6397c44c86411c4e0a7c69682f31a9200747f48b2702d2096c6a287110fce302423d802913b22e8c09e8887179a039415f802100963ea411f8ab71566062c7b985cb0a1608a46868ced0fa201041bc8abd0bde00042aa833d035a0cfc0e9840104dd01067fc801b003e0adc07d401d806e005460480191cbe389c14f8013003e006c0f289d917462e0c0a7825f0a362c8411f8fa911ee08644458c5f12c61c740e383d71ee6010200acc0908f6004c0f289d917460f5c00e8b83029e03c411f821901b6317c4218b1f12c6005438e8a890bde1d9c0e58176803b1f9c4ec8ba300d608fc444888b009a2e8c4ec823f0432221c04c8019002622647398e5f006e389c14f8d2d1d3a30b43208c651a92018c00d801f056e3fa460483d71ee63fe461781651e7200a4162801d09b22f2c15a809b02f23e1c7d48c5f05ca27242e285a5043a0a52026cb3d164e006400988991ce6397c01b8e27053e34b45d189d900d608fc4438e9d185a19046328d490432018c02d801b003e0adc7f48c0907ae3dcc617816508f63ce40f282c50c3628b4036809b04863e1c22285a5116222dc5ea87cf154617ac04f8f25009a156c48381990d2e2a2403f8472813f39cc00c8e5f1c4e0a7c69688871d3a30b44448ff9167e3204108867f0d0606046ec8789140a3ea45e58b2a81330be4134407f92ca057a036c9d903561d9c00081fd065a259408d871d0be501ae0318b2700d622244458b4f16a62482035c5cb181230bc009803700c6016c0bc81ab0a16136459381650fa234341a680010ece2df45bd847b03ca01b4317890b0c3601ac5168b37123a118c1e3406b9746186c5168b35166e0ef427f83c70cf61f2446083e510a2116428b897480c7004c00f801b13b22e8c4ea823f0b962e0c3b1405b8426066c0ae404383b604aa01bcc0900862f345e582650d7200dc4494043981215ec02182af1812004c02d8219111602ec03181a301361d9c449834d11c9018e368801902d227641628ba30baa08ec14285cb049224a455988bb107e04c202dc01313b209340b48ba3047e083c32b8ab71a1a142c0b884ff0fa222dc20a816713f6281c3af80c90dbd010e00c801313b209340b48fe91e7230247398e5f113219040f28ba3027a221c02580e5057e099c7d48f73156e172c2bd86110a1605c439b8d0d01de13fc3e88f251f0e22dc0dc85a517aa363c551863904b234b45d6864f013a2cfc65e850f1c2a01c401781970b5900ee4ec824d1fd2263c7d48777051200ea013c0d51a6d008e5028288803b27645d18ab709b2026c0714013981227645d1801300c60df468f898f1326036c58b8037047e11942e58b8300462f340728ab7003a24c417a82e505f20a8415287cb004e03643ea816b0b5a13840b085530f921eec60a401d803a008c0458c090026018c4c7803706fa11ec021881312be28ea021c027126e224c066834b00b5009e00e80230756018c4ec8ba31812036c11f8b83004e263c23d8ac31ee63ea479280191cbe389c14f889d1ff2022c6c38bcd1fd23ce4739815b03f62cfc6ad8c81175a32a407d4023974600744ec8c0900c6036c11f8b831fd2009c4c7847b15863dcc00980371f523c9479c80191cbe39cc74e80431c2a096c264828f004632a40358e9d004e3c947398c0900260074031898f006e010c70a825b09920a3c0118ca91b0e2e8c4ec80db047e) (ReplayFast.packedGroup 6 0x397c0098da31aba0964162800917962f342e886b91d3a084c01381b5004a38540158d61000900ae00680031746276411f8b8300122f2c7d48fe900c9009e096836a804b0b142e88213179a3a7435c8bcb17462764006823f0026368c79281b5034a0042004c00317462764006823f17063fa473980131b46357426482371ff22acc55a83ab004a009c1798d4900562c9c00480130da22e8c4ec800d047e24bc54d81331472045c50089fb0e7a03844e14009804e0022015c0fb1f5220443ed89fb01d9009e0018ba3004a30b474e832f0111009600680191cbe004c6d18e730406363c303815280133ce460486d117462764006823f16fa09dc0118f25167e32047a68f4f0dda00244b440238006007e00380430d71007659f809c80370b1405380e70ad1005e009820112521b444ec8ba3176e06741848a43147e00745d187c510be025c59a8426801b30240068367002e2acc4ec80031746094c230888b11122cf400986d1125208040158409033a2cd41848a3f012e1e0400d401791161b142f58c09001a0d9c23080130da2221c10c89d9058a2e8c00b863f176e2f0415a819d061224c433b87650f7a021a00bc00d111622240018b3d1812221c74e80191cbe004c6d18d5d04b2007c00280171595007e1d58ff90006004c4448b2b1f5227641268fe9181200341e9888b167a3ce42d28f87110e3a7400c8e5f1b46357412c85ed1ce62c9c30d80170e22356c61680251c4e031c6c78175191a01f47b9833b004605f200bc0130da2222410c8da31aba00641628d45002e1fd4021400d9e72000c2d28f87110e3a7444588890032397c0098da31aba09642f68e731e4a00345548b611566002c7f48b2b1f52007c012c8870c51007e7138d411252031c12286770e22356c0028d8f185a05d414b8f730f7a007a00bc0131b462e8c49480c7107e363c45d823111b20a144a140119e72302400c8e5f0026368c6ae82591ce61c446ad8192801b222c44480031812169400986d11f0e221c74e80191cbe368c6ae82590bda39cc00681dd0022005c00083750bd60094445888900062cf410c82c50ba215fa012ce271a8224a415580c70e22356c0028ff91f52363c0ba8c2d151e00fc7b98fe906020eac14a400d800600345e5802a801b27640018ba304a63c944458889167a3ce460485a500261b447c388871d3a086400c8e5f1b46357412c82c50bda39cc7d4802705620ad431f89311c4e35041008d5b000a3fe46168b3f00562d3c0128f391e4a221c74e80191cbe004c6d18d5d04b2086431f8d411ab630b459f80031ff2001473987110fce080471382c5056a24c47d489d91746094c4458889167a30243688f87001a026c54785d51ee628bc1158211140a0c3c14d828d02a22c7c2638963166a00cc4ec804e80672c1c302852f030618b47a68f4f164636a406989cd184a025c02e8b491b1d00960d58767190e07240128e1507ce06ec2f58b270812321409480d712ae1f3c5168b35140a3424187829b0f3a28e40a88a3f0296025c34988fe8057222c4448db2804f222c4448b3d1e4a3ce460480030b4a3e1c4438e9d0432006472f80131b46357412c85ed1ce618fc4218e271a8238542d083e7037600146428b3f0c0a04a47fc80d7140a0c3c14d828d02a21b4c0468d8f1ee605641eb88b30291008e0ac8c188043309450282d9008a0f2200fc5ed002639cc00c8e5f1b4635043888e27110e3a740ba8f251aba09646ad8c2d0a5a27641268fe904320b1405383d7130e250c70a82cd010500564ff81f718261ddc1e4802280073e1c00a8003005624a400f89d90ff631a457880e4800724a45d186d1002a003400882c90ef2202c1c189d9165a009c00a800d0022064400c8b2d1d3a0b240018fa9002624a45d186d10ef20e0c72f8da31aba096473980cf03be36a4010801f002900866a081890cea1c445cc8c2d1ff200847b985a5012a3fa4117864d11621ddc01984611e4a08cc5028f390f1218140c182868067004c162892905921b5c24980030f922e8c368877908961124525832904de28d40e28765080622dc3bf83070bc203f418280a106ae117c13684fc804f009c22e8033138e0d4c60484150aee12ba019c0131252003400882c90dae1f245d186d10ef227644e383531812023c20a856f04de22dc20184fb060e178405988c304d900ae162892917461b44006801105921de41c181b113b200644e38353181210542c888b7092615bc0e8860d1a12192c25f84c308be00ac01e40278da227645d1830914960f52010c0cf002624a422e8a4b0665007e1c181b105d2003400882c900261b4449489d9174619a400f8a9d0f8603840e1823e803f19a4006801105920e0c00986d1125227645d185ef003e0e0c2f78669001a004416489d9174630242bb80671a120f0411f841513a606da00fc7c301c206dc11f4003802624a45d18003130600ca00ac0130da20b1449489d900322e8c00a813d1a52000c54c82c11306047c47987c5043222ec3cd82ab009207740d587f4802b005400f85370952240a00fc0151d3a006472f80131b46357412c8c0905822a3c00f856f06f21b444948ba303521ae44818629095600041a683771036264426084fe803f35046ad8c2d1732389c2d28f7306f23fe47d4892913b217b45d18e73003e0de449481dd025a))) (q (q (ReplayFast.packedGroup 6 0x9600c8001058a082c524400b800600044ec82db1aaa0de400c82c5041633d46a88b17012200941fa809b0baa002c4bf80f503f214fc1008b2700ee01cc42e80390202215c12e8ceb122e16040b685f90e662c22012c003000200941a68379162e3544288820b058a00642498d55035621f42c886bf01f2049a012c00300020b141bc8b171aa20b6c2b7849312b200c42b185070e4204e456082e1063a020403483c2800f000435780010066009470a825b0032397c12c889f000e3c9400f8da31ac216145d68f39006a2adc55a80cb006e000410582c51cbe096c12c8d610b0a2f3420d8cbd1746221c32586571b1e09d43a683a4806f352459f8f870002002410582c513b2009c7f487f1164e2f3432a85a50032221c133818711f602747b98209040900d64ec80e4806700040128b2713b20b1410585d10fce1954019800104160b143f38b270ba2195470a8d61006a385404982ad105e363a01acda302621cdc0e981a0806700cc0008aa91fd20064003802504160b142e88ab701962ad417682b91e721f9c5938655015e3a7479285a51f0e397c70a825b04b216140028c2d167e002400085d10032031c0f0802f083a0272019cb0b132609e2017c00111f605cc6c3402d801200041d58ff9058a169414b8f73014e03742e480a503a9001e0008007041618fa013c0590531009600089d9003222b45e68ba3110e26ec17681950cae082c065806109a1008e7c38206803f00044ec801f011600640118025179a09c43408ab515660bbc000820b058a1b4401685d5004d00b6000825504ae09440868a6680570004713841b1cbe27645e68cbd1746031c36886571b1e24046ce8d371c2a07d4013c6eb040900964ec8bcd1375008e00f8bcd1122223c6d98021911e22445598204803f00640018379162e27645e68887003e2f3406180bf156609f200fc01f0416000200fc01f00020b1416d849308fe1a0457e8ab5005e121406881d3021e03fc34f800b069a158a00fc001058a355416d847f0ade0de423d89af17de017c00f83c107be002c04d869e803f0de42c740178032075a007c0091fd23fe45e6864d001d005600082c51209004e000810b1a7900460a38000801b1e1c295400b80aa0002004cfa900072f2c54c8009047a1c0438280028013263c43a40038016277a000cc09003e2e8c4ec800d047e0b140008f73014e039c504845d151e0dec1844001974627640068017046e2ad4559800116563ea2000c0191ce6397c0098da3001235043888d5d04b2356c0008f2509922eb479c80230022009474e8f39174627640068017046e2ad4000801300122acc0638d8f1e4a006472f8da31aba09646a08d5b1ce61c4411f8b7d04ee00840018aef166e2cd400a878718ea271416940039e72008400480030ff627640098071011630245d1800d002e08dc55a80011566031c6c78f251252389c00c8e5f1ce6294c3c7849f00ea30e44cd402580062e8c4ec800d002e08fc5c183ab1ff23fa407d40238c9e359c3b88cbc8043002400187fb01162e8c4ec800d002e08dc55a800100262acc0638d8f156e3c944948e27047e2e0c2e580191cbe39cc5948ae10f2e1e3c6c38075133500565d189d9001a005c11b80130012000c3fd89ed156a000455980c71b1e39cc00c8e5f1b4635043888e27047e2df413b861b166e2cd43c389c503ae316440a89470e1e272c6e640119e72000c5d189d9001a005c11b8ab50002004c0048ab3018e363c792823f17060eac7fc80191cbe368c6ae82591a82356c73987111c4e3fa42f68c2d02ea00440028b3f0c0a07a400a87771646034c010828c802f00640018ba313b2003411f8b83179a00047928e730026368c6ae84c91cbe09640048d411ab62eb474e8c2d1ace2f2c7d483ab1ff23fa40088f870b4a0a52000c00908c21f9c00080171865000600f8fa917462764006823715662ad400080710d463a746c780191cbe004c6d18d5d04b200246a08d5b185a2e642f68e730e22389c0ba864d00062e8c4ec800d047e2e0c1d58ff91fd2003e07d830080032e8c4ec800d046e007c230801312520b1447986d1101608046048a9d152a0d9c2278001001e072400581530045003e007836700322e8c4ec800d047e0b143f3846116fa172c13b875d028206ac151809b005a08ec2ea8adb07622c9c32d854480471bac432400f97462764006823f0b960b140078141005e0a8a00fcba313b200340098929179608dc5598ab50fb6063a004c00317462764006823f0b960b1400c86d1181200241be801f004a302401140259e4a00944c982370546054c55b8d8f0af6009c74e808b124a088403880d119b21bac5038415116e07440798222804f006472f8e730026368c1018f39181200446168231167e25dc45a821a803f3024001801f0012263c7d4898d13263c945d189d9001a08fc2e58013004e00ac0bc8213036900ae5d189d9001a08fc2e580190c7e245407280a901a1009e0018211140a3ce42d28f8717462764006823f17063fa45be82770032397c0098da31aba096473984c91c2a35846ad8bad004e3a7449282210fe20afc07289ed006a3fe42588a9b07561bb43278294804f004c6d18e151ac2000c2d28f8717462764006823f17063fa400c8e5f1aba096400288b10eee0a32004cc0917462764006823f0032) (ReplayFast.packedGroup 5 0x1c415f802a801b00043fd8d5100f2082c00c82d713b211842ad81d9164e0d140e786550d5632e40548077023a0f341d3833706622fbc10f85cb0392182c068826a800b0024000800b000e006c1b38f3906f60dd41068f251c4e385412d8d451aca16947fc80191cbe16140078bcd078a3a746d182c5000a30b40dd82b50d822cfc3028023001a0004001837b06ea0834053898b151d00361198a05061e0a6c0c183dd164623ec0068bee801f00040038e1504b635147138d650016006472f858500360d9c79c8b271e4a1f9c7c386fd0caa003c7f48e9d1aa20014616802d1c2a096c6a285ed1c4e325469b812f1b1e17ac0a9400f800e002c00c801f1b460d1400b800b000e0d146c78e271c2a096c6a28d691aca006472f8585003e368c2d082f313b2009c3f38029001e3dcc0094017802e117405385c9004900a60008029000e389c4938034803700040038e271c2a096c6a28d691aca002c3f389d90032397c2c280330052006c493801f179a368c2d082f3004e0d146c78037003627645e68033002726ec00940379ee6003c01ac1d71376250c69e8a2d129d004e00083390b92002c4ec8027179a2c9c28481e70fce34f426e8013145a00843408ab9058a127c4b087b30a89006e0008033000e385412d8d451c4e359400c8e5f0b0a3a741e28b99185a368c0dd864d0012002c593850906962c8c0f380190fce16944ec8ff91e72323401180350006000410582c5014e1ca400d851d0ae20054203854504f623ac3d940359ee608a41088a05061e0a6c0c186051e4a2e8c368846118420c0c5238a388067000c00080070016006472f87e713b20eac7fc8033000e002c00c801f1b46005c000820b058a117405385c9068a292200bcf73002d00ce74e83c5058a082c0578da3056a2c5c3608201164e003413a8bef0e9a361c0ef803308ba029c28e85711492005469185451512215c13d89170e6621540c288eb037e07cc4ae83b116f6288a019c0090376385412d8d451c4e35942c28c2d173219342d28f39191a008c3f385ed13b23e1c7b9829d04523fa41088a05061e0a6c0a88183017218142958f2517461b446c7846106061e740aa8d02801b0004004800b0032397c00381bb1c2a096c6a28e271aca16146168b990c9a169479c8c8d004608046a885ed13b23e1c1d58ff90b9617242e285271ee61c840fc829d04523fa410884b912c628140068001048e092c3d0400d861e005414d80a9166620dc0a88ac514862a1c05c8d8f0019005e000820b1c4e385412d8d451ad2359472f85850b420bcc5e689d9004e0d140078d8f002e2e8c443874d0cae3322007c3ab001d)) (q (ReplayFast.packedGroup 3 0x4a003c001048e092c27d400380060004002820b162e005c00d800300162f340028017000e3c94230800d08960024000855b092e0d3419883a707a20ebc0184009868a01ea003c001003e002c5e68007000a00640088f731aa202bc03c85ed001e002200dc8c90d820704009401788ca15641534013800235440578079041600640b582d70b8e18f439085530e1629fa007cb231b0e00bc0ff89888013397c713829f1b46232c2c287fb164e19540048e271cbe22745d685a51f0e3ce4327800f017a02dc6e5870302de00840158fe90039003e0048e271cbe22745d6864f0b4a27647c381ef0c163fa404e8b3f1746) (ReplayFast.packedGroup 2 0x6604800100320014001829301360054139820b15ba1714330816b05ae001c005800306fa18ca003c00900020d2c1058019000a000c149809b002a34f455b800704d22f346bc40098886011c004800104160064002800305262b742e589d9179a099a004c269029a10ac08180770276))))))
private def done : ReplayFast.Store4 × Nat := ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem outputs_ok : [ReplayFast.get4 done.1 41, ReplayFast.get4 done.1 0] = [0x4084000a060000080a00080000000040000a0084000000820000024000000, 0x8084000a060000080a00080000000040000a0084000000820000024000000] := by rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem collect (f : Nat → Bool) (c : Claims f s0) : ∀ m ∈ [0x4084000a060000080a00080000000040000a0084000000820000024000000, 0x8084000a060000080a00080000000040000a0084000000820000024000000], Replay.Sat f m := by
  have hs := ReplayFast.good4_fromStore2 (Replay.init c)
  have hg : ReplayFast.Good4 f done.1 := (ReplayFast.runProg_sound (st := (s0_4, ReplayFast.get4 s0_4 0)) 7 13 hs (hs 0) pr).1
  intro m hm
  rw [← outputs_ok] at hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  · exact hg 41
  · exact hg 0
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
private theorem collectiveBranch1 :
∀ z : Fin 52 → Bool × Fin 64, Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 (z 0).1 ≠ (z 51).1 →
 ∀ l : List Nat, ((List.range 64).filter fun x => !l.contains x).length=19 →
 (∀ x,x ∈ l ↔ ∃ i,(z i).2.val=x) →
 (∀ x∈[0,3,63], ∃ i j : Fin 52,i.val+1=j.val ∧ (z i).2.val=x ∧ (z j).2.val=x ∧ (z i).1≠(z j).1) →
 ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 12 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 41 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 ≠ (z 0).1) ↔ False) → False := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 j19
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4084000a060000080a00080000000040000a0084000000820000024000000 := TripleBLeaf.collect (Q7.OrbitH7.ext p d) hc 0x4084000a060000080a00080000000040000a0084000000820000024000000 (by simp)
  refine peel_all [26, 29, 53, 59, 86, 91, 101, 103, 122, 159, 173, 175, 183, 205, 206, 213, 215, 230, 235, 242] 0x4084000a060000080a00080000000040000a0084000000820000024000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 13 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 12 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 14 ≠ false
    have hv : Q7.OrbitH7.ext p d 14 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j16.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
    exact (j18.mp hpred)
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j17.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 106 ≠ false
    have hv : Q7.OrbitH7.ext p d 106 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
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
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 117 ≠ false
    have hv : Q7.OrbitH7.ext p d 117 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 121 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j19.mp hpred)

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
private theorem collectiveBranch2 :
∀ z : Fin 52 → Bool × Fin 64, Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 (z 0).1 ≠ (z 51).1 →
 ∀ l : List Nat, ((List.range 64).filter fun x => !l.contains x).length=19 →
 (∀ x,x ∈ l ↔ ∃ i,(z i).2.val=x) →
 (∀ x∈[0,3,63], ∃ i j : Fin 52,i.val+1=j.val ∧ (z i).2.val=x ∧ (z j).2.val=x ∧ (z i).1≠(z j).1) →
 ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 12 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 41 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 ≠ (z 0).1) ↔ True) → False := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 j19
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x8084000a060000080a00080000000040000a0084000000820000024000000 := TripleBLeaf.collect (Q7.OrbitH7.ext p d) hc 0x8084000a060000080a00080000000040000a0084000000820000024000000 (by simp)
  refine peel_all [26, 29, 53, 59, 86, 91, 101, 103, 122, 159, 173, 175, 183, 205, 206, 213, 215, 230, 235, 243] 0x8084000a060000080a00080000000040000a0084000000820000024000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 13 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 12 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 14 ≠ false
    have hv : Q7.OrbitH7.ext p d 14 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j16.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
    exact (j18.mp hpred)
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j17.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 106 ≠ false
    have hv : Q7.OrbitH7.ext p d 106 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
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
    exact (j5.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j19.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]

theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18
  by_cases e0 : ∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 ≠ (z 0).1
  · exact collectiveBranch2 z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 (by simp only [e0, iff_true, iff_false])
  · exact collectiveBranch1 z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 (by simp only [e0, iff_true, iff_false])

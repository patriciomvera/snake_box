import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x17e2ec5789f)) (.fork (leaf 0xbe16c2781f) (leaf 0x124818))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1b22644a889) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0xfa1d432835) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1de2fc5788f) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1ba3346288d)) (.fork (leaf 0x1d21a432849) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x2023fc70881)) (.fork (leaf 0x1662ac51883) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ba3544e85d)) (.fork (leaf 0x19a2b44888d) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x103153) (leaf 0xb7d68236)) (leaf 0x1ea2d44a835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1ae324638c3)) (.fork (leaf 0xda1a432845) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1be36c6589b)) (.fork (leaf 0x1021fc2f83f) (leaf 0x11462126a))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1b635c69853)) (.fork (leaf 0xfe1bc3384f) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xca12422843) (leaf 0xba1340e80d)) (.fork (leaf 0x15e2b4558a3) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x16a2744a893) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0xc7d8830e)) (leaf 0x1722dc4c839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 87 [95, 71, 119] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 102 [98, 110, 70] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(bitC h 40 0 1 (by decide)),(inc h 2 2 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 109 [111, 101, 77] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(prev h 6 6 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1a631461883)) (.fork (leaf 0xd619431843) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1b627c4d893) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1c23646a899)) (.fork (leaf 0x10a177) (leaf 0x10e615428))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x2023f44087d)) (.fork (leaf 0x1622bc48831) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x1e234466851)) (.fork (leaf 0xfa1b435865) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x6a054)) (.fork (leaf 0x16e2bc538a3) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1de3a4738e3)) (.fork (leaf 0x1a224446889) (leaf 0x12964b276))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xc0d7a2f2)) (leaf 0x3d85c0b71642984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1b6334658c3)) (.fork (leaf 0x1ce1dc34867) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1c22844f89d) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x19226444809) (leaf 0x1378be))) (.fork (.fork (leaf 0xc214427811) (leaf 0x1f63cc6d8d3)) (leaf 0x16a2cc52835)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x107147) (leaf 0xda19416825)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1131ed)) (.fork (leaf 0x1ae27c4c897) (leaf 0x13766727e))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x122814)) (leaf 0x3e85f0bc1762c85509a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(bitC h 58 0 4 (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 4 6 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(bitC h 53 1 3 (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(pinD h 9 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x2023045f8bd)) (.fork (leaf 0x1021842e821) (leaf 0x12589a))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x1f63cc59873)) (.fork (leaf 0x1b627c4e89b) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1b235c6a859)) (.fork (leaf 0xfe1dc39837) (leaf 0x10c611266))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xea1cc2a853)) (.fork (leaf 0x1822c4578ad) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x12c828))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x5)) (.fork (leaf 0x3483905a0a814a28842024) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x10d18f) (leaf 0x125643484))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0xbcd722e2)) (leaf 0x17e2dc59897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1d232463889)) (.fork (leaf 0x390360680ca18822024) (leaf 0x1288a0))) (.fork (.fork (leaf 0x7e0f41d82b) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1be27c4d88f) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1f636c6589b)) (.fork (leaf 0x18624c41803) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1ba354668c5)) (.fork (leaf 0x3643c85d0b416628849032) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1ea3646a8c5)) (.fork (leaf 0x1e61d439853) (leaf 0x130830))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x13e25c0f817)) (.fork (leaf 0x1762bc5582b) (leaf 0x1646c1580)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1f23a473869)) (.fork (leaf 0x1aa2d44a815) (leaf 0x13466127c))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xcbd9031e)) (leaf 0x17e2ec4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 96 [95, 94, 128] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(forced h 1 0 (by decide))⟩,⟨(low h 82 [81, 84, 90, 66, 114, 18] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(prev h 3 5 (by decide))⟩,(up h 91 [89, 95, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 21] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 109 [101, 125, 77] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(low h 89 [90, 93, 81, 73, 121, 25] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(prev h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(prev h 7 7 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1aa334648c5)) (.fork (leaf 0xe619c31843) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x13a26c4681d) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1be3746d89b)) (.fork (leaf 0x1021e42c839) (leaf 0x11161b268))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1ea3545a895)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xe21bc35867) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x11620c05803)) (.fork (leaf 0x1d22a453889) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1de39c71867)) (.fork (leaf 0x1a625449883) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xc4581300)) (leaf 0x1f22e45b8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x19a32c6284d)) (.fork (leaf 0xd219c32849) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x10ea1b)) (.fork (leaf 0x1822844e821) (leaf 0x14f69752c)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1962ac45883) (leaf 0x11de34270))) (.fork (.fork (leaf 0xe615429843) (leaf 0x11a804)) (leaf 0x1ea2e45a895)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1be3646b897)) (.fork (leaf 0xea1cc32855) (leaf 0x106605262))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1622b41882d)) (.fork (leaf 0x17e2c45782f) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x2023c4768e9)) (.fork (leaf 0x10d197) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x123816)) (leaf 0x17a2d45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 109 [110, 111, 77] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(prev h 5 6 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0x1021842f85d) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1ee3cc59873)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1ea1d432835) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xea1942a845)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xde1b43582b) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x2023e478881)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x15e2444788b) (leaf 0x13a844))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0xb9d6c236)) (leaf 0x17e2e45b8a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10610d) (leaf 0x1ce35c63847)) (.fork (leaf 0xda19422825) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x17e2844f897) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1be36c4d85b)) (.fork (leaf 0x12622c41803) (leaf 0x11562326a))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x1e62dc59833) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1e636c698c3)) (.fork (leaf 0x1021c436869) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xba1540e815)) (.fork (leaf 0x1762b4558a3) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1aa2744c895) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0xc9d8c240)) (leaf 0x17a2ec5983b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 48 [47, 46, 64] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 53 [54, 55, 21] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(inc h 2 6 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 2 (by decide)),(up h 99 [107, 115, 35] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 89 [91, 121, 25] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(inc h 7 3 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xe619431823) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1b23544c859)) (.fork (leaf 0x1021e43b839) (leaf 0x110619268))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x1da3345688d)) (.fork (leaf 0x1e22c456891) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xfa1b43584d) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x2402803004003004)) (.fork (leaf 0x1ce2bc53827) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1de3a4738c7)) (.fork (leaf 0x340580a012223846010) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xc2d7e23c)) (leaf 0x3d85f0b816e2c853096))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1a2334658c5)) (.fork (leaf 0x1ce1dc33827) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1422744c821) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1c23746d8cd)) (.fork (leaf 0x19623445883) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xb1d5c2b6)) (leaf 0x1ea2f45c8b5)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xf21d439855) (leaf 0x1318b2))) (.fork (.fork (leaf 0xb212423809) (leaf 0x7a0ec1682b)) (.fork (leaf 0x17e2c4578a7) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1de39c5786f)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13866927e))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xd1d9c244)) (leaf 0x17a2ec5689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 5 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 102 [101, 104, 98] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(prev h 0 4 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 9 5 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x104a07) (leaf 0x2023045c8a1)) (.fork (leaf 0xe619c32863) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1b62744d88b) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1b235c64859)) (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0x10d613424))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xde1ac33863)) (.fork (leaf 0x1822c4578a9) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1a233464851)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x4e01c)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x1596ab292)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x202384688a1)) (.fork (leaf 0x16224447889) (leaf 0x13b846))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x11d88a)) (leaf 0x17e2dc4b837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1b234464889)) (.fork (leaf 0xee1bc34867) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x2023e47a8b9)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x13224444809) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1ba36c6a8d3)) (.fork (leaf 0x1722d459835) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1ea3646a855)) (.fork (leaf 0x1e61cc29833) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1da2f4588ad) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x114195) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xcdd94242)) (leaf 0x1f62ec5983b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 1 (by decide)),(up h 96 [92, 80, 128] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,⟨(up h 90 [89, 92, 26] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(bitC h 9 1 3 (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 8 4 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x388390660c818a30842044)) (.fork (leaf 0x1c61cc35863) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1ea3545a875)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1f63746d89b)) (.fork (leaf 0x1021f42e83d) (leaf 0x1358ba))) (.fork (.fork (leaf 0xde14427847) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x1e62d4598a3) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1e635469893)) (.fork (leaf 0xde1ac3382f) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x12222408809)) (.fork (leaf 0x1722c454889) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x2602c0380400620b816028) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1a62cc49883) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xc658523e)) (leaf 0x1822e45b839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1a23346288d)) (.fork (leaf 0x1d21c434865) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x2023f4768bd)) (.fork (leaf 0x14e29451883) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1c23746689d)) (.fork (leaf 0x19a2744688b) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xb5d64234)) (leaf 0x1ea2f45a835)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1ee37c6b897)) (.fork (leaf 0xf21d432855) (leaf 0x1328b4))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1de2fc578ab) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1ee3d479873)) (.fork (leaf 0x1722644b889) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xd55a3246)) (leaf 0x1822fc5d8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩,⟨(up h 49 [53, 57, 113] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 109 [110, 125, 77] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 24 [23, 22, 20, 32, 56, 88] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 6 3 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 1 5 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 87 [85, 95, 119] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 10 5 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x1be17c2781f) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1b22844c889) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0xea1942a835) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xd613425843) (leaf 0xba15426845)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x19a3144684d)) (.fork (leaf 0x2d03a03c0700d219824028) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x17a0f41d835) (leaf 0x2023f470881)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ba3344e85d)) (.fork (leaf 0x15a2744680d) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xba1642a853) (leaf 0xb8d6a236)) (leaf 0x1722dc598a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1ce35c648c7)) (.fork (leaf 0xd219422825) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1f637c6d89b)) (.fork (leaf 0x2022043c871) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1622bc568ab)) (.fork (leaf 0x16e2cc51833) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1e635c69893)) (.fork (leaf 0x108a0f) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xca13422843) (leaf 0xbe13c0f80f)) (.fork (leaf 0x15e2b45588b) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1aa2d44a893) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x120810)) (leaf 0x17e2f45d89b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(low h 52 [51, 56, 60, 36, 20, 116] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 94] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(inc h 2 4 (by decide))⟩,(up h 91 [92, 89, 83] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 109 [111, 125, 77] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 89 [91, 81, 25] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 93 [94, 95, 77] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1a632c61883)) (.fork (leaf 0x1c61ac32863) (leaf 0x12681c))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1b235464859)) (.fork (leaf 0x1021e43b869) (leaf 0x1348b8))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1e22c4568a9) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xda1ac3282d) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x2102202402803004)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1d239c718a7)) (.fork (leaf 0x1a228448889) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x11e80c)) (leaf 0x3d85f0b816e2c853036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x3943a8670cc1963084504a)) (.fork (leaf 0x1ce1bc33863) (leaf 0x129822))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1822844e899) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x11e23445883) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xe214427811) (leaf 0xb0d5a2b2)) (leaf 0x1ea2d459835)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xea1941a825)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0xea0e41a833) (leaf 0x1e23bc738af)) (.fork (leaf 0x16e27c4b893) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xd0d9a244)) (leaf 0x17a2ec5a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(low h 101 [102, 103, 97, 117, 69, 37] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(prev h 0 2 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 58] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 9 3 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x2023045e8b9)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1e638c59873)) (.fork (leaf 0x1b62744d893) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1c23646b859)) (.fork (leaf 0x1ee1dc39837) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0xda1ac32863)) (.fork (leaf 0x1e22c4578ad) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0x105115) (leaf 0x1c2344668c9)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x7)) (.fork (leaf 0x1161a5) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x116a2b)) (.fork (leaf 0x12223c46889) (leaf 0x126645274))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xbdd742e6)) (leaf 0x16e2cc53897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1b232462889)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1ee35c5b877)) (.fork (leaf 0x17e27c4b81f) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1b632c4d85b)) (.fork (leaf 0x10ea1b) (leaf 0x11762744c))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1ba36c668cb)) (.fork (leaf 0x10f1b3) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1b235462855)) (.fork (leaf 0x1e61cc31853) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x17a2c4568a5) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1d239c54869)) (.fork (leaf 0x10e195) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x121892)) (leaf 0x1762cc5583b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 96 [94, 92, 128] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 2 (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(forced h 2 0 (by decide))⟩,⟨(bitC h 17 1 4 (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(prev h 3 7 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(conC h 6 (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,⟨(bitC h 24 1 1 (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x3883906a0cc19031442044)) (.fork (leaf 0xe61ac31843) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x17a2844e81d) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1ba36c6589b)) (.fork (leaf 0x102a03) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1762d459893) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1b635469853)) (.fork (leaf 0xe21bc3582f) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xa611421803) (leaf 0x14620c11803)) (.fork (leaf 0x1722a452889) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1ce38c63867)) (.fork (leaf 0x16625c49883) (leaf 0x13d84a))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x11f80e)) (leaf 0x1822e45b8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x19a32c4684d)) (.fork (leaf 0x1d21a433865) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1121fb)) (.fork (leaf 0x340380600a113c26048020) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ba36c6689d)) (.fork (leaf 0x19a2444688b) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x1a61cc2a853) (leaf 0xb4d62234)) (leaf 0x1ea2e45a835)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0x1ea1d439865) (leaf 0x107607262))) (.fork (.fork (leaf 0xd214424809) (leaf 0x720dc1a833)) (.fork (leaf 0x15e2ac5388f) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x7a0d412815) (leaf 0x2023c4748d1)) (.fork (leaf 0x13225c4a889) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x10315d) (leaf 0xd45a1246)) (leaf 0x1fa2f45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(low h 98 [100, 102, 106, 114, 66, 34] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(bitC h 60 1 2 (by decide))⟩,⟨(low h 80 [79, 76, 72, 96, 112, 16] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 105] (by decide)),(inc h 1 3 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 18, 10] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(bitC h 45 0 1 (by decide)),(inc h 10 3 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1fe2fc5789f)) (.fork (leaf 0x1021842e859) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1f63cc71873)) (.fork (leaf 0x13e2744d88b) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x1f23646b8d5)) (.fork (leaf 0xf21dc39837) (leaf 0x133836))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xda1ac2684b)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x1518f2))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xde1ac3182b) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x2023c460881)) (.fork (leaf 0x16a2b4548a5) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1be36c6b85f)) (.fork (leaf 0x15e27c4788b) (leaf 0x124e42274))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xbbd702de)) (leaf 0x17e2e45b837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1a232463889)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x102139) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x14227c4781f) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1f636c6989b)) (.fork (leaf 0x18622c41803) (leaf 0x13683c))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x1e62ec59893) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1aa34c62855)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xca15424845) (leaf 0xea1541a815)) (.fork (leaf 0x1762bc558a3) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1aa2d44e895) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xcad8e240)) (leaf 0x1f62f45d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 111 [109, 107, 47] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(prev h 3 3 (by decide))⟩,(up h 91 [92, 95, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(bitC h 27 0 0 (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 7 5 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1aa324628c3)) (.fork (leaf 0xd619c31843) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x17a2744d895) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1be3746d8cb)) (.fork (leaf 0x1021e434859) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x17a2d44e895)) (.fork (leaf 0x16e2d4598a3) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ae35469853)) (.fork (leaf 0xfa1b43284d) (leaf 0x12e82c))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1622a453889) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1d239c638a7)) (.fork (leaf 0x13625449883) (leaf 0x12c651278))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xc357f2fc)) (leaf 0x1722dc5a8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1da334658c5)) (.fork (leaf 0xe21a433865) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1c22844e891) (leaf 0x14ee9628c)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x19623c45883) (leaf 0x138840))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xb2d5e2ba)) (leaf 0x1ea2e45a8a5)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xfa1d439865) (leaf 0x105e04262))) (.fork (.fork (leaf 0xa212422809) (leaf 0x7e0ec1782b)) (.fork (leaf 0x17e2c45788f) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0xea0d419815) (leaf 0x2023c4778e9)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x140850))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xd259d338)) (leaf 0x1822f45a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(prev h 5 4 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 102 [101, 98, 118] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(prev h 0 6 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 10, 58] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 9 6 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x18e31461883)) (.fork (leaf 0xce19431823) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1b62744d81b) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0xbe07c0d817) (leaf 0x1f23646b859)) (.fork (leaf 0x106a0b) (leaf 0x10de14426))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x2023c440871)) (.fork (leaf 0x1622bc54831) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1c234466851)) (.fork (leaf 0xe21b435865) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x6604c)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x159eac556)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1e639c718c3)) (.fork (leaf 0x14224446889) (leaf 0x128649276))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xbfd782ee)) (leaf 0x3d85f0b71642984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1d236464889)) (.fork (leaf 0x1ce1bc34867) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x2023e46c8b9)) (.fork (leaf 0x14227c4e891) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x19224444809) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xe214427849) (leaf 0x1be36c6b8d3)) (leaf 0x17a2d459835)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1ea35462855)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x1422741081d)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x3d83f0780ed1d43906606c)) (.fork (leaf 0x1ae2644b893) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xced96242)) (leaf 0x1f62ec5583b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 47] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(prev h 4 4 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 90 [89, 94, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(low h 118 [117, 120, 114, 126, 102, 54] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 8 6 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x10f1c5)) (.fork (leaf 0xd219431825) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1f23dc798d7)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x1021fc3b83f) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x1f636c5d89b)) (.fork (leaf 0x1762dc598a3) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xde1ac2782f) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x15222414809)) (.fork (leaf 0x1d22e454889) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x107131) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x13a2644a893) (leaf 0x13065927a))) (.fork (.fork (leaf 0x109159) (leaf 0xc758723e)) (leaf 0x1722dc54839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1ba3446684d)) (.fork (leaf 0xf21a432829) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1c629451883) (leaf 0x15269d28e)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x1ba3546689d)) (.fork (leaf 0x15a2744888d) (leaf 0x1398c2))) (.fork (.fork (leaf 0x2a43483905a0ac14c21012) (leaf 0xb6d66234)) (leaf 0x16a2944a835)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0xf21d42a835) (leaf 0x10960b264))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1722dc1c837)) (.fork (leaf 0x1de2bc5582f) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1f63d4798b3)) (.fork (leaf 0x1422644a889) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0xd5da4346)) (leaf 0x17e2ec5b8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 3 (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(bitC h 43 0 4 (by decide)),(inc h 6 5 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(low h 41 [43, 45, 33, 57, 9, 105] (by decide)),(inc h 1 7 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 121 [122, 125, 89] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(prev h 10 6 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xfe17c2781f) (leaf 0x124898))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1722844c889) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0xfa1d42a835) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xb613425843) (leaf 0x20230440841)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1da3346284d)) (.fork (leaf 0x1d21a432829) (leaf 0x12b826))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x2023fc60881)) (.fork (leaf 0x1c62cc51883) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1fa3746689d)) (.fork (leaf 0x19a2b44e88d) (leaf 0x12263d272))) (.fork (.fork (leaf 0x108153) (leaf 0xb8569236)) (leaf 0x3d05e0b816a2c852094))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1ce324638c3)) (.fork (leaf 0xda1a432825) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1be36c6585b)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x114621440))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x1de39c578a7)) (.fork (leaf 0x1e62dc598a3) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1e635c698c3)) (.fork (leaf 0xde19c2782f) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x13a2340e80d)) (.fork (leaf 0x1762bc568ab) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1aa2744a893) (leaf 0x13e84c))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0xc8589310)) (leaf 0x1f22e45b839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(bitC h 40 0 3 (by decide)),(inc h 2 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(prev h 6 7 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x19631c61883)) (.fork (leaf 0xd619431823) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1b627c4d88b) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1021e43b875) (leaf 0x134838))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x2023fc4087f)) (.fork (leaf 0x1822c4568a9) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0x104117) (leaf 0x1a233448851)) (.fork (leaf 0xda1ac3284d) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x79072)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1d239c718c7)) (.fork (leaf 0x16228448889) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xc157b2f4)) (leaf 0x3d85f0b816e2c84b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1b63346588b)) (.fork (leaf 0x1ce1a433827) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x14227c4e821) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x1922a444809) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x1ee3cc738e3)) (leaf 0x16a2cc4a835)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x103e00260))) (.fork (.fork (leaf 0x109147) (leaf 0x15a29416825)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x1686c9590)))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0x1161ed)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x122894)) (leaf 0x1822f45d8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 1 (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 4 7 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(bitC h 53 1 4 (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x2023045f8a1)) (.fork (leaf 0x1021842c851) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1e638c69873)) (.fork (leaf 0x1762744d893) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1c23646b899)) (.fork (leaf 0xee1cc33837) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x20238440861)) (.fork (leaf 0x1622bc56891) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x85)) (.fork (leaf 0x1131a5) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1be35c4f85f)) (.fork (leaf 0x11018f) (leaf 0x125e44274))) (.fork (.fork (leaf 0xba1642a815) (leaf 0xbd5732e4)) (leaf 0x17e2dc59837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1a232462889)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1ee39c5b877)) (.fork (leaf 0x13e25c4781f) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1f636c6585b)) (.fork (leaf 0x18628c41803) (leaf 0x11762726c))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x10d1b3) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1b235462895)) (.fork (leaf 0x1e61dc39853) (leaf 0x1308b0))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x4207c0e81b)) (.fork (leaf 0x15e2ac4582b) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1d239c64869)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x121812)) (leaf 0x1f62fc5d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(forced h 1 1 (by decide))⟩,⟨(bitC h 17 1 3 (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(prev h 3 6 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(bitC h 24 1 0 (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 85 [87, 69, 21] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1aa33462845)) (.fork (leaf 0xe619c31823) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x17a2744d81d) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1be3746d85b)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x11161b434))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1be35c4f897)) (.fork (leaf 0x1762d4598a3) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1b635469893)) (.fork (leaf 0xe21bc3584f) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x12620c09803)) (.fork (leaf 0x1622a452889) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ce38c638a7)) (.fork (leaf 0x13625c49883) (leaf 0x12de54278))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xc4d82302)) (leaf 0x1722dc5a839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1da3346584d)) (.fork (leaf 0xd219c32829) (leaf 0x12a824))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x110a1f)) (.fork (leaf 0x1c22844e821) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x11e635270))) (.fork (.fork (leaf 0xe615429813) (leaf 0xb4561234)) (leaf 0x1722d44a835)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1b235c63897)) (.fork (leaf 0xea1cc32835) (leaf 0x106e06262))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1622bc1882f)) (.fork (leaf 0x1de2c45788f) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x2023c4768d1)) (.fork (leaf 0x110197) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x2b83703e0600ba1682a01c) (leaf 0x123896)) (leaf 0x1fa2f45a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(prev h 5 7 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 1 2 (by decide))⟩,(up h 90 [92, 74, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(low h 46 [45, 48, 42, 62, 14, 110] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x17e2dc5783f)) (.fork (leaf 0x1021842f851) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1f63cc718b3)) (.fork (leaf 0x13e2744d893) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xf21dc39867) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xde19c27847)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xda1ac2582b) (leaf 0xf15db256))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x2023c470881)) (.fork (leaf 0x15a29451825) (leaf 0x155ea4290)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1be36c6b89f)) (.fork (leaf 0x15e27c4888f) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xba15429815) (leaf 0xba56d236)) (leaf 0x1ee2fc5c8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x19231c62889)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x14227c4b81f) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1b634c6585b)) (.fork (leaf 0x14622c41803) (leaf 0x115623444))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1e62ec598a3) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1e636c69893)) (.fork (leaf 0x1021c434851) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xca13424845) (leaf 0x13a2540e815)) (.fork (leaf 0x1762b45588b) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1e23a473869)) (.fork (leaf 0x1aa2d44c895) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xca58d240)) (leaf 0x17a2ec4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 95 [91, 87, 31] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 53 [54, 37, 21] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 82 [81, 86, 18] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(inc h 2 7 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 7 4 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x19a324628c3)) (.fork (leaf 0xe61ac33863) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1422744d895) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1be3746d8d3)) (.fork (leaf 0x1021e43a869) (leaf 0x110619430))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ae35469893)) (.fork (leaf 0xda1ac2682d) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x640a813024043084)) (.fork (leaf 0x15229c52889) (leaf 0x15d6b3564)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1de3a473867)) (.fork (leaf 0x12e25449883) (leaf 0x12be50278))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xc357f23c)) (leaf 0x1822e45b8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1a23346584d)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1822844e891) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x13623c45883) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xb615429843) (leaf 0xb255d2b8)) (leaf 0x17a2e45a835)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xf21d439835) (leaf 0x105603262))) (.fork (.fork (leaf 0xd212423809) (leaf 0xda1ac1682b)) (.fork (leaf 0x1622bc5388f) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x114a27)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xd1d9c336)) (leaf 0x1fa2f45d8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 5 4 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 102 [101, 104, 38] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(prev h 0 5 (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(prev h 9 5 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x108a0f) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xce19431843) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1f23646b899)) (.fork (leaf 0x101177) (leaf 0x10de14266))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0xee1cc33863)) (.fork (leaf 0x1e22c4578a9) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1c234466891)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x5b036)) (.fork (leaf 0x16e2bc548a7) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1a224447889) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xbf57723a)) (leaf 0x16e29c4b837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1d234464889)) (.fork (leaf 0xde1a433847) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x2023e4748d9)) (.fork (leaf 0x14227c4e899) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x15224444809) (leaf 0x118629450))) (.fork (.fork (leaf 0xc214427849) (leaf 0x1ea3cc6a8d3)) (leaf 0x17a2d459895)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1ea35462895)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1da2f4568a5) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1da3345686d)) (.fork (leaf 0x16e2644b893) (leaf 0x13666527e))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xce595242)) (leaf 0x1762ac4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 3 (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(bitC h 58 0 0 (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 4 3 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 29 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 90 [89, 94, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 106 [98, 122, 74] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 86 [82, 94, 118] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 8 5 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x10e1c5)) (.fork (leaf 0xea1a432863) (leaf 0x12789e))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1f23dc798e7)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1f63746d85b)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x1be36c4f89b)) (.fork (leaf 0x1e62d459893) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1b635c698c3)) (.fork (leaf 0xfe1bc3584f) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1322240c809)) (.fork (leaf 0x1d22c454889) (leaf 0x1606b9296)))) (.fork (.fork (.fork (leaf 0x2602c02003105c0b014010) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x2b03603c0600b215824018) (leaf 0xc6d8623e)) (leaf 0x1f22e45b8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1a23346284d)) (.fork (leaf 0xf21a432849) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x16629451883) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x19a2b44688b) (leaf 0x139842))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xb6565234)) (leaf 0x1ea2d452895)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0xf21d432835) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xee1cc1b833)) (.fork (leaf 0x1de2bc5588f) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1f63d4798e3)) (.fork (leaf 0x1b22644b889) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xd5da4246)) (leaf 0x1822fc5b8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(bitC h 33 1 0 (by decide))⟩,⟨(up h 50 [49, 52, 58] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 50 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 24 [23, 22, 20, 32, 8, 88] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(inc h 6 4 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(inc h 1 6 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 87 [85, 71, 119] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(inc h 10 6 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x17e2dc5789f)) (.fork (leaf 0x10aa13) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1f63dc79873)) (.fork (leaf 0x1b22e44c889) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1ea1d432855) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xda19426845)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1ba3344684d)) (.fork (leaf 0x10a169) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x2023f460881)) (.fork (leaf 0x15a2a4528a3) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x19a2b44680d) (leaf 0x12363f272))) (.fork (.fork (leaf 0xb215429815) (leaf 0xb956b236)) (leaf 0x1722dc59897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182301601c02003405004) (leaf 0x1ce35c638c3)) (.fork (leaf 0xea1b432845) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x14227c4b88f) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1f637c6d85b)) (.fork (leaf 0x20220438841) (leaf 0x114e22442))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x17a2ec568ab)) (.fork (leaf 0x1e62dc59893) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1e635c69853)) (.fork (leaf 0x1021c437869) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xca15422843) (leaf 0x7a0d40e815)) (.fork (leaf 0x15e2b45582b) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1e23a4738c9)) (.fork (leaf 0x16a2744c895) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x120890)) (leaf 0x17a2ec5989b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(bitC h 51 0 4 (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(inc h 2 5 (by decide))⟩,(up h 91 [92, 89, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 22, 70] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 50 [54, 58, 34] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1c632c61883)) (.fork (leaf 0xe619431843) (leaf 0x12689c))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1b62ec4d893) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1f23646a899)) (.fork (leaf 0x1021e43b859) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1822c456891) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1ae354698c3)) (.fork (leaf 0x1da1b435865) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x610a212422843084)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x15ceb2294)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1d239c71867)) (.fork (leaf 0x1a22c448889) (leaf 0x13c848))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x11e88c)) (leaf 0x2f85c0b71642984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x10f1cb)) (.fork (leaf 0x1ce1dc33847) (leaf 0x1298a2))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1c22844e899) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1c23746d8d5)) (.fork (leaf 0x13623445883) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xb155b2b4)) (leaf 0x17a2e45a895)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xf21d439865) (leaf 0x131832))) (.fork (.fork (leaf 0xa212423809) (leaf 0xee19c1b827)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x7a0d419815) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1ae27c4b893) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xd159b244)) (leaf 0x17a2ec5a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(bitC h 36 1 1 (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(prev h 0 3 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 10] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 9 4 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x2023045e8a1)) (.fork (leaf 0xd619c32863) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1e634c59873)) (.fork (leaf 0x1762744d88b) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1f23646b8c9)) (.fork (leaf 0xfe1dc33837) (leaf 0x10d613266))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xea1cc32863)) (.fork (leaf 0x1622bc56831) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1e2344668c9)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x87)) (.fork (leaf 0x15e2a4538a3) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x2023846c8d1)) (.fork (leaf 0x14224447889) (leaf 0x126e46274))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x11d80a)) (leaf 0x16e2cc4b837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1d232462889)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1be27c4b81f) (leaf 0x14b68f28a)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1f636c4d85b)) (.fork (leaf 0x112a23) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1b235c6a8d3)) (.fork (leaf 0x1111b3) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1ea3646a895)) (.fork (leaf 0x1e61cc31833) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1622b45288d) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1e23b4668ad)) (.fork (leaf 0x10f195) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xcd593242)) (leaf 0x1762cc4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 96 [94, 80, 128] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 13] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(conC h 8 (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,⟨(bitC h 24 1 2 (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 8 3 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x3883906a0c818a30842044)) (.fork (leaf 0xe61ac31823) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x17a2744a81d) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1ba36c6585b)) (.fork (leaf 0x104a07) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x14227c4e89b)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1e6354698c3)) (.fork (leaf 0xde1ac3384f) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x18620c21803)) (.fork (leaf 0x1d22a452889) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1de39c63867)) (.fork (leaf 0x16626c49883) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x11f88e)) (leaf 0x1822e45b899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1da344668c5)) (.fork (leaf 0xe21a432849) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x2023f47d8bd)) (.fork (leaf 0x10e1a1) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ba36c6685d)) (.fork (leaf 0x15a2744688b) (leaf 0x11f637270))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xb5563234)) (leaf 0x17a2d452895)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1be35c63897)) (.fork (leaf 0xea1cc2a835) (leaf 0x10760740c))) (.fork (.fork (leaf 0xd216424809) (leaf 0x7a0ec1a833)) (.fork (leaf 0x17e2bc5588f) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1422644b889) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x10815d) (leaf 0xd4da2246)) (leaf 0x17a2b44e83d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(low h 98 [97, 100, 106, 114, 66, 34] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(bitC h 15 1 0 (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 1 4 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 18, 90] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(bitC h 45 0 3 (by decide)),(inc h 10 4 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x17e2bc4f83f)) (.fork (leaf 0x1021842e851) (leaf 0x12581a))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1f63cc69873)) (.fork (leaf 0x17627c4e89b) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1b235c6a899)) (.fork (leaf 0xfe1dc39867) (leaf 0x1338b6))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xde1ac2784b)) (.fork (leaf 0x1622bc568a9) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x20238460881)) (.fork (leaf 0x15a2a452825) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x125643274))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xbc5712e0)) (leaf 0x1722dc4b837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1b232463889)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x128820))) (.fork (.fork (leaf 0x104139) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x17e2844f81f) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1b634c4d85b)) (.fork (leaf 0x14624c41803) (leaf 0x1368bc))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1f63cc5d8b3)) (.fork (leaf 0x3643c85d0b616628849032) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x1e61dc3a873) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xca15426845) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1762bc5588b) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1aa2744a815) (leaf 0x133e604be))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xcb58f240)) (leaf 0x17e2ec5983b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 95 [87, 79, 31] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 82 [84, 86, 18] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(prev h 3 4 (by decide))⟩,(up h 91 [92, 75, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(bitC h 27 0 1 (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,⟨(low h 89 [91, 93, 81, 73, 121, 25] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 7 6 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1aa334628c3)) (.fork (leaf 0xd619c31823) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x13a26c4a81d) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1f637c6e8db)) (.fork (leaf 0x1021e434839) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1ba3544e895)) (.fork (leaf 0x16e2d459893) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1b6354698c3)) (.fork (leaf 0xda1942682d) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1722a453889) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1de39c718c7)) (.fork (leaf 0x16625449883) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xc3d802fe)) (leaf 0x1722dc5a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x19a32c6288d)) (.fork (leaf 0xf21a433865) (leaf 0xeadce252))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x3f43f87e0fb1e43a85d07a)) (.fork (leaf 0x14227448821) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x15626c45883) (leaf 0x1388c0))) (.fork (.fork (leaf 0xb615429813) (leaf 0xb355f2bc)) (leaf 0x1722d452835)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1be3646b8c7)) (.fork (leaf 0xfa1d439835) (leaf 0x105e04406))) (.fork (.fork (leaf 0xb212422809) (leaf 0xde1ac1782b)) (.fork (leaf 0x1de2fc588af) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x2023c4778d1)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x1408d0))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xd2d9e33a)) (leaf 0x1822f45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 109 [110, 111, 125] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 115 [113, 119, 99] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(prev h 5 5 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(low h 125 [126, 127, 121, 117, 93, 61] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(prev h 0 7 (by decide))⟩,(up h 90 [92, 82, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(prev h 9 7 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x19631461883)) (.fork (leaf 0xe61ac32863) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x17627c4d893) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1b235c4c859)) (.fork (leaf 0x108177) (leaf 0x10e615266))) (.fork (.fork (leaf 0xba14426845) (leaf 0x2023e440879)) (.fork (leaf 0x1822c457891) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1e234466891)) (.fork (leaf 0xe21b43584d) (leaf 0x12d82a))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x6704e)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1e639c718a3)) (.fork (leaf 0x16224446889) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xc05792f0)) (leaf 0x3d85f0b816e2984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xee1a433827) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1822844f89d) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x15226444809) (leaf 0x13783e))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1ee3cc6b8d3)) (leaf 0x16a2cc52895)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1ea3544a855)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0x14227c1081f)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x14d8ea)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x10e1ed)) (.fork (leaf 0x16e27c4c897) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xcf597242)) (leaf 0x1f62ec4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(bitC h 58 0 3 (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 4 5 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(bitC h 53 1 0 (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 8 7 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1151c5)) (.fork (leaf 0xea1b434865) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1f23dc738d7)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1f637c6d8cb)) (.fork (leaf 0x1021fc3783f) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xde17c27847) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1762dc59893) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1b635c69893)) (.fork (leaf 0x1de1bc3584f) (leaf 0x12f82e))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x19222424809)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x160eba572)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1aa2644a893) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0xc758730c)) (leaf 0x1f22e45b899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1da374668c5)) (.fork (leaf 0x1d21e434865) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x2023fc78881)) (.fork (leaf 0x16629c51883) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ba3546685d)) (.fork (leaf 0x19a2744888d) (leaf 0x12163b272))) (.fork (.fork (leaf 0x2a43483905a0ac15029842) (leaf 0x11b806)) (leaf 0x1ea2d452835)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0xfa1d432855) (leaf 0x10960b414))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x820fc1e83b)) (.fork (leaf 0x17e2bc5388f) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1f63d479873)) (.fork (leaf 0x1722644a889) (leaf 0x13be70280))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xd65a5348)) (leaf 0x17e2ec5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(bitC h 33 1 4 (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 109 [111, 101, 125] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(prev h 6 5 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 102 [98, 110, 118] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 45, 33, 57, 105] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [29, 30, 31, 32] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(prev h 10 7 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xcb61538d8486570a9c6c14321854e360218fc2a71afd094e1298c9c8637094c64d430984a63262183c253192d0c0e1298c9484c3098464742f784c2323217ac26119150bce1308c8885e30984643426984d231c2177c26918dd0bb61348c6c85d709a463542e984d231a2173c00b18c10b9613b8c0a85c709dc60442e184ee301a16fc27718090b760728be884df09bc5ec42d184de2f5a138c271179509e61388bc884bf2eec13c825f17590b0e13c8ba885772a4c41b42b995261a42050ca9501410ade51785cd0f050ad617f8498856712fc157c69d0e150ab6387868d0dc9011e023820a855708642e288b30b750aa66cc88491b350a9e6bd80011af90a963d587ad0f5e1ec410882999136227c5574297953e01441a6802902610a1e15186a70f3d00960968025026506a60d486e684eb1b9459286e284db2f845f180918b9e0244550426998ca088c633426199061aa4642425b98e62b8c63a42558d8e3282129cc910452324a08dcc51189e309456e410f821e30ea005c00b189630ec127800b04ca09dc625811b17f6302c60e800b04ee0394625811b189a30cc61a8c25183230241438bf8849f303c56d8c10823730ec5f88ad117e5002e14b811b04ee30341328bff04ea2fbc1378bdf04aa094c12d826104d2093c0058f571eaa2dba005c00b16f9093e1278b8a84d309a45ca426184c22e8a12dc25b1765094e1298bc284ab09b45e8411b84ee0994072826f04e230846118c0f1822302c5fd8bfd17e22fac5ec8bcb0236097c12a8bab175a2e9c5cd80e71731046e5dd811b17690a5e13b826501ca30dc61c8c25050a30746058bfd050f2fa45f08acb17c50a166128c0f15ae304213cc279172e08545cc427984aa2e6a13bcc01044e300a132c0e504ea2fb2072c27704f2099412f8255177a2efc5db8bab175a2e9c5cd80e5173109e61388bcc84ef09bc5ed427584ea09c41368bce84eb09bc5ee4271978a000c5e3426f97a608645ea426d84a609945e0425384b6094c5d8425b84c2096c5d0426184d209845c9426984d209b47aa8f5316d909b60058b7a84d3093c5c4426584a6097c5d7425384b6094c5cf425b84c2096c5c8426184c209947a98f5116d509960058b7884c3093c5c3425f84a609545ce425384b6094c5c7425b84b6097c7a88f4f16d1097e0058b7684b7093c5c2425584a62e3412a825b1e9a3d2c5b2425b80162dca12ac24f1701094e12982551e9e3d345b3425580162dd2129cb83049f2a545bf400b95222dc2004c0091646002a11fc0091642002a117c009163e002a116c009163a002a115c0091626002a003c0091606002a002c005157e001a114c005157a001a113c0051576001a001c0051572001a000c001156e000a111c001156a000a10cc0011566000a10ac0011562000a108ca9715262aaa107ca9515222aa2106ca93152e2a9a105ca91152a2a92104c00b151e00220fcc00b151a00220fac00b151600220f9c00b151200220f8c00b150a00220f7c00b150600220f6c00b150200220f4c00b14fe00220f3ca790015078e52e800a83b7296c00541d794b2002a0eaca570015071e4fa800a838327cc00541bd932e002a0ddc85d000d06e642d80068363216400341ad90ae001a0d5c855000d068e4298006833f2144003419d909e001a0cbc84d000d064e42580068323209c001418d9046000a0c5c81d0005062640c800a830f205400541859022002a0c1c6bd000d060635d800682ff1ae4003417d8d6e001a0bdc6b5000d05e6359800682ef1ac400341758d5e001a0b9c6ad000d05c6355800682df1a0400141678cf2000a0b1c607000d0586302800682bf180c003415d8c02001a0adc5ff000d05662fe800682af17ec00341558bf2001a0a2c5f7000d050e2fa8006827316dc00141298b56000a08ec5a7000d04662d28006822f168c00341058b42001a081c59f000d04062ce800681ff166c00340fd8b32001a07dc597000d03e62ca800681ef15c400140f58ade000a078c56d000503be2b5800281d315a400140e78ace000a072c5650005036e00385630009034e00385610009033e003855f00090336003855d0009032e003855b000902ee0038559000902e60018553000102de0018551000102d6001854f000102ce001854d000102c6001854b000102be0018549000102b629e8008815714c400440a98a5e0022052c52d0011028e2958008813f14a400440998a4e002204ac5250011024e2918008811f131c004407b8822002203bc40f001101d6206800880e70bdc002407185ea0012037c2f3000901ae177800480d30bb4002406785d20012032c2e70009018e172800480c30aec000405f8572000202ec2b70001016e15a800080ab0ab4004405385560022027c18d000901360c58004809706240024049830e0012023c15b0001011605d8004808702e40024041816e001201ec0b5000900ee0598004807302c40024037815e001201ac0ad000900ce0558004806302a4002402f80ea0002016c073000100ae0378000805301ac002402780c20012012c05d0009008e0028027000d00860028025000d007e0028023000d00760028021000d006e002801f000d0066002801d000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x1c5c66946098846082a303c0090a850abe38782ae82e70e040b98713042118164908927155d17be2f78bb885c30b8462144ab89563c72301c4ab1e3518061708c4484db09b45f245bf8b7e2fd22dac0e1039616d2103c20315ca081a2ffc169009e08121accded06b237ba2dac21906de16d215dcd230f6634920c5caa105a6062c0c982ba8bfb38fc4888e408bf7348c3dc8d248bf325d42b0895b10c608322fbc315061e256a0dbc721036e08442fac005041d17ce6b082a31abd17c66988d231a4a2bf225fc4bf153d16761c784e48ae72a7c17e84010b390ed6167850508990d2e4868909155d0b9e278844c85c717ac1e242dd8af6222a0efc1e103be082a142c6a70e0509de0b6856a84d3040408c888884cb0ed44888aa084c30d2c54f425b883e128c2264253842a15ca087c69f0f5a1e82084c8b3115e0832072cded06d237ba005c25b0be2094c130826f190209a417182dd00160394132827718c2313c6318c0f050a04246088c5117c618aa084cbe917fa043c6078c4f02122fc2087cc0b17f2302460f8c33021e311a16ec2dd18320b9c08d8c2e85c70b9c08d82e3186631240058c628be30954655425b997a32ec2f8825b195917c61378c7d05ee0c6c177c255195109be17785f105c2312413782e3186917c662f82e1188630ec62e8c5115be313a170c26f186230bc142827184be3052137c25f05ba306a12fc2e10be217cc13782710bde097a2f9c26d17cd17c62df8bf68bdf2ed402c8bb68bb335b40038d6e8baf369c0028da88bab36d418a8db68ba739ec4c68e7889eb3bb42538eee895712ac78c84f51e2d12ae2558aa28ba33ce411f8f3a85cb3d040048f4285c70b7460f82e50b7e09945fd42dd85c6174413682dc8ba316fc5fc45cf8d4e1ff43d245bf97e217b45f945b9989e31442dbc66f0cd20842205c6a70ffa102a2dac08500f116ce4ba8aa31432256c43184688b632a8c5108a23119211a22d7c227041d16b62be86e68b571a7438445a98b8e1e0a2d3cecd08f23b3a2d2c60d0aee15ca2d1c8b90b8616ea1d9c3b30419168608e821082e71c0c0b987068b3f2a8c50c8b5b14410ad625b82b489bf137c551459d953e0ccc107805107ed166e32e82108b330dfc107803f020d165e0e1807888e31294210844c886f11c4239820e886b10dc21a820a8b2b22644518210862b0c5454f459391c62a822c8c4f1083e13922c7c905082223ea2c3c235041d15c63338aae8adf258459e89628adb1c7c557456b84022b1c102405980b22a7a2b4c6710ce62aba2b3c5c30c75102646584088acb1cfc39e856390c208322b0c8c910c2256a2afc6151196256a255cf171e3212ac5188aa08abb1eec3da8aae8ab7247c48c82108ab3271c4e68aae8aaf14e422f8143028a18e21a4c349153d155666b8cec8aa7348c11c8d248aa320bc474454f906208422a6c905166623fa2a5c8eb1541103e20f840e8a93241459a89028a8f201c2f28747090d151630a88cb12c1150638786c10d0e1b8a29fc6a10f3914f62de840c8a73057c0ad86388a6f11fc55644bd8de61bec37042b3897a0aca299ca43072a26f2298cf01045a3c0a208c157082114be7668ecf13a62754108452d842220c4475452b93160e9a294c807101604c2293cacf026114967088e268a473a1c1158e888a3b3c8c28e451f883e137224dc49b1e59147624d8f2a8a2b184431e45078d821a8c1e1450394ce29f227ec6eb0dea1b9a263c419098d13a60d681b9111113560c98197111105e637081790dbd134e4dd8b63137d10760ae841d0421133e54f84b70695132e30585ba899306040be86dc883b10740d88888898f2a8c289840e890b293c24244c594860e9c1e3815d0421130e30d8a6d12bd10760ae841c89831c3c34386e689731c4438544b58e221c5455744759d9a11d476744b18dda1bdc37044ab9e2e141c78c449f92362aba24dcf27045e3ca224bc861119220ac41444958d4e26e2249c807090d12463a6874b0419123e1ca8a18890f2914242c6a70f39118e462846288d722f41e28a47078e1e8c0ba821088d31d1c3a1820c88cb185431d44639186083222fc7a7169a1e7a22ec15f02f6084222dc703168a1c1222cc63b166e18e222bc1610421110621c86890d1a083410888611056222a21cc6df168a1b72217c4511612114a207caa3038a103a20ec1ab0421104e4818b5f11f910460dd821086031fa4180438b87162a82207c4f309c1103646587470c2a16ea205c741148a1e72204c8c904190fde54f834d16160d221a6c34d153d0fd63a08aa287e708bc29943eb905e222a180c9750c3618ea050c5ed01410bee18082fb04150f7e2268455009611c410743c98b021c4c37343c791f6067448043c5948e1e721e1c2230e721a2434243c18502073413943b38d461c0a1d6c84711f50e9e4818b5312010e7636083828737298451689d914f50e665518a2914760e5e5518a2116c228721cac99d133e08321c9c98713122aba1c4c90b07110e3e1bb837904150e3651f8845139a26ea1c5c37d11ce0e26487821087071a8c4cf868487031c345a1870686ff04ec09e820e86fb2a8447181ab11cd0dd61b7836b04150d761b9837104150d0e25f8498867310042028337914a257a199c35106ae083a198c219073a0e3c03c432f9e923d62153c2a71b0d) (ReplayFast.packedGroup 6 0x5dc3d245cb91160414449452d95420e2c1c485cb0a591f6e2bf865d0c811f561c48211106219fa3e7caa3039a1f2627b84dc8f8f179c17647bb92fa160c3dac5cd0fe218ea3d9c4b3093a1262149c27d052609ca3cbc6a70bd6293c3ce478d8fd21db23c5c0dd053604b23c4c119020a18f23bec69f0f491db636187e08d9f15e412946cd8d9e1b341064769832a082a3b3c57b04a51d8e2e4865b0c7d1d8657784988c131084304475d954213dc04283a088670b1c15e4431886610c410543ef811a0e8218cc3ef12fe2a820c8c3170632082a0c6c18d032226e238ecaa112d6164a1cdc24703f90ad62518417056908fe4b9823f0fe60e6a378cea91d851afe7548ebc86433a6c73783208d7b391472c46bb9c3638d235cce1b1c5d1ade6f98e088d6b0aa46ee46b39b9237722eccdc91bc517562ec85d48d6334a469e46af9a52350a356c2f11a251aae67e8d128be733f468c425584aa33b22edccb1199106de0db8cc28baf32c466145d18a7a1afc72d453d863e1af4723431f85e61aec71842f385e61ae470e42f385a21adc70542d185a217cc6fa42d18552175c6ef42a985520b44179831f1b210aa61548dca85a314f416886b51aa914f629a86b31a7d14d618186b11a550c0e17886af1a290bc617886ad19fd0bc612a86ab19dd095612a830319b109560db82f1198906de1748255196506d638e81b5036d14c610c85db0a7913d63f9823f12f6276451b8a7a880f265441f43bd880e0ef2053c407014d093629a824c84bf097c378427984be30fc13c85d118ad0ba612f82e90a623102255c4f5095517be2f784aa8dab13d436a475b8bde1b523accec91db91d5e7658eda8eab3b2476d47539d463ada3a8cea31d691d3e732832c8e9b38f472947499c76394a39ace3d1ca11cce71d8e508e53384471447279bd237fa38fcdeb1c011c6e1848dd4854f352415347199a960a9a382cd211a691bf668f8d348df7348469b46f799ea3422005c00b19c91bd60058ce28de330fc174425f8de2097c60b46f1982630b2172cf3105c90c6e79782e485ef3cc479a42ef9e5e3cd2063c0c719990b0e0638cca8017031c0058cce84df0b0c65a40c78de20bbc18d82f7018e09bc63f46f1858632e236bc2c3196d0b9679982e489373c9424d44ab9e2a12aa36acf130955180e78886028d933c3c30144f59dd613d22f7cee909e9174e77285ee8b7f3b842df432d9cee0cb2195ce750655148e73985230ba63a02291c5231d1d1afe72186bd9c5a1aee70c86b99c0e1ade6f885f39bb6175e1548dc68613365c18443079b2a0c1a17acd9305e917566c782f285530c7c2ea85d71b1a0aa46ce45d78bae36aa2eac5d51b710a9e6ae82a685d7356417542df9aae0b7a2eccd5305a10c7e35a831f0bb235442f98d628bb317646b846b59a761ace69386b19a221abe67d86ad99d61aae66a830399820bc612a8cae85d3315413c42558ba2095418182f118ee314c174425584aa328a2e8cc3d0a63304c614426d974e09b2197cba504d90b9619782e50ba23cfa172c2e51e8d0cbe19785310ba23cf2298c2e51e8913d62988eff09ea3bd2298c5311e1117be2f78efd09ea3bca2f7c5311e0d16fe2df8efb09ea3bc22dfc5311e090cb619685d31d090cb62918e9286570cac2e98e828657148c74843218642174c73f43218a463a32184c30906420aa46d243218bae36ca184c5d51b810c1e18383090552368a184c5d71b610c1e2ea8dbe85eb0bd418382a91b410c1e2eb8dae85eb17546de42f385e60bd41548d9e85eb175c6d642f38baa36ea153c2a705e617cc6b542f38bb235e2175c32d05d617cc6b442eb8bb235da16fc32b05be17cc6b342df8bb235d2168c32105a217cc6b242d18bb235ca161c2c30612031c63d82f485870954653427984f20c1c17982eb18f109e612a8ca484db0b7c2df826d05a209e416185ee8d533bdc25f8ef8880b101454f456d921a24242b68388808f12640d380468b2f086404e85968d2709fc0b582048b571c3c2d540798432020403c45ad8e2616b22d2c219017e027403c45a38432168a2b3c2150b49140e3098566892f000424b44cb8432132a206c21908190e0e0048502850f0a6c143422384460e0a1cec2230739093e0d681b9049e13a2155c6270e6a0aaa348c63d165e190a347caed04e5149e29381348a0f267c28340bd844e02f2270c4e11545136e26d8aa289c7138c5514007800e206a1d0c3a115411a1600088288d0708bc52f4681800a217a29dc23f0a7519fe4748aa08cfb239455042bd80020af233dc8e7154119e6115899a873f0e7c55043a387462a821d2c3a515410ea61d48aa0882b08ac20a467784521afa266c21900f10be600282f8845b08b4266406d800601b233ac2230d090ac600382b0868f0d1c54f4673847e29ea1a7c34f153d193e1a28a9e8c9b2874551462f801229f2315ca19154518065118aa28b77287c551454394362a8a26ec4dd15450bb610c85ba85c300242a142718e2a275c371424f96aa223a063c2ed018e316408d8c4f18a2316c3318c3b187e30ac1388c0f01be3042063c60105c230ec1278601018e09c46168c1305be16fc13682d104f217bc1618ba515862e9a127cc251856093c13840c7981e031c608461f9c7e156c720461d861a0c4c105460d92b22d544af460b99a2))) (q (q (ReplayFast.packedGroup 6 0xd8c1b38aac94bf0d9c54f46bd8d7a0c822b1c8630ac52976020820094b7178c3e08a598f462d043d04a57853604ca525c6150b821cbc5104a418b061fdc36f4a3f80de083a51ec437147307fc01d82049467343415d8d171a5924b62c1892c94633b5c2e9495992c62ce44ac48e7945e239a2c3c2330b0d28b6387869b0e150f162f487470789288e45d88bf0419288645f85e905d9287e6918d250bf61f0c55746258c4a286a44dc4a1113517c669985f11a1a345a50ec88d03460474108456192d622c449585610419286e45e898b0c1928663f885ca942f101445e860c924f22c449349f78d8a094e2bb825293eb09e442982108b9725d42c1863c8b4f22c44b7895a8acf1b142b345379d9a3b3c2d3853681830e542e540bf817e030410549ad8902083c4e989ac87cb0f94556497792ee257a4f9c9831d6127c62b0895b10c612421d2cb05074927be2e482108c4f18a4313820c8e3b0234048871c93db04b4569812e93d717b447d49e385fe2a7a4f0caa107522b241d149c393862d0c4de49df80a2149a4eec003041d276e1a4834d097e21244dc49c780a2083a4e2c741148a28924d9c05102691546550896b0aa126b60018210881717b420549a5908e1a124cdc28d03fd266630d897512b5265e0b2844c85230a440ff49958bda04d23e3c20d072a211c4308684856304fc15843018b060c022e5ca43144900ce0988033025906c644985cb03620842310c6210f8d264e522862a8b37196c2cd45b1954629142d8404983fe01241014991827e0504556498f80e6083a28fcaa309e2147a481c4a30769123e5518a45091d1a2e34588e989e6096a472c4f3114520de27b83a0877f25dc20283bf12c5204e5508a2f11d119f655088e50cf91aa635488128bdf1aa42f7474f92061d3a190c83712060c822dfc6a90b7d148e48185228daf0cbc36b45d5906a1752154c32f106a09b41548de285eb20d417a4535865e09b429a8d42860f20d4183471b906a1c6a161c32f058509be197826e818f0cbc06342f384da20d419782f31c5d1ad6136832f106a1ad2356c32f04da1ab2181c32f04da0c0a18fc26d106a0cbc18f42d184da0cbc41a82d11c1106de136832f036d2636136832f0a6a34f212ac32f04da0952174c32f04da0ba208dc32f04da046a178c32f04da0bc468c46f780161bda3adc6a90eb512ae35484aa8dab1aa436a45d38d52174a3a9c8370ea51d4641b87508657240c195432d9206399c1964985906e3a7a4c1c8371d4126063098617041920ce4c1867285a720cc1698aa092ff083c21b82cd089d22de550820d116e20bc2c946cd834a069c105418d8e7a1cfc3fe86a7031a083436680f1050925e633e8b510cf522de45b88b90419239e4b788e692e7348c1238d2492e32a840468505073d259e523893d8bc623fa49dc2810d1d24d652286a70f49198e6288663189d24ce4878145120124b63f886de86ab0a6c061827286a70d4c1aa8aac9257218c493c96b12b521fe282887e924b0d646f089239b863732490cdf71bf20d646e186b291f3126c364851d11f123d627981cd0ad51bd63cf8b490f39002e19786f5124232fc0d988f500152486161800a836706cc65648379d2a109474b432f98e605b463a426d84da16141974835906a20dc55049039cd639a44c248f99e6e0b9247ac26f018d1f563ea8aa08bcb18842f282ec8c47188c2c6876687c70f8c1f68aac9087188c2c68252905720ac421868491b7236c4e048f38c42188c106484192d621020d5c1ab03262412477c1b1032e24123edc65d0afe1f6c475cb2d0c79198632f8661155d23a6550883311cf17342c948e5965e152a265c5e50995238e16388e0834722340d1888a91c30b6415e48df8362065c47f411980e60ee410741058232041431c48db833e26e2467c4e709c9232e387869b0e192326522877c904b209444948c58bd61ea2457c35f041d228e28984e4913f1c3c34682ad16521b9a44dc49d1559223e387821091033b5c76c84751d723b0243fc08d10ad09e669187bd1a49097e25684ff0a75046e12f811b04f121f66e68de0856f1a343f882b6836733440d98cd28adb15b443dc679155d21e61c4854d074e21142f0821090ef1a744e081810e15219e48785e1120121967568ec090bf1f04108485d85de0c6a07ec2850d4e03f2390ccd10e42334a42dccf91a01216634d87a502fe1c2a42bc16b03fd215627984e490a7348c3e08d2490a3055c0a1867a909f058c0ad867a909b05ac22941758f4605d43ce415d8a9605742c9484b852a0a8423648419066172a188c3110616082a41fc1c90396082a41ec58113b6202a41dc689041920e670b8e1e906f36241698d8a906b36244198d8a88df178c48081630f4511b6237846c905b24140ab88fa84fb0a2413e8aac90531a1c33a4827948e17ac17181750f4503f607e870a90471eac4114825965222423bec7ad0ef9208e3d88aae904338dc726481f91e219ea08ec11d01fe1c3240ec4b709310b6e16d82bc90370e24480408f811e2ab240cc6df02061b9240bcb3f0dc120567628ed684cb099410748138eb6174c24d86c905de147418d446d88da2ab2408c7af0421203e36086c5041920366808d16901722345a8888e900b2ba413947f38b02223408e86e08aeb15d412947ed8d361eb43d247df8306) (ReplayFast.packedGroup 6 0x9f613e80590342134400b8011071e23041b88aa100b6017c03080010946126436384bf10e2289c51584c310a21c24353487180c2017c0d08a9f09461b1c13e8059056a126425f85ab06e2230443887130e121a9a438caa112de0e241c5867d0b9208440d6819309a61a9a428c7110e2a0e4a376c00504211b4e043810684fb09f4268805b00c2128c267825a8d170e2456385e3074d15161198204899f012c22a44c392de27fc4f7861912bd0ce63fb86e084fb2a7c19c833300ba017c2678261069a1b4c2a28405097612cc25f81a109a2136400b8011071e23041b8805b00c2000424486c709861a2c20280cb0176000c10783fd01fa0a8c37f8a43018611544bc847b138209f4506899f148209ca345c68b055e2a8415186ed10a225ac536856f0c1a21cc43a88e890a3030c1e0468b954225ac5218ac707122404428814313fe19fc438896289870684030805f00ba2a7c19c833304c2122436384cf069a1b4c2a28405097e134426c801700220e3c460837100b600040cc8aa109862b0c4ff8a0504b61a2c3064ac38b062a844b78a43103e1a74387825b08aa05b44ea86e3138221cc506896291d31f1447486e09483189c30649ef92de27fc502825b12be1a2e0b6861504460832261c4c3054603f2261c58312de130c07d887b0b86083434582230b5a2844316860c90f729c431c80df10f515165218405097e068426884d9002e00441c788c106e22a8402d80010d8e25bc0cc85ab13de151412d896f098627fc306896302da037c4398a4104e5151640f87130e121a8c10685450b8621c42c949ef85460a12369ca9f1486101425f81a1002e00441c788c106e22a8402f80610da612244b78619066e25844ff8a0d01e216ac40f80bb16021a9a43dc7f704e5207e550838b0b922b1a2d3c9ef07150ce654f84d100b6018412d84a308aa169c50283390d8e05b41118001041a0dc45508ab88b4f0ad40d0806100be128c00b86c709a21364008838f11820dc4000833916061a9c2d38615041a05b411145a7954225bc2d3896f1486126425f86c7044e28345308a671602270446d89d51396274444782110e16162c2be80fb01fe2c3420287fb069621ea2d3c3370182168c2e1881e86730dc4550801700220e3c4b782b51486018402f84a3093212fc0d086c7044e134426c88c10c322b0c2bb8339141a2c34202896101e22c0435343398c3225bc2d3833901e22c245858032961b089c58480330d4e0a8c38588db111d2c2e15182849613030c12b87b5006a01040974ac38b1a2b0a582c58d15852c0e00084689603126440e84bf11b6223c38449c594da271257fca6d0c492bf650b864e95f308dc1188aac95eb030c57a4af7953e0d3c562826095eb0a6c1e047398e721cec1064af39bda16546f74aef8d1a1eb4387867695db0a8c3fe83c087cb0fc41f246a58d4a19d2560caa3118e18aa3b1cac1164a1d8a332c6650cd614ba4c1cd4f0fee3532063c983018e2ba466340c7818e337a574ccd119a62bcc65f4ae79d9a25e476746178c2e1b3a571c5c9071523a60b588e895bf045c108405583fe0154100416f827205bc1064add87960f741e88aac95b7218c2ba47c995460d743e4481d88562072207c40f15452b662e182ec95af23ec5ab88fc95ab083c2c3808b15a70104568ca73159f00d405e4acd905e04243424acb948a1cc43be88110f49230e46183ac922717f4724449f9226127a564c08d03fd2b1e1c48211108a24121ecc3d915592b0e40382849583172432d8640947b348c1218d2493d314240ff470581021b3237dc7050df6348c6928d1b15fa34324c2c96b116225920acc63d02b218ea3a9caa30a862d3430047519bda37bc450474f8e9e1d4a196c32d0ea50bd6196875085bf0b7c17a42c38586337a4c1c0c719c11d4e4c187528ba3260c759432b8656391472f4309864220d4136832f0ba10c1e18388350612375a2c2c3071ba5148e1838dd08657148c4c240e39cc60caa070c0e101c506a62c281a88aa32a844b5882f10c206c42a849db87ee276a1a2ca9f138226f44f48849068910c600a8430887f10fc2218a3c93e32d3c4f849939546073c4c94abf850220fc1394621914a1714310430b86160dac47143ef954214141f74abd933a211424b46238d8a188a55dc41b11c5159e2c68566935b22fc3104979890626b21f3c9791541097e1f3825e8bb71b5c2ed4ab98b8610362f4840c956f25bc308895e956b026c0994ab385460a6c37a4ab194861802097c13515b204ba4ccca6d13312aae06a84cc955312cc25d8a96954f10d415e4aa58c362a763fe87410f192a6e730832a953322ac2f383a6952f0a0c13d8aac886310c44704a958866082a549c8a9148e2402071c0e304152a4646d8210951f045c07d870c8d2f1a5c41446df889e11540b684a70dbd2a360ec88a295170734544c2810405109e213842904152a1e20083ca950b0384266433792de0cda541c0d501b2082a540c74f0ea129fe1b18a5f155929be53785fd154129f64b7895e94f704cc5628136806b00c401a820294f3392453bc9851cba148a53ac96b0bed29ce01e80450405010601c8041040529c631f8b250c81223e389888e8e7b1cfc39e820c94df38fc1dc8e4094d331440a48c4e94bb00e452e4a5f9bda297c6f743639bde37b41b18a9e86cf)) (q (ReplayFast.packedGroup 6 0x67c0d681bb153e09444ba841f142206e40cf81ad0bee216c074849884a31d4c43a81a703421d1425184990c1219f428282cf089605a43638a61039e1cc42a688ff0a9217b43c8840510a20354386805904a11d160dc819f035a033406d849708d2218c2bd8891125e163a10ac19f035a06ec25f8745154612fc10a82ff10b51d163a284a70946093c2c147459546107c279845302ca21a44608a230e8a1372434caa3083e22dc189861d03a61f242a48aa10a9624bc43448b7883e1262434c93114e9085643482151546107c0dc81ad10c615ec448896b154210bc0e781650f91188e431862290d3129c251886884a304b4097834904a201041998a9e90eb067c0d6831505fe1a1423481b9033e06b406680db0af62244497858e90df15e4448486d883e216c24c84a710d315ec12740e9894e125c44984e901d211a242dc4a3083e1262405c9bf16a627023e2c89b09311e5e40387968d6b0b4c16786b487b30f3c1ec474b80b204d21efc20f059a0f7a367c6190d9d1c6616f8d2d1a811b9653b8eac8d6b239c550403d874200f41d445ff954217342ff42df93060b7a184c983061117564c185d485d7260c175468793061c62153c983054d189e4c186b485a3260c168462589e2106422a45ff954228bc2c9456d8c2225d44b2456590c61592277c4a70b06068a26cc97d0b0618ea268caa3145e22a432644c3954629b445e862a868705a42398452867334c42f882bb10b5024e04a809308a50cde28281fe84fb13bc29d4261921e050c4804231931624aa0f3c2710725061640386a70f5105ee428868a82e33b5475286be815315ec50e400980120dc400b8011071e09f426c84d11182016c030800101520cda0b3cecd1d9e275457340e79bda37bc07288ae8153134402d816b08e10026268805b001205ac238400986e2005c008838f03ce2a844b581a109a21364460805b00ba017c030800101ce1b0c130833909a20dc400b8011071e016c030800100be017446084d90342079c0738a6d15420d0c03084d100b60dc400b8011071e000402f805d118213640d081e701ce1b0c550896b0d0e059c004840501522a8438887130e2a06141c540a9830e1ff2004c16d089e1a2413b80a9154225ac343862d02ce113424e84a114da189454f895f12c6037c0b887110e261c54447838b071227e45138a2b0cfe240452d893310d217b4118856d0012226c4c883fd14ad05c622780a9009e18b4226849d0942129c3618a9f154205c41c58389042227e433f8a5b10de08c437087c50e1a1c2c02c84bf0c9e0ff40bd43438c4e1584510433984462a844b582610d8629b4313860d124e158417688f10cf619fc5138a2b10de21b442886e284c327c43a58626830f1c343858059097e193a0c2ca2714560e4a0bdc403155905c622684a7089e1b0c00185810dc20ce43e280870e1a1c2c1078059097e01c413040e7954225ac36380e713fe28445038a6114ce0df4550867b121e223c0c2816d02e2113422787d5094e05ea0c2c37d154219ec487888f116e12fc5a189e509320d2c25386e5050206140c383550f49039e3638aa1098621d45208a9f0d8e130c43a83430bfe039c550896b10161a1c111480b901602ec1c58a2f13f2088c57a8a5b04ed202e3ea85811016088a520c39d0ac22882495c8f3041a218c4b040e7818622dc25f8b430932129c37186e501ce1fdc106835504e60a8c1e245ff954225ac38787d5071617fc5138a2b10a122de45b87f711d31b9c59486e4916f030c13982a30d4e1c2a1a1c0c30e2616041e486e30fee129c1398343054603f243acaa112d605b4226844f094e21d4550896b019e02ec1c58a2f13f20a04561487582e218b43ea888f02f7160440b88e882e3030c0b8817b15ea0f041518a470f49202e0b68689089a23a422745ff9542033c05d890f071627e448085e289872a844b58a050cf60df4487888f018611a449580ef07820a8c1c041e784fa134426c801700220e3c460837100b601840008875066e0c04000806100be017402d801700220e3c1b888c109b2134413e8875066e079c13e8371002e00441c7800100c2017c02e805b118213642688875066e2a8451789f9140227fc5138a2b140a2ae42c18aa112d6203c5208697044605b4226844f094e23a456187f70dc218e4428893283cf1b1c550896b06fa130c33d890d1212164c2c185ff02da09c413a86e703ce21b43f78393155e299c4ac45ff889a113c550896b06fa130c2c184a70dc21fc43fb85ff147219ec4878a9f11d215042448af700e2083c1b4880b10c622dc55c4ac3844e2a7c10285ff0912296c57b829b00e209cc10780df00a22bf2474c62d094e1f5444780030dc21fdc51c85ff0912083c0388af68c5b033406987d4866f160c550896b0122170c2e685c9101e0cdc4fc89ff144e28ac50288d71482088c0b6844d0672129c4288ac3111d0cde55085cd0122160c4b588e915421734048858312d6243448584c3067205b413a82710dce079c3f7862d07260d2c533833691d3152c41884c3067205b413a82710dce079c43684a70fee1fbc316892708aa080c4b08a07072627444744ac389aa2412520c20d13df18642b048e98d061f0a19cc44d03fe129c19c487589a2016c0b5847090e31f8c3f58aae8b4f169c55044c38e1e2a843898ae3111d) (ReplayFast.packedGroup 6 0x28fe5d88aa2942f22ac591450d8a1a2a8a3c8c791154518b606d862c89df128c2774431802210c2367c401142d179645985e48d2f218c367441b8d821a5a0d4c16d03510c2e20d830a857305b415c416f808a28fa07ac0f502dd11f623d847d06fd1cfe39f85e90ffa12124efc13d13bd2f1e0e9808103fd15d62c48574978b02042d245b78c7218b42db4af595ea3b3a5e1c051029e04c25e0c4f309b92efe7268e2b1c6d2ef616a82bc977702740964597810a165a5dccb8b1dad263606b807d812e01f22eac98d0ba92ede23e847b041d2e2e5c58ecc9397272c76746f5949e1ff437a4b4f8ffa1cac3f04a4994922d3a5dacd2d0d5d15c67668ecf13a23b3c2978665139615c229ace2b1c650b7e29a82de976701640964bb189e20d742714baf8c2a18641064bad953e0ccc10782d506992eae0df88e697533b3c29789a31279215e2798856974f243c33f4ba58aaa17ca5a9c0cf16a5201614d81d910092e8e0af864090bb174c2df885c8a3b174c28e4ba1949e17ac40386f58d4e1bd2589cdf916252b8615d8d2c8c0731440a78c4e8a3b12ac2df849b0c060bdc28e82e48b271154570844e82a71424278859282a3313c0a88152973f08a407345af9d9a3b3c2978483090216ba5cec5b90c4d2e6e2f6812e9733120422a49c98ba23b12330c9c90cc10406080863a972f27544bc4b959bc22e3a585cb0b0aa634b25c9cd4505d52e4666d8afa8e431c844fa41b5836a334a2f2c5c50bc92e3e6fb8b128e9717b43a541d183a2074c10545e58e5e179217cc35105f12e36494816697172dcc7674b898aaa340a5c3c5550d552e166f68def0ea2227455749bf8c06147235bc9bf0d6d2e0e6e78de0970302441034b7f9c662df66fb8b131c3d0d7e6f6835f1bdd24864908b1296f703f440a4b79963e00144fa4b0b9a062c2a47cc9f31e1a23e2585cd0d1466345c5854b779c6629e25bacd4105bd2a462aa8d031a2d01f603e84cc91f33b1476b85d311f1054e0a98aac90ef140455644af89e605ac25784270899205643b8a908d531d544f988150d512dce2408483041d2dc62bf888c84fb0a3c1f8827c96df2d6c35c4b6d86fe29ea56dc58915b5265e279899696d728dc51a8aae96d30cfc15e4b678bda04ca313c62705a21adc5b2c3591b852d7e1ee853a8a1b143427584e096b71acc35b4b57905e26925aac28907e214ea396c72d0e5e08325a9c0bb071217842954b51896a0e025a0cb410e0d2cee4228b3a969f200c3174095812a2b8a5a6c9d115c5045e08b8638969305b43734b45863e17f435e4a3b947618024c9c1cd13251ba6374888e8afb15f432e869096871d0c33ac6a10ce92cfe15782110b1605ca59dc9d313752ce6422854c96671c3c34686e6927b243c49e4b2f8e7e2c8a596c8ff0d012ca634e89d510152c9e4e88850964b1c4c2be86e09643274c340463f997e2c82080c1010c7d2c8e2f48ad8964306dc590485d8956180c42e4b218c161552490cdd9153e373c6f089208997170c2654b1f9a462bf46924b1d9316259258cc37d109e0842467c50d119d2c5e07d87089607189c35b4b0181f618e257ac9cb13a22aba2bcc6190af218ea55bc9d30421260e14a8aac90d303ec108485d8936147442e41719d723b040b846c98d92147241ac96f114a14f2273caa309ce1434270453d8c22262c4b0432f914a262c55b43218a121132184cb0110d22bd4184426d960221a457a8983064220d4136832f0a7a3962354cb030d511ade58086b685532bd44348983055114d64348af50a691ca658087288a4b2c0429242f3960221a457a898305e5189e4348af50c4d1ab64348af50d590c0e4348af506050c7e5808af510d2260c18f41b790d206da4c6c86915ea263212ac86915ea095208dc8690235155657a855485e32bd443482f08def2bd437b400b95ea002c67a8d0a89372c0c24d451d96061472589cb011c192c4657a8cf295f72bd467848119602383a271caa309c62bec26e44518f5a2042051c16b09e61132047c451011e1134051845085a32bd458088691bb20b4247ccb030daa23e2586c5531a192c2e6978cf90d551abe35782de9613059419b4a3f80e6013c1074029808600a451f4b039e3e29447904b019c06230470245f19a3a17c2321c63f164e190a57ec2470486083a57acce7039e33a2573caa306da147a572cded113237ba174caa305d2136a571c45515ca1142561c587040d21be4be886e8dcb3b0472486e494af021c10346e98dd21bbc46d4a4193e63b1247ec9d3094623f2511c29b13f32a0c139493187d224c23b4c2cf04b5066e0cd8768937f1acc358c6b10ba915660ce8845138624144c3855892670b3c499495f90a21b9a499c4f108a924c601f833491ff065c0dc89c291fb13c4167841f08a9239e14d80dd100906760ce81bb138522de42289c30376153243ac8ff16ba23f2436c20d14461a1210ac21510d3303c06f8c108327064c0d689c2909b148c6f2479189e2107c28f8afb09c51d164c885268cc7129442644978fb234e2174cb1709bd03a60748845138508f6199823d06a509460b48200842b0ba408d86631875067e2bc886312ea2242074c6a711b627344e98a9f097e085445e819f035a03a4128819f019a036c4a2858e84a31d4c12883150d0a11a430c4251833e21b424b846881d3)))) (q (q (q (ReplayFast.packedGroup 6 0x70e0e18bc48c2722ac309468781661a1a132c2651c7d22de5588aa2804f0d3c013864e8b7b21144e142ed8b7a0bb2324caeb0931191e0e78509140a13722f3c8fb116e179c324864714a9317662e8aa298bf128c24c4c5d88d2123a52ac80f111e0e02504c2d70b0d136e0e78a551412136a62dc1ab0421038e48980e298b308a430f45438a862a8a62bca43120931563fb87e904e511c628282c708e109967208a6f04c9314e44786e2989b2a8416783ee989729cc2cc492d8d1224b222bc50508ad31260458200988f0b1c2274aa7954e082a0eec08303b93116424864e95930a0427b81cd1591310e0e684f7009131060c0817d04e930fe48a891d155d2cce3f88b32987b02cc05780b1046130e625f885a84f31ab413c86b0986f188c283820c8fb725d43ed4c3595461cc4522839698672a7c25b82d90c9d09b617986bd04da30c62fe8e16985f0bc45ba4c2d858a096a615c9eb026d30a67258a76984f056444743ad93160eb24dec33313b5115e163844c8203040422b433986b62be201dc03b06711f1e45e87c6912f12fc25b86a3137111c60b584708a3b3ae47578ec102e23b6428e4197832e06e44de42a5912e225415243a595420e941d14339954201141d28ae08087340468e8338806300c4097804300720e8a018c031006e0e8a570c04500760e8a479c20d11e61d9a1d5c2cf07550bc610a86d7198e2e4468182f115c20b7a611c6c3113d30861eb8be098232a8c279841909b9209e3ff8826961f050c0ab83e683630c0c0d84af595ea3b324cdc425083e1932331c0811335177620b84370cc50bb62ee82ec961b2a7c1a38b0f06991abe36184b5182119f618a881d153d1956006835d010a13322f9c98b0cf9177e2f686550259130e5518a430985155652285df0f510d5614081bf06a90b7e10a86d7198e2e442eb85550be633e418182df161a1aba2b9c019003600742b9481b82ea206a44bc823112e0a9260fc8af05ae0d1a60ec97d0b0618e25fec16908e6113a450c5630ad913662e184d88f1b2274450418397fa060a17bc8010f190a3e250828f05ed266e0b5899a98172a8c1ca8c0a983728e4457c369115d2c762f68a7a8d4b229458e44cf899e113205fc0bf041514461ca86a4817f074405f807c87ff0ffc288860680cb0d24032864e98330f1c2284c179092193a568c08715a10e6e043839a97af14943994a7182da0802438c5c314e11fae2338eb88f7f1efc108467393ca21c21a8c56312b505761a8835702b90d862c3836115f108f63f5867282bb090411e4109821205721afc8a5131612a2072cb8f17ae0d7c0728b1f0d610b86288840305c1305618a896b0add304e38986e28a5b28bc2964c1190e21b9a56fc4d90b06172c2e481790dc2068c56f493d949e24f2607c4a709312ce61c48b390421060e2c38183041d303622484470ad5302e521859e843f087c10b856a92f7301c370467392f619ca5bfca7716fe3922531c9d913ae2aba339ca63145619ca16ec86305b90a2e5568af90516080a0fec04b03f903ce0798048981317341804c07894e1262566c52d07122b32122c16d08a509061228241041d10560a08414980b3b7c2e948a191422aba569c1d300f1241e2f58389108a293c4834183810e2b4a0bbc17703061e7a5acc5e711f504265ac88b30212158c16e4c0382d2083a254c96b0ac6258213ec4a904f930061ca89a497ff05a42b5804f08a52ff61198bfc8d331a64414406380c601a457b49cb93963b325fec1690ad52d8e20f84988a8716ec5b18542976f34b417546ed8f7a1bb457e42a985522e3a0a8cc51189e053c5348bb702a12fee2bf865d0c792fbe10a8bee97f3214c5fbc973172d2fd66fd872897e71ac415d85d48d5b175435682bb0d612fc650f86b097df176c5c84bed80b21a5a3efc6a701fa1e743ef87a48f43178c3d04beb948a1a9c243893501fa1f7e0aa87de836b214c4b981b497d3039c1138af297cf0f442364b9589e6073426e467d8bd624022d3c67d0b4d293654f8dd906b22e52317c989149a2024317467d906219f23efc9c111b61f7c1084b5f93ea000c58f45ff92fa17fa17bc50116bd0b9617b82e4938b0e544e24be58a1228bc2714bd38ffa1cac5e9489181f222420a8c15118a106c635782ba82bb05740d8854a97c73924071427984f216e25f0c0c5150d2f7e2c28de4973f392c07145a5973e2bca0eec1dd0b492f4e34d87ad17a505fe0bf8210966b2cd43d34bdd90c212425edc69b0f492e9e2e48ba697b331442b48c4e97af376454f8dcf164637846e18359171d0c6e35388da85df0bbc18d4bd58d3a26ea5e9c7a7166a1fb2519ca3316e92c6e58d84dc97a30bf45434bcf8236175a5e6cdfb15f52f2e71586b8979302742664bb189ee02341014b319d5e3b0476c85d309560bdc17289bf0b7e11d47694b0b9b862c8a036c05100d917ce67c8d010be62c2a597ce391c992c8e2ec8b131bb21aca2eaccf906061ac458685d4959b2cc433f423d847a08ec1a94811819e02ec2d346138c262cba0dac1b519a11c1e2c587068a930d2c2a4468790c202e456643078d0e0c1a153c2a7060d1c6e343871a89370a9c38d42f789360bda177c49b05dd1ca64088728962320447124afb9022388a161c2c31621031e0638b1085d7351c17546df99ba2bea2c9c5930dbd) (ReplayFast.packedGroup 6 0x15c38141298252158a64fc05908b532763e987d90f39326e1ae8c9a86c32e4c62c433986720d82302c605111d246e1c48874922f1a0c48d89170421326e28981c518e132662eb8b868cef1ef433b4c9786ee1b3256cc61515b132566868b8699131ff43ce488d8b0625d444642f985960be2583c453160e113a4c7c933099e263a08dc11b17221b7c5748bce98e7324c6244bef995a182c5f74c458dee3112588c5db15e21bec6478c9495f737f457d47299bfa2c422c2cdfd0e5108762c2821c98df16146f345238a460872633c5231bcd0bae69782ea96eb34bc5ba42c385863412630c2c31a0d002e161800a818f031c6824af1818e341a2edc0c70015085610a85da8daf085436b411b8236176a566c4a7097e126217ec2fd15e12a966308aa291732b3455142558e5a31ca0d8c2550361221e5368aa48fff1b0c3fc87e30fc10f0e36083c28d970bf463746ab803e1aaa11bc4fb046d165e05886ca8a7714ec55142f188320bc2288c7430a21035e06b8596816f02cc05b44cb9172132a257c011095d1e9e4c587fe89af109426b400f801e1e9a442c581110e22144724c458df63112153c1a1033232b41378c49054e29b455242a798ce34e46448d07054e2e4c1aa8c8e992b2e4c1534c45988a0a9a649c11b0dad3246656826e991f343415d8c14811304ec0448106830b17ac5278184991b29b4645c7e50e5601a430d4c898016341c37d44eb96a62ce2102c4eb04920812643c30317e532164ba861b12b9165e1b7859683a7004c0e94c2b8b06164a580c0f91601265e0988405185510a6214899681e70dfc07580f296c712fc5b14c83819e02ec34541d1802a00340e88662954f0b4c55345f594d2180c2fa85b89227013c2b541438286056c3d1477782962dca3b0c6bb122511de23b84548773071442a429182da02443bb8290873f0ee41cf4587804200641408587010e06fc10346d195460d743e740078fde001a231c76109321b4425f80fc816f02e423180b69903223c36187e5113e08442c083c918ff1b840b684a7089931f62f5898b11f531ee3de88cb0d3601643cf85ed0bd604d2479ce170d7623ca63cc2a3156131de2c1815898eb023419b48c7918e2a8a639c20d0d1219d2638c4f7162710ac27246b3962637643594c6f87b62f82636c6a70d160d2c547811d0cf131ae1a58c56989b214c4b9816693d72a841f48c4c85c7201c35082e28ab7083400086cc895f005416284ae89971d1c26544cd81ae27ac26641198ab6000c08c4c6982da113a36ec6dd0dc5319e06382c304de32fc0c78cac98cb171c1804c63872a2a8a630ca4708d218aa475c8eb0c81181e3fb87e504e503de06a859681e303dc078838087871a841e14517853612dc20185170c0d31666ec8a9f043a1c9c5b28522870b0e1471f4079907e01e2369c13b0da5312665f860b10e131160218b92984f309c3704c4386fa213c447455f92ea157a355c01900422b5231fc63f0d55306e0b68c1a90db211c4364bd598b209923aecbd51c7d1c7e55083730eb9087638f8dd91bc9086e10d821d0259175e10a85d690e3331c5c8476d92de18544384305860a0af2034c7fd0ed900a6014837f00d20e7a61fc419151930be52188a9144914562cd851497cf0f745f34c17954222942a544db900e17ac26d4c159a3634c2600c60316f12bbe34d8aee8c8b17343224bbd914a2a8445e88c10f9d2d662f5898b078d29ce10884510bc61ea2462c051068d22fe2fe88388fff22fc5ac43b18ffe231215fc2bf177902f671f83b11c8100ee5508a73011600ec05e4b5d953e3764073872692bb25745ae895a97ab30fc720454582d215122a1c16d066d0fae4be83ea89f314242798542876f2a8427c83b7073d2b060048ac0959b0e5456642c185822ef25e5ca51148e13825ccc0d3019a036c5278b38915b22a4456816285cf0b4c0b682e6968f0b345cc4675901e19d236ecb470db91e9e0b2801703a213cc51c41558f4a05543ce44db8f4e136c3cf416b82da05ac21c42e994a2290c17445a1883211b422941818302222427485a0966f1eec3f885cd166e30725b1c4a316c52bc61ba83d315e11b2e05785630d952f1638985890e110ffe2c5871307010a7614e84bb07fd2f064ea8bd4875b17ac52783ac8a7722f4566447d88fa2642144c2890a752e9e30f800304c92d2e52787de9637023462140979546077c28f407f80fe025c266497787a625da578c0dd150d135e0e784d6959b290c45b8b4b0c55294e53b88f39796392a26bc4d70c550fce18783f28d971b2c3b344df95462c6c26f487f8cca2bd2051c2d30145153e550854b161e153a1f9c36d184108de11b847b07e50a36146887e8cb71414624416397822a8a0abc16302ae1e7a2e4c60f0b9225f432d85830fd21912349c4f3039a1a4a2f3c82d0bcd0b0e1618cd1018e09bc6568af119a5146652985188213042455042df8ac623ca0d8c1b105bd169e550897d0b4d23965668aa085e30714472425584aa0bc2288c0b10a212d5e12a8c2e81cb039454f40b7816e300232aca6d124d074e0e98654966b0c3c60a42f78c1e0bda598cba7154117fe2ff8aa09493279c524451d96621472408c0d31021229e4538b5683bb0dcc0ee4aeb862a3112558cb350f49177e15185de847b276411e4a55880a305a376c7c10dd9)) (q (ReplayFast.packedGroup 6 0x6de0db871918032b946004d659a6634826b1ca9b1d4a1cd453c82f51a41358620d820c82e33ae47528e2b0bfa1d240b84d5f985234826aec3890b4d1d5e7528e2b0bfa1ccc4108e3315022a6c53c87569ab729845338aae8cb73b340b3843d046a196a6a2c615091d09e613c80cd1a89356636083ea9aaf151456a4d5586e20dcc3664d53882e14142eb81b7195a29a430184a5199d35461518c54836306c46008bb49a9f0f141064d4d8c062b945ea4cc997c6344a0b8c6b9150229e435e87591d5a05c46644d219d4a3ab467688810ba61b2469082ee9a971d2470b8d411a2a387c4108b8f0efa2f526a4c87302d5351e34e870f137605f4373451d8eb21472136c60304d9351667c86b11802321a6a1c5e30a7229626a0ce2b0e9238cc44e8d14836b343468b8719036a329269fc6d7189134f65518a471a7913465518a4709a134f645485ba99b728bc3988a4519b524c61ab89309a3b1b241774cf38eb233cc3ad8ecd1d9e0bbc2418d1d0d91199e52386669a772f8c17a8d129a571cd453c8a811d5a1d647608ed91a5534b64f98ead106e33b4696490789da0a2245dc98b114a241a0d9c1b304290eb645d83ac9a6f0b6c3d343f987f22b7226fc4f106ba137a69ac8211c3e2a6c7198d348f431e841084d3594f234ba699c6b9065534be7528d2e95b3343c29749df9d4a2b621d5c4f10755031606289de91f3387c47c8ecd1d9e120c3a48a811c66227454d8a410eb223e441b8ecf05ca27543db8d1d974e3472698c735165e34525cfc7490d720bd45cf8d1295b32b6444085d30f6e348417241b3836621c2693cea51c66227454d8d2714823ab43ac8a79106e3904177891f14631edc0b38a309a5720dc69548e3861a238a47cc7491c662a0444e8755153623e2697cead1a4d1aa6399882115021aa2695cd2b05dd33ce3ac8cf28eaf3ab42e88ad911021d6c3ab4d2d9dae0b94695c5d30f6d245e3d889169a531b241774d279d4a2b6444085d30f6e0bbc690c4ab1a3f1d644f984751d71347653c85d31d5a220268dcead15b134664108d1595022a6c689c755148233ce3ad8ed70eaf0bbc2e986c88657392419546bf8d7e3b522e8c5d10ead33b62e88ec693e727cc3ab4ad993e63b1a44ece391c9d1d2671b87488dfb38dc72745db8bb61bf2005c00b0df91bde37b86fc8df7176c37d486d80161bea3adcf0b0eb51b5678586d48d933c2c36448379e1a1d6a3dbcf0d0d910986436820c8083033c130403b806a010401d403d807a2a822e2c11b19d916562e28aa08987107c26141f9906e2a820f7c1f903de22743db855d0b2919d605a80b90ce918a64598ad88b2f18a42cb4511816a1442608ccf3153d177e52785de90ff07346084703930e1c0a40cc5250e691c966878b8e8e47187c391872482ff23a440c817e8ccf17a447d46659a1e2f522bfc87f0cce199227fc57f1a250fb625084ff07da0a222aac4510aa932de65b86b0996732cc3944ae598a219bc62748ab9a1a24845c78ae50d5a033c4554d138cde23aa688cd250f7a348a011c0230042039a687c0bb01962bca448c0d301b62bca3bec0190036039a07fc0ff112117666e18b0b0bb21ca22efc77d0bbe043a455ca690b4903e607f80f911111aa654d8f0d0d5117162e288ab07cd2a361c782f0883310645464d0b9546290c26848ed945e22a44764d0982aa0842663c6b31c3d32866638ca08efb293c3be4d0793ae1b825b8c0ff16e1340e2288d02951b0db45464d059c2e2f32546c4f11519340e2d4821099ff0e5434c4cfd971e1ca267dc49f12cd14b655088a90a5933de1868aba996b387c572cb8f12422b9465a47258e4a187a01ec2cf09e200f267acaa107d2020c6704cf397be2bea678c849123533be6e689be99db182c5c44ceb97122e92674c49f0a55339e24f86788e4b1c943ae4ce58452039a671ca6901cd32d62dc86ac937f31bc65a464592fa19122dfc9bf1dbe16fa1d4caa1059e13c41d44ce195420b3c27883a099bf09ac69c4cdd886e2ada66dc8a91449336641787c699af13cc0c14cd5855e19b656681788ccb1994297866d15e92bee5e6892515f50aa61548e1e99a710141104a778aa61c623b0c76114ed3346287850b15592dbe6ec8b6e89871094261474d9b9e37644908de11c3e1ca471c874d05ea17f4726440b8a4e102c09a4ccf86860f7a666c3ff167120de04688368a5b14b45504ccb991e33e40214c679b9a319a322c7e70c89015e02c805684430884112812c8dbb223c10885810db9051631c814514b10fbe1f78aa09993220442e4c238fca308a662c5e314b107860f086cc9987373c2ec4cc1854609ca479c1dd0d99125652284948ec31d844794261817609841c541fd809e07f265ecb5b123e169203ec0d5039601f265dc30f096e1262073c0e7153d32e6659858484a3182c5e78b86846708cc1284cb78c162e1a65acafb196737646f049df8802277a658c4bf093120ce5158a6113b220ca657cc8716b532ae2c1862307d532a640086c3167d0fae2b183eb0419317e4ba853c9723105c25b82ff18bd2ba60b684f10ed121de27d8876956f105c57146df93762f0455b4215842a2e4436f8ae90bad329e3ae8be2994b2e9438c8b751947154c64a43ef87ae0fba0c7c26f195a063a650cb910366046a4b4c6b116dd1c0e4b4896480af) (ReplayFast.packedGroup 6 0x2e3c6718c869303107c17f8c390d9a26e400482c505b525e675c8ea50e6a38ac41082f5153629043ac8e151542309453c81711d5a3b04440885d1da63b346578ece84b72a8455c841f0d8e0a6c4b781cd09e622a406f861908d208345a1841b02da096c5838c2d05a61b34598809d12f2297453d488382922ad22decc51189e29a430186690b7a2b8c58382cb180516f65348b29172e16f42dc463f89d22cb218fc6a7133e26742128583154222a436187e913021ff43488a9d151e27ec66a8d5c81cb18541ca4039984a1b5c67c80c71a7e010c37d88831b861c6c61d8aa10bfa3ae43058e15153e340465f8dd9110e3b7c69c8b930a4621342928b9d110e34e44418dc31876182c70a8a9f19f2309469f8d01197e00e470f863f1a1a066468b8bb301c900e670a8c250dae33e40638d3f00861bec4418dc30e36221c69c8b930a46149455085fd197e340454f860b1bb2213458187351dbe30ec75c8ea5165e0bd418f8ea51c2a309436b8cf9018e34fc02186fb1106370c38d88871a722e4c2918525154217f465f8d01153e182c6ec884d16061cd459782f501ba10041878edf18763ae40df829b033232b43638e2b1c662f8c6898d2100720cac3be860317190c7e6868199195a09e416886bb17c6344c6908ecd1d9e0cac4ea89d3090616e45f48c4d063d2e7672a8199195a175c6648ca5173a387a664cea5184a175c5d28bab165e34c46b18ecd1d9e1aec657c9d513a6120c2dc8be9195d2ece48f8b748c7f34e46ec8dc3187630940cc863f195a32945cecdcd12423784518ca31190d0b4667c8c2516b60b444488229147a2e725c6ccaf0d7106d65ba81b5123d03966e680e4960734e46088bab194a345c31f8d0c91072c0c72a8e15184a1b5c67c80c71a7e221c69c8c4500862e4c5508ab911060e5462c85250bfa3764680860b197e066465685d7194a304439a86191dbe267c61d88a91d723a945d98e1f124217e46438a6714c231442bf8d151c562082581caa11572220c1ca8dd9184a1b5c67c80c71a7e010c4438d39172634043058cbf153e066465685d7194a2f7c70a8c11188a316429282ff09461b1c3538425093212fc5e284b309763b7c61d8a43115217f475c8ea516060a6c686827912421d3470f8b2f17192c0e39a84251a722a844b78c3b1c2a3a9467c8cc901ba10042bb86191a72128c61d8ea5184a06fc62a827302b20a0c2978e2b10420bd46898be31c66387c4908697190e01640a8878b16062b8a664cd0d04f224843a68e1f165e2e367158ba91c663322581c09d058a1b32441caa11606395467c8c251a7e34044418d0d1a2e385436b80c7110e34e46228043172631642928dd918763ae43058cbf033232b448f827916ea24846088e1f1dbe38ac5c64d3b908e1252581ca9f14861a9c2008d6719f2309469f8d011106343468b8e150dae031c4438d39188a010c5c98c590a4a37645508359187617f475c860b1d4a32fc0cc8cad123e09e45ba892118222f7c70f874d165e3b7c7158e3317c63484689832b17161ae453489731605220e4418e5515423b7c70a8c250dae33e40638d3f110e34e462280431726316429285fd1bb234043058cbf033232b42eb8ca518221cd461d8eb91d4a2ecc70f8921190e29a43018b8b1a2a38ac4104bb39c562e32441caa11dbe33e46128d3f1a02221c69c860b197e066465685d7194a0a6c0df86a71572128c54f82ff1876290c70a840101ba069c6b38c550d8e00e45d98e1f1242160c6438c51189e19a421d84bf13ce1264304809d0f16016434b8d3b02f213044414d3b989e31443388ae514862a8445485b91aba28ac2ac4bb39c2a309436b8cf9018e34fc6228043172631642928aa10bfa3764680860b197e175c6528c110e6a3ae47528b2f1a7638ac719488391061f1a21dc6a7063627042dc888f02fa23a201ccc551d9a2e2c2d7823501362ad401c8bb3164a16b4566816d087608026b3c2ff00a20d5c4ed4d598b061b146ac44d98c2a1362693c4d5049e134a072cdd91bc203925d9c6a70e2603f438482a317650f66582839516f502e63118583100e1a9c4b78cab0172150462e895314390f3e18784a3093212cc25d80dd079e359c1ec43cf861e128c1e78aa90931341e25a8d07155d2c8642288ff1641339620b84b7061e192251dca271475326610082070fee05aa41cceb91c7e29bc2fe88391a4d131e2638aa285c71d0c17142d199f22d6c011877d01ce2c7c1684bab979a2bec011877d163e1c6248fccbf1931147675287490d722a0461487591d5a14744408ec10d7a217471f8e4114de3b4c48f81668c7f30942eb8bab1959039667c8c25171e0394448863f0b7229a467242d194d20b42154c2a91c6528c65c78c51189e29a433485a492533a945508e151822387c3a48e331502227454d8d2f148229e43ac8e3f1c8229bc41b892914620bba68ccbcd1a3134265fa8cb906b2248a13cccf9184a175c5c38278980331446278a690cd216920daccf9184a34fc6808d0d1a2e32fc0da42eb99f2309469f8d011a2e1b5c0638043176e0bac600863e90b321646844ca3976e328c1754c99995a182c64c4245882e000c2ee8437164a16b42538244836f170c4d641b5836e06d25c6c7491d4a38cc44e8d631a2a38fc7208a6f17192a5e54b8d67852a09ca6b2cbe31ac9))) (q (q (ReplayFast.packedGroup 6 0x2a8c20f8a9f05fe1b1c61c81cd154222b42798a4f09c209ac35387fd055e015c07e8cd30d1500be26a84e9137500ae5508a9f0072105c01582b50c2202540158611153e2a8401c8093056a25f40e688a9082e12dc1788077001214f41978315141a27fc5088c0f0d9a1b1c0db8cab005e106c03d8d5c812b132c1718cab06be129c65d4077834a069c546402b954200e423a860b1c2a3a9454f8cf9184a34fc68086d7018e010c65f8c3b0bfa221c69c8199188a2e4c65685d7194a087429280b91b863734677873500ee39545408edf02f62a840498a9f0072221c0e684f305e2145c14d81a500122a0c5118c5504f60a0c36386cd013a00ac53d8221091620cc2c181cd03322a8455c8a4712de22a42798417028e091404a816d11d21c3c6ae868b144e2142110c583082e12dc60384991932127457c8339029a282457b417b9a1a09e45858e1f165e2a6c4f98e2b1c6629e47568ced1dae217476986f10d7a1ae46ec82d082932a74585414794ba051c0a4816d08da18f42888ab70c320b4c3e34077953e00e40498887039a13cc20b84b7061e03740d28499034e12741c7859d150e142c287846715ee01dc54b889a81732a7c15a8038812b1684229814d086d024e01c8417153e12dc5508093116225bc05c8199100e132c30887630a7a0c5460386c70b060d7c2a083ff012902e661286d719f2031c69f80430126221c69c8b93188a2a7c55080391caa11d43058e151a0232fc61d80b91b86148c2928edf033232b42eb8ca51b9a33bc6ec8de10eae387c5858b8f1802321a05cca9f056a00e2049c039082e2a7c25b8aa1061e3394049897d180e05ec26588b10c2235643b180b882f7385461286d719f2031c69f80430df6182c65f8a9f0072339465685d71a022e9465183070126370c291852515423a9461d8edf110e34e46528dcd19de17f439a8dd91bc238ac41082f504422a8454f803919ca12dc20b830f0d8e291c60388b101ba160c0df829b18aa2c940bc86e11aba289c515817a84433434455827905a2387c35d8d6481272a7c15a80398072024c4ce8a43154222a440384cb072a203c582858d07fe26bc46583890a9905c640388a9187a1b1c430856307fe11a420d809591760842049c0391542290c26586c7100e0ffc454898b0c460eb434584691ac101ee2be8d5107fd00e6550803900f628344cf8a150126037c06e8a170ac1024e03d899f007228345508093007201ec5008aa1115225f44088c250dae33e40638d3f00861bec3058cbf153e066465685d71a022e9465183071dbe26740e6841f09e630ec2fe8eb91c2a3a941878401063e34e4652821d0a4a025400483790d99025627283cb15720e54407861915b61a5c6ec852f00b22f7c60882211a1a09e43a689210eaa387c597817109460c9404a83ce82e3370c16886bb17c6290476b885d1da63b04756832b1c561ae2049cab913de0e5203dc0391876290c55085fd1d72182c70a8ea5153e33e46128d3f1a021b5c0638043197e221c69c8199188a2e4c65685d7194a0874292807b1a1a1a9c13c8dcf1242376463789bf1c3e1d345978edf0126037406a8e5513022a6c6e18a4105a21d640b84093953e2a84443819900f6024c75c8cf9184a34fc6808d390c1632fc65685d7194a385436b80c700862e4c622821d0a4a3a9461d8d0d04f2373c637874d0bfa26fc4908e1f165e37646e182d10d762f8c52087591dbe22a412d8e2b0d720cac7568ec11102217476986bf1d9a3b3c4ea848313a626a45f485b9127a2fdc184425b953e2a845218887033201ec35380931d7233e46128d3f1a0234e43058cbf195a175c6528e150dae031c0218b93188a08742928ea51876343413c8dcf18de1d342fe89bf1242387c5978dd91b860b4435d8be314821d6476f88db138238ac35c832b1d5a3b04440885d1da61afc76689d509062fa42dc8bf9061105c635d8e1515423a946128a791d5a3b04440885d1da61afc7668ecf13aa120c4e98be90b722fe45a2409380723b7c55085fd19f2309469f8d01110e34e43058cbf033232b42eb8ca50dae031c0218b931c2a30ec03d8d0d04f2373c4df86a71242387c5978c45043a14947528c6f0e9a107c2798a431d722a7c17f84a3187216f44e089b9034e21244c080931caa2a6c520875902e238ac71941719bb2385436b80c71a7e010c5c98c451a02182c65f85d7194a08742928c3b1d722a847528a791d5a3b04440885d1da605c404ccc4d0c4d024e17f841f034a128c0e684f308020e3c2ce8d67079601f41e78b730126026417c8c0280f7385461286d719f2031c69f8043110e34e45c98c451a02182c65f8039033232b42eb8ca5043a14945508c3b148617f454f8edf0d4e3764608807b01ba035472a89811b8637646e68de1039a13cc70a8cf9184a095c71589790a8a38cc70f8a9d124101ee67c8c251a7e34044438d390c1632fc01c8199195a175c6528e150dae031c0218b931bb2304476f829b188a087429281cd18762a842fe8a9f034a09cc0d38e2b04b609ec14d81cd083e13cc1878401053a0e3c2ce83cb119e089453d807b15521f1212dce55146200e436381cd05363154353858303322a844b78a43153e0bfc61c88db138226e4423825b0d2231dc44786e70e1205f44344a319b8637346f089791c66387c5188920953b) (ReplayFast.packedGroup 6 0xf1424381550bda04b402c834107021a5c603888f049e14ca117c22f0332160c06e830f0546315412c8bbd0332160c4ba840101ba0c3c4dd81bd094e00bc0c4422f878a096c15484bf159a126424e822f153e0c3c5668a450d4e2ef412d858312ea03744d08c41049e28740c4888f12a6218c3fb8c5504ea2a942348295054205b449a8205155908be29988630d2e287444680590de612f4114834904ea1fdc60d415b8d9a20fc04285b50bda37641688e211c66227417a815b0332160c06e830f0546315412c80dd110e0a8c1398c550ff620245228bbd0b6a17b403e808504320c3c54383cd03323b7c2c1897508021a9c75c85051d4a06ec4248847052e2e2c17b84a713ae276460382f10eba2aa44058be3045e267c1ca8d130726158c30c8a0d12c9056e243845f05f221244228847030e11a4447861902b62e8a17cc219090e1d0c2b186a708be160c4ba8a45153e0c3c43a825b03c60be45668c990f7a287217cc4cd0e1606ec3fa885085ef12c464c8b250d2e1bb42348a5885e32dcc282842f168e300a0ddc2190b0625d42668875137226ec6a38949128606ec1ca8c770aea0842154c6a701fa28b44dd858f04221b7c4a184ef15c5096e0ab896684b32b3437786e083ab255c30c8d448313160c4ba86e1031231dc44741bd95c6126423f847909760d04556813100661dda0dbc7fb101207340e78bbd148a12544e18993072e27945668a61128e254c0ea8c57111a06f455741b1805606dc21081b082f722f40bd42459b9e31bc65c8039149a2c2a0dbc02b033203740db422192ea160c54f8001058e0b6c521898b0f4e1534416880f072a08340ce85e7112e223c2e58641180e1b8c3fb80910a8506de0d881bf153e0c3c2828001058e0dac15f82db036e0a6c62a41b7977a290c4ba8583037e2a7c0c485cb0c7602441198401053606344c5864b11f506c606b86cc831b220c5e1820e8313290c2c1830f0c3218544a4880f072a083447d8c571386130444b8411180e2c920bdca6d0c46262c2b68bdd05ed02e670f8821012b38cc6b14039996600e203dceb91d4a32cc3a486a9150220e201cc7491a2a350445f882080572a840158aa309e6107c01c807b10fe073445a8bcb12fa31f436389b7017101ee01c802b1546107c2798e1515423a9467c8c251a7e340436b80c7008632fc75c81cd1c56137430585fd115a293c04a8d39188a2e4c76f8199195a175c652821d0a4a01ec6e18dcd19de37646f0817b1546024a0bdce5516a61aa449487250a5d02e6353880708b6162c5cc8a2d167e1a2c328876280f72a7c550802b154600e420f81cd115a293c363807b100d0256361860f10021fa41ff819912fa160c2e4850316721304049835e80f70ffc17f8c39055e2d4c59c403980562a8c70a8aa11d4a33e46128d3f1a021b5c06380430df632fc61d860b0072131c6868d1705d60c1c03d8dc30a46149443f8e2b0bfa1ccc76f8199195a247c0498e55150202e454f802b1546107c01c887f098e066427981cd17962a8445a807b0b0625f436187e90c360c042e5809102f60c5453a8b3515be275c4c387d914d629943fe86a7151e32742e788f10aba062404a85a682f7073425b841f09e6301c0b5825903fd02e669c827916ea373c5858cef1a6902560eb839281270de41bb86cc80f700e415a8a9e8073182c61d802b1c2a2a847528a9f19f2309469f8d010dae031c02186fb197e38ac2fe80391b861c6c0498d0d1a2e0bac29185250e6601ec69c8199195a247c13c8b751b9e2c2c6778e1f104238cc17a8be31dbe34bc19586b91bb20b4203dce15184a1b5c67c80c71a7e010c37d80391b861c6c0498c3b1a1a0bac29185251a02345c3538aa112de00ac55181cd083e13cc2fe84dd1c563ae43058ea5197e1b0c3f4861b0ffa172c63b8a8f1dbe06642978cad123e01ec72a86a9036233ba049cc250dae33e40638d3f00861bec01c8dc30e362a8401585fd1546107c27981cd09c213747158eb90c1630ec70a8ea51a0232fc2a982170d2632b42eb8ba51946148c2928093039a13cc180809104060962049cd3900ee1c6472a8dcd19de208454d8a411dbe1aa46958ecd1d9e38cc4ea89d31c3e16e42ea8b0a80f70de41bb86cc807300ac551841f09e6293c55085fd039a13747158eb90c1630ec70a8ea5153e33e46128d3f1a021b5c06380430df632fc1ac82ff187200e468686a71a2e0bac183807b1a720664656891f04f22dd46e7821d137e149476f81a5034e0e3c72a86a9189a3ae467c8c2504f2373c4df88210d522a6c7668ecf14822cec4ea8d2b0b720aa203dc0390d4e00ac551841f153e0bfc3638c39154225bc0e688ad09e6293c26e826b0c361ff4157805701fa1a2c20281a5034e098c1c7812d0bda3274644818d12b500e6550802b0bfa2a8c20f84f3039a13747158eb90c1638547528cf9184a34fc68086d7018e010c65f80391a7206645c98cad0bae329403b8e5500f6290454d88211bb2304203dcedf0d4e3a940158e2b154217f470a8c250dae33e40638d3f008600e469c8b93188a34043058cbf1546066465685d7194a0874292873309e6107c0e684dd00ee39545408a9f05fe30e45278eb918761d6441b82ef0f6e174c76b88811d9a3b3c7568b3b13aa29e42dc8e330baa387c6e78a4c80ef0de464b40398056)) (q (ReplayFast.packedGroup 6 0x37c4ba858302b214140cc80d501b21824163802f111e001400b81bf0c760244119815b1dbe309436b8cf9018e34fc0218cdf17263114680860b197e32b42eb8ca5043a38ac61d8e551d7204b40b08ad480e301c457140e19d9a3b3c4e589d513a2268c07041618c0617520adc6a7153e00ac0138edf004a037c45e858312ea309436b8cf9018e34fc0218cdf17263114680860b197e09ac0cc8cad0bae329410e80d501b21824521829b187606fc75c850502c21fdc3f787f50d5615140d286cd0c3a000416380f102b6313c301810b021a083c1a2806509122d1a0adc30317e605f41ae82db077212544e1821713ce2b34103855918820244108815b10f505f645e858312ea290c7158e551d4a16cc53382451d9a3b3c0b3857f15ea27542f1887b130e13120b0c58312ea035406c8609153e066406f802b0a0a056436686a7061a0b1c01786e9111e2dec0c988ff159a32c4251888882b705844b340f1804a035454f81bf034a1874366802b0a0a1aac0138edf0b06309436b8cf9018e34fc0218cdf17263114680860b197e066465685d7194a087406c86091c5630ec72a8eb91d4a02ec0018ae50e26059c1818bf301e209120a7cea5153629045408d1519e6033c0b3412d837e141435585831d4a056431e863b005e223c0b38091000a09145618203141a0d74028814f0d9e0ee4109812e81ef3b7c2c18975117a290c7158eb90a0a3a9401781590e1e14bc1088245108a06740c989c318ae23f44c4898703021c4425389d90db22b8c4e88d0681e314141638009005e0afc3fb8d5681c30e4c2c74025948638ac14d8c3b153e00ac013860b037e395475c85051d4a33e46128d3f1a021b5c06380430df632fc0cc8c55195a175c5d28ca3060e1b1c0708425083e10842c18edf01e234e4139827b05061b34042809d046629ec652821d1bb22f7c68480251d4a33e461280bb15ca196c1818bf30489009601282450baa314453486031a9a19a4338820f0e6610ec0028d1513ca279c2dc888f104205e44748afb13b211740be8e1717b20d2c513868281e325d445e861b13e2130a070ca9f0056009c14d86c7184a1b5c67c80c71a7e010c37d860b1a0232fc0df8199195a175c5d28ca3060e31547158e551d72141475280e10b063b7c4438d3904e6329413d82830d9a087407b8085013a0dcc1198a7b01e206fc015850501c20a6c0138a9f110e1b34042823301ee0dcc04e8cf9184a1b5c0638d3f0086182c6808cbf033232b42eb8ba519461bec1838d39194a0874139828304f63b7c7158c3b1caa3ae475287130e1e009412285f50ba903c6474802f02da0b34167833114ba083c6e18e171bb2000c6e68525137e00946f08d4a804b29ec2d78025029a100c29b40e1953e00ac013829b037e31540cc88bd14861414000830d058e1a9c36389750b0600bc38980f101c21c4438a858312ea0c3445e8a4310121e4c3cc82590dd2125463b82db15822514530812c81c303840ad858312ea178c63b85390c3211a43d4415b911e2dec0cb8193159a2222096c49f120104a6422819d10e903c62c18975117a290c4cf80e518ee18f431d888f01220014119818d080a0f1c094896081cb186407240e1858e0c3428284a312062b8c2678cb1093205ac02b8815138221cc113847f13320ccc13989db07fa2aa2017cc7f11d1009e015812d0362291435380270a8e201c1d688bd01e1009e61286d719f2031c69f8a9f005606c40178421084603844438d39188a010c5c986a7084a31646ec8e2b080230ec305841f1a02343468b830f0a0a3a9465f86c70332069c24686cd1dbe32b448f883f06ea02142da807d04f22dd41e585ed1b9e24845ef8d0907a632cc6e1874905a23884719889d05ea056c2c186a7148a3ae475282a310121fec62a81891092211c01382f71716275c4ec8ca71a2506262c188bd099a06ec4e18875130e279437781db155e2764370415b890e056c42488470c9e2fb4234415b917a38ac5228eb91d4a133412d8875128e059c3008b9f11b2385a096caa3039a2b9a017c1b10d4e29140178547100e0eb45de80f185c62d642f9820d02ae159c44780f0805f2ef471581b11a1a30ec1758c250dae33e40638d3f00861bec1838a9f061e03744438d391a02345c0158199123e2dd410e8cbf0c1632b413c8dcf18de32e42c1897508021a9c2828ea50d8e06940d38375150e0f4c6e18b0b0bb21d240ad802b153e0c3c06e81a5034e0dd454383cd07aa0f4c3638bbd036206642c1897508021a9c522850500020b1c21982db045e2a7c01581a5034e0dd4163830f05b610cc06e8a8707a61b1c0d8858308021a9c52281cf04ba04b40e68a9f005606940d38375058e0c3c16d8cbf187606c406e88871a72182c6868199195a09e467c8c251a7e340468b891f16ea0bac6e78c6f150e0f4c2ec8b0b1b861b1c71586d7018e010c37d8307043a32e476f85831d723a9440487fb036e00bc4f28acd0dde1c044d08dd90dc21a5c76782d10fea0e54710875d157238cc4108e17173d00be54f830f01ba00ac0d281a706ea2a1c1e982c705b606dc4cf87fb10122ef40e781cd03aa09742198001079a0f5436381990b0625d420086a7148a26ec0de84a7005e31040c487f5049e14c4333888f0422250c5b88708849f08342b18575111a08440e38cfa825b) (ReplayFast.packedGroup 6 0x182c54f8199195a09e46e78c6f197203dc2ec815b1c56370c6ec82d1161638847198ea51caa227454d8a4102fa160c4ba8a4502c22b3407c8845033a062207cc02b004e39540128a4512ea160c76f8a9f033203dc0ad81cd1c5632fc61d860b110e34e46868cad04f2053c6e78b0b1b8637641688e211c663a9475c82eb18de176444e8a9b1482309436b8cf9018e34fc02186fb060e087465c874915021d640be816113ca279c3638acd1962062c06f81a5034e0d7425f88bd0d4e06340b88c5513860a8c620825b111e084450e83811282254407c8c570a3a235470b418d959a1b1c37082590aae223a0c5ceb9030218ec5928179184e10744228189832618fa0c0cea50fee1fbc3fa875d14f23ab44408ec110ba3b4c766857f08861904048833682fb22f472a899f141a147470b80e5157217e20b0c02b02b62a7c013817d1d4a3ae40138e55004a30ec4438d39029e34341758cbf0c162a7c0cc8cad04f2373c63780f70bb22c2c6e18dd905a238847158e33113a2a6c520815b039a309436b8cf9018e34fc02186fb060e087465c858312ea1a9c522802b094e349c0b080df01ca03c4360874317d60a8c62a86e11a86223a0b0c4a7033222f476f8e551d7205640d281a709120d740b88495133e28340b085f882fb06940d3835d1d4a39540128c3b110e34e40a78d0d05d632fc3058199195a09e46e78c6f01ee176461286d719f2031c69f80430df60c1c10e8cb91c561d245408dd91616370c76f86a7148a3ae424a89c10636212421986cd01b301f417880030efa03620b8c7f7039a14144248af708661b34541808500fa2aac62a8049115e04940918aeb11190566353858312ea349c76f8eb90b96056444786e10d8a05c45068161072905c63538d27111e1b843608439148a12544e088470992203c15c821115721a5413484070315058628e8ab91c2d056e65f8c3b0c16009c01288871a72343454f8199195a09e41758c250dae33e40638d3f00861bec183814f043a3b7c72a8eb91d4a38ac1228ecd1d9e120c4e9809881ef32fc61d860b004e00944438d391a1a2a7c0cc8cad04f222f41758c250dae33e40638d3f00861bec183814f043a3b7c2c189750d4e291472a8eb90056141417f82cf0946240c3638cb1099e2b8c0b68b3b0a2203c47158099039a03dc28880f112ea1a9c522871301fa16b413a82a310e631544ae80d5141a260207bc0f7141a17e44ad853110e6314a07bc2ff034e240c0b2835d039a141425182cf099e32c436381990d4e29144c0849501ee021406a807d1556212462a8333024a048c58640d99a1a09e47528cf905a23884719889d153629043ac812c8133373c6378cb9124232cc3a48dd91a1a3a9461282451d9e27542dc8ba71042036471980991c41053e67c8c251a7e34046868d17036904b66868ea5184a27d40968ead11023b0442e8ed30d7e09b42d7412d984a29e46148d4d05e503c630c861501ca038669d820c81b3053c5378d62804b06fc01280d90842108c0bd80e10fee288a070c02719f2309469f8d01153e00ac65f80d901e2042c01288bd18be21843088a1b14c2299c76f86230b0625d436b80c70086182c5d28ca30df60c1c10e841f037e395475c85051d4a172c22c865f0afe02440968235193203844398922825b06fc0158505153e009c67c8c251a7e340465f80d901e2042c2c18975004a116404882330c22286c5338a610b9615fc63b88bd18be290c36b80c70086182c5d28ca30df60c1c10e8dd917be342476f8b15083e109472a8eb91d4a039c096897508b2024428282cf10e605ac2258337172e09fc4e188450a2a1b1c0bc412d9b8637346f08b8f1966350470f8e1709b205c2086cd39197e30942ea8cad0331042e3058ca51a72221a078cc250bae066465640d9804e00943088a9f0056182c0df8e551d7214147528cf9184a34fc68086d7018e010c65f862302f63b7c0cc8d391bb232b46228b930bae31646528bdf1a12290c45e8a1b18be299c530831510c203643fb87ef0d5603c471588bd18be21843088a1b14c2299c4c58a431bb23b7c2c189751caa3ae4752890310e621ac363816d0dc609c4389870f0e4621e43998e1715f6208408581670afe339c57a410b9a2a2834508855904460844176892a81e3370c6e680f11396059c2f08ce881e303845068a110ab203c40488b091446002411040d9804e32fc54f802b1d72182c012862302f634e461286d719f2031c69f8043172634040cc8cad0bae32946228c59117a317c4308611143629845338a431dbe160c4ba81bf1caa141475285cb18ee116432f857f012203646e18dcd01c228345088559111e042c11c8184821708040b686c711d103c662f88611316160c4ba86110c8226b42cd841b125503867158dd91bc222f45218bdf1a1200e45c786a7100e17cc2f58469170a078c3d440d99a92240a038c19d03262c82012c6c7153e00ac0138edf004a037c45e8c250dae33e40638d3f0086337c5c98c451a02182c65f8199195a175c652821d01aa03643048a431c5630ec0df8e551d721414752815b133e04b43fb87ef0fea1aac2a280f1034a1b3430e82c701c201c445e8a0d06ba17e41dc840d042e2e02038c2450baa313c301810b021a083c03282d5091201c4586412d804a0354366802504ae2a7c0158027004a))))) (q (q (q (ReplayFast.packedGroup 6 0x30446e688211bc22a6c4ef8a411d5a1d6453c88371c660b9470f87b7171e174c3be8bb8805702c405786190bf1009e05a8743091d00960128a9f00560154027802706161b3404e85b4804f2a7c0158025004e0154027841703322e440bd81a5037e18444ba8583096e0a6c45e898b0a7a1b1c18a8c0700fa2fec22c8179184e172c20e84d50c96104a03ec7f718aa288c090811f18650156551887f06e60dc4366404f953e00ac01280270c2225d42c18417096e0664027830f061603743638c070d9a072c2da88bd148e049c5ac8c55184d013e2a38098804f009454f802b004e013c18580d70d99013e72a8a9f0056009401381a512ea131c0df86c719f2309436b80c71a7e010c65f8c3b1aa634043058ba519461bec183810b043a2e446e18dcd18de32e476f80550536145c2c1841708ea1414443807d061a122c30e8a8314460d0c10c809d18aa09ec1418a7b028e37640738ccf1bc22e3c3018cb3021a2d6c027407d953e00ac0128027098e221c69c81bf1c5633e461286d7018e34fc0218cbf1876354c680860b174a328c37d8307021608745c88dc31b9a31bc65c8199195a3b7c02a85170b06105c25b8505180e1264250849d1bb2378403e82c705b22aec5fe8af702920ce46598c9907220e1c70b8e3f017101f614d8517034a06fc20b85050d9a2a0c042809d18aa08cc64c8a7b02d608d457c814d12fd01560d28c9b034d009e0158025004e2a8c43f837306e21b32013c027187634341758c250dae33e40638d3f00861bec1838d010c1632fc01580251aa6221c69c8ca5043a11d454f8edf172206646e18cad1b9a09e46378cb91616176402a830f1caa013c6ec82d080ab2a7c0158025004e30ec68682eb184a1b5c67c80c71a7e010c37d83071a02182c65f8d53110e34e4652821d1722370c6e68c6f1972105c0cc8cad04f22c2c2ec81a7034a22f476f858312ea11d425b8505180e3764168804f1caa0c2c20083750d9a01f410c8055111a222c1698bfd115e2bdc1fb82d7138d01564a9886110c63172027cea51c561d245408e211c661d5c44e8e1715361ae46af40278056009454f88bd082e14140e68975096e2e4436381a5034e0d744718c710d9a142c287846108ce0864042807d004e0c5424583430c4a10bc66782d302da014405b88250a2222bc10683470c3210141878960804f160c4ba8499180e2bdc250802702da05a428888af0ac62232013c44f00aa0b4c1b38888804b0094551802b083e1f3c1b883730d9900960138025009e151c04cc975117a0b8c2b1853c809f009468680271caa3ae47528a9f184a1b5c67c80c71a7e010c37d8cbf18760bac183860b110e34e476f814f043a013c20f8199195a09e471582451d9a3b3c4e98d0d1d4a33e413c82451d9a120c04c404f804a343461d82eb184a1b5c67c80c71a7e010c37d8307004e221c69c814f043a3b7c2c1860b12ea291472a8eb9005614147528a9f197e066465682791b9e31bc65c80f71b862c2c2ec815b039a38ac6ec82d11c4238cc44e8a9b148205f407c8313061a03644f2815913b21b1c0d286cd06ba2a0c10c8085155617b40b08619009e29143fb87ef0db631541018511050e08343e183931185013e0948a9f01f20c3406c81590d9a00ac0ad8313034a0d7403e80850d8e129c75c8ea5004e39540128c3b110e34e40a78d0d05d632fc3058199195a09e46e78c6f01ee176461286d719f2031c69f80430df60c1c10e8cb91c561d245408b0b1b8637641688e211c66227454d8a410eb2073476f858312ea1a9c027888f0dde155a027ccad0a0a33e4373802f02da0b342178201009e039c1078003025905864f28315117a29142fb89611422121c52c82a30ff61bbc62a83930dce1f0c538415981b22a7c07c830d06260c5475c8027004a3b7c6868c3b05d6309436b8cf9018e34fc02186fb060e221c69c814f043a32fc3058199195a09e46e78c6f197203dc2ec815b1c56370c6ec82d1161638847198ea51caa227454d8a4102fa1d245408759039a160c4ba8a450056141444581a305a6056406f816101f2122a0b0c44d08521b1c366816d02d60d740428aab0dc6315464c85ed111e1f0414341598b0625d418a888b05a6068c446830d039a066445e8a450a0a17dc508815913ce279476f858312ea291475c818b03021be421c85cb0f12117449a4159889a1b1c366816d010a1b8c64c8a5b111d036654f80f9061a0c4c75c8027004a3b7c6868c3b05d6309436b8cf9018e34fc02186fb060e221c69c814f043a32fc3058199195a09e46e78c6f197203dc2ec815b1c56370c6ec82d1161638847198ea51caa227454d8a4102fa1d2454086a7148a00ac4e0831b02b2129c0d286cd06ba03620acceb9004e009476f8d0d18760bac61286d719f2031c69f80430df60c1c4438d39029e087465f860b153e066465682791b9e31bc65c80f70bb2056c7158dc31bb20b445858e211c663a9472a889d153629040be8495108e03e418a81cd0b0625d4015888b02b21854078880f0a220b9c24541598b0625d418a888b05a6291475c8edf02fa1a9c4e081611d4a39543a48a810eb222f42fb896102b2299c53089870fde06045a68aae82c3275c0e3888c81f33ae401380251dbe343461d82eb184a1b5c67c80c71a7e010c37d8307110e34e40a7821d197e) (q (ReplayFast.packedGroup 6 0xb6c0178c2b1386274c447419392ea160c3f8863b012206940ce8bc90c3901562b18583128a186410680550f8d06264ba8aa10bfe064c2e688310e2a1c4430283e680f7009403d81990b061b1c599407b80f6013c0128161141a0f0c525856280f72a7c01281990fe2107c0278161140e28345088a0f12ea292c36381a5034e026c1e1807b0e261fcc1e48193094e05b4278844d05a603fc34b87c680f7292c4ba841f140e2834507807b042213c41ae8591031225d42778cbb12ea1fc4415846108ce0954615861913ee0b4c4b08059104a101444c8b0c8327160c3f8841f102613cc017418991fe064c41241058b9a0e24082416182c2147c1b983710d9905864ba81610332160c01287f11542173445287bb166e037c363829b113e16dc54f8a7b044a103a0b0c1610a3e0dcc1b886cc82c306640b08c3b004a25d43f88d391b86309436b8cad042a2bc437d849b191e2e4c2918d0d009e2a8470a85cd0f7614947528edf129a255c0d08e55197e38ac30585d70bfa18b43998b89150228cc6e68cef10422a6c6978a791c66387c59186ad0d8e227c2dc4161804a2cdc550851f06e60dc4366404f809e2a7a0a9ca1300560e5204dc5e30f5e296203dcaa112fa14b203bca4f0d4e1ff4539404f804a0624604818912fa00942e687f10f7613642bc804f145e039461785070289013e69c8dc3184a1b5c0cc8cad042a2bc437d849b0312009459b8c3b00ee229403d87f109b225f42e68579034232fc2eb85c50be22e4c2918161094e1eec363889f0c16069c14d80df034a107c76f8e550bfa160c51f8e150c5a16dc71585250b7229ec3998b570136027430e881d1bb2013a0a2ccd90e7101de01281890f761fc44be85cd00ee28bc2bc895501ca30bc453873880ef06640c4802500f61b1c3dd85cd0fe225f420f8ae700ee048445284d90af225245f282e902a6227c40f882f10760f2203dc02500f606240a287ba82c3160c1f58d59125905160728cda820b20c4476407b804a06242e68301031200943dd8d0d184a1b5c01282bb0bb6370c69c849b031225f42e686110c32185461d81a1197e34fc5788ccb1726148c4528199195a1fc42c184f50c16175c76f8b89146637346378cb902c2293c03d80250312058475c8d0d184a1b5c15d85db1b8634e424d8611034234fc5788ccb1726148c65f8199195a175c3058b89146637346378cb90c32185476f87f10b9a307427a88a50bfa30ec20f8ea512fa0c3c57381b51c2a18b471584bf19de1ccc31788210afe0bd43aa883705de1edc2e98ed714822f8c7198e1f16461ab42dc889f0d8d01ee71581451caa370c6e68c1d114a25f4612882f10c220944ac8105131215c46ec81b700f50516106872d101e130434481450b5a1b9c138868b04221c444288987131227345b58916836f378445541619a1a309436b80250576176c6e18d39093618440d08d3f15e2332c5c98523197e066465685d70c162e245198dcd18de32e40c486190c2a3b7c2fe8c3b083e3a9425b8475036a0c3c1898e551bb238ac6f088ab1966208454d81611c66387c70a84df034906d62c186c7180e24b41f5419796d619ea0c4c025154206240cb81b5083e13c445e802b036e037c30d8615100a1b1c0d281a706ba1fc42c1823f0b2230fc52880e50a0e158c106826112b2211c16989c3005e2c9c2c941b792ea06dc4ae41bb8d4e201c2aa41b5832e2a843c8837106e61b320cbc975004a065c0db8aa109e2107c01281970e6206244ba855f03321b1c0d281a706ba1fc42c18591113e29440a281b50c3203942838255081220ac5128211111e0f24017877b05a6041441241b78fe2160c0c085070ac506d64ba895c8363195c24941979542147c1b883730d990626550802506da0c3c0c4897503620c3c550836d12ea062401287e70c362b9c2c8841f0e6e144c36188bd0fc21fe440181991846160c2838c65047e060412c856312ca261c6838a290182185c56d86ff032d06c647380dd0d8e1fc42c1818115ce164420f84f10832294445e85070ac6067430c894901ca08341308055908e20ac169882d00a906763f885830302158c3638c770c7602445e486cd00020b1c16d820d005e164c56d89f70dd61bcc36f4197871a08420c6c4b3093a12620c4c30f154200940c4873112ea291c52588bd03321fc42c1823f0342107c278818b097e12dc35385070ac603c44b285cb18ee1b1c244889f031a2cec1c6845310a22d220c6c211111e2c5a0a2c5c70f5e05120c5c5830fe2292c3638c07055a24b4592856303461144662821083132b9c55041818b8211920bec9f5112a287a0bdc6bb14a505e629a889c82e338ac3a441618e6a29e45408d2c82b7085c68641598f7a217a0a7cb5f12d105366ae8aa0828f166c4e7814682933a942978af31a31051e330859a825b234434241298efa090453f412794de059a090c41f09c5047e106873d0d422ac2086c8bd148e17ca085c4a319b903e654f8033183e083a042c28304bd013e6e68de11d723a94027808481ef1df4332404f971e2a043be8d0f17aa013a01cc0390e4a352a06cc98b117a228206bcbe90d6d02e66918d250bf627d43e18298804b00940d040b7915222da05ac7410ffa2faa04ace1f0129026602c870c810b3ae47528c1111f101f602c806480ab223c017404f9d4a) (ReplayFast.packedGroup 6 0x9a61108c6084c333ac53b8c9516e9097e011877d163d08ce41081790bfa08ca12dc9891491040e58081030e1109664168c5a84af2cec3d04255884e0bec1ae8a94820b186408242539652093e0388210848b330c66341af8bfa06ba080caa112de1734459867b06fa1fc42e6872f02021a343d68782820325bc30a81010ed908e623a8eb910c908d62d58b2b055d08ce70b8b7c845f1144108869b0f5107c654d832d0eaa076c0f882ee8413219410941f599d6328a0f8ca4104021eda0f6c1f503e207b41048c6c8253343c448812882c302ec0b04223819a036c45d4027954602c401341b38dae06cc69f422198e6324c65042159db212aa109ced91809080e76b86d484033b5c60241ef9d5e3b020f1cead0de1076e76f883683ab3b7c3ad41c79dbe17ba0decbf50e9106ee292874883732fd439941b58b0a1cca0d7c5850e6906b65c485f083571acc394419f8d66388204cc2a3035e026203bc72b00ed067626f8aa2808301045504055949e0152090c121154502de05b8aa2832f28ec551418b97fe00920c0c1a50d9a2a0c0e9417b8c32094a08bc5fb05322de2081c103022d05c639887ad056d05265518a2f0e6234f2082c5770f6900e601c8a9e809f25f40824039807207340274039807200945518a2f0f762a8c0728c34812b18642ba4039807207340274039807206fc02740399c2e370c6868c250dae009415d85db033232b410a8af119961c6c5518095110e34e45c985230a4a3b7c752860b0fe208fc2c181b51876292c45e89751caa06dc2838a67034232fc2eb85c5146637346778039097e12dc07880e11d7223ac3628dd90afe227c6f08cb51a8100e60128aa3012a06644438d39195a06d461d8c25034232fc2eb85c51466385c6e18d0d0dae0aec2ed821515e2332c38d8b930a46149476f87f11caa1b1c44f81491d7238ac6ec80388293013c0e780251546291c0cc81a712ea105c0c5830d107d025602781bf154622f44ba8025009e073c0cc85830fe207540cb863a809f013c04a88871545051e25b84170c9104a66f68def0ea207bc2ae87bf155d025604a802481b3008c0944095953e05ec0278aa3117a25d469c8dc3184a1b5c0cf8199195a2fbc3f885830f76286463b8af1030218ec5508e170df6024424d8edf1486141c2b180d914ce051c55187f112ea31dc2c181810c76141c2b188bd082e12dc04a81ab12c2101414d81490d8a27dc44f8adb00b208442778499061a06943668a83177505265518507148622f41ca820d0f8e2af4169888f033a19343af86e70d8d051e75c8147187606b472a8dd903721b1456d889f0c3e2bcc3938525034232fc2eb85c50be22e4c4268bcd02e238ac0a441b9954622f44ba87f10b06060428385630f762a8431d80911486286463b80d9035a2584202820d00022af40dc80d50d9906e614d87f118ee1b1c366889f013a084427f8132835b0c3c4a380dd080206940d3837517921b343048001058e083416d89f711f601642f6878a828f25d43f88583030208fc3118395028d0676284802f0d8d036655185070ac6290c11f85830fe222f44ba88b9036e14ec2fb8965037a067406c86c513ee109420289890ebe227c56d8059087213f413880dd0422149c566838d0ad1025620b8583012a32ea0d5c7f112ea160c0c08c770fb6188c62f8441094e32ea0cec4b7082e160c4ba85f712b6126404ac09509de223a0a3ca431432067455e8847028e270a0cfc17b009e2a8c45e897501be184430c8615053606643f88583033e25444a286c7113e290c072850704c208340d588c3108e17b44168a7b111e0844474866f10f61dec3af864c833f013c30c8615154622f445c417b953e013c551817b12ea292c0cc87f10b0618ec0cb8dd91caa1eec70b8d391b86343461286d70576176c24d8bef15e2323c5c985230a4a182c6568edf036a30ec0d08cbf0bae17145198dcd19de37844558e1f02f2067c3628adb113e187c6b18e2b1c65067e55183950f0230d20cbc5070d4e160c3f88a470e62026c52588bd032e067c5238731013610944cd86c70ee21dec49a86e90dcd067e0dd84bf01c21b1456d889f042221144dd81b9035a067a070c39501c106f655188bd0b7622e44b28a290ef61b144af4197882e12dc0dd417b809e2a8c5238731013606d461d8d391b86343461286d70576176c24d8a4b117a186476f8199195a2fbc11f860b15e2323c5c9852301ca07540db850709a230d41cc82551caa299c3e38e17157a06841698525111e064c65f85d70b8a28cc6e68cef02e2065c20b80f11bb227946f08bd911561ab470f8b5b02f5065e28485830fe200bc363417b82f205ec0cb41bb92ea0c3c0c541b7954600ac45c41b595461cc43cb419d92ea1fc42c18181186d065e54d832d1a41064e3538d0f170a1fec5654105820a084204ac30f096e1b1c4bd40399b86385c6778dcd1d4a378401c8ecd1d9e120c5d38be910422e3c04a4039909a385c6e68cef0071062653c8c3102f5058606981608073378401c41618e6206ea02ac72b0f5a1a7c1d8404f804a01540278b3d02c229b428f837106e61b320b0c7bb154101ee550834b032d015654f802512ea06642c187f1030205840278a6714c2107c03d8a07141a283c4ff86c7034a069c0c484f106ba228c283805518ee064c541830d058e))) (q (q (ReplayFast.packedGroup 6 0x2c0038c8a80170304550800702920d540608aa1001625ac0cc80c305cd002e1aa81990182385455085fd1b8634e40d08cbf05763434005849b174230ec1348c7319962e4c291804f19de20646ec887d153e39541818b2f15360cb40bf80c11542001c2fe8e5508ea3a944f981db05ca1edc1008d1b14f238ac719417f9d7238ac0bf432f8b021c4c40b82a485f72f3c13040c18182001c645423f83b2107c45180090d99030600381b706aa0cbc52188bd000e1cc411f850712ea00ac52581530ac6030466d89631452262417d82b713ca038215bc731130e0adc1c9431f84662d6c54d819f148238cc1008189063d0cbe551841f06572a8c3e78d54863f21940e3831e864b1fb41408cc0863f3b4c2df82e4809f34e4027431b8e262f142c48b40845f036c06780cb100e08ba07dc19901f50c4e5238b58854b1604609404f8e32066417b4007809e001c0cc8c2306a903ee061829b03b2181c363889e800f001c452804f12d60a9459e87d314da1f7418981a106361604389838101f6191218dc8e5106201da189caa30f2207741b886cc854b0d5402741458a0e22944b58c3d028a141c452896b187a188466c8c36828b1cec0a24299861631ca0e9c3930d15064e3fd84b8809f06647158e551b86013c70a8cad04de068465f860b10e22bc466581d314da34e45c982bb000e2d84152871919de17f45308a67145e064c6ec887d16fa2cbc54d8ea51a1a002c38d852310322a04061896b1c6629e414c82e78e620f0415186c7119224d4296876b0ede0f22152c5070e62343417b8c3b0bca06c430884a8832729143988def03260a945878a5883a70684003804f05ce3ae423a8ea51caa370c65f82bb1a1a002c656826f0c1621c45788ccb0e362e8461d82f7176e148c2fe8e1512d622940e98cef10322a045518dd910fa0c4c5978a9b13e6076c17787b70402346c53c8e2b1c6509fe291827e8627293c5be8d0f1122114418187d90b9d0c0e5be8d0f112211440618a4f0fe20f0414386c70bc6227c57942e79b8632fc15d8d0d001632b4137860b10e22bc4665871b174230ec17b8bb70a4617f470a896b114a074c67788191caa2a7c6ec8e2b02fd074e52782bb0e3234e424b87cd17a61f742e7809b0ede1dcc1e487d482ff370c677887d1d4a2a044108a9b03e229047668ecf0eb2275424181db17d20bbc5be81d2809f013c551841f02fd074e3db8e330dca084a0bfc3031545013e5368b6114c2299c0278a0d140e2a7c0d080c30e62026c20f86a702fe1a9c06183c11566069c0d285ed02e105fe1e082a315661b1c0d2893517d617b43d5876f0ed612fc0e9855902fe1874603417186ba074c0c0861d058e10c2027c007145e30d44ce8507148a1cc404d817114962ebc02782e70729001e0038aa10626001c536835486272a8c3c8837106e61b32184c1a50d9a187400082c71a6e30da0c2c4f106ba30fa081c731100e06144c583ff0205001e00383088617317c61d43099546107c5508303839a069c0d287c885f32a8c0d381a506ba33dc04b421585460f02003c2f9140e29b45338a611b86068465f82bb1a1a34e40cc8cad04de182c4388af119962e4c3988e171d4a3954715809b174230ec17b871919de064c17d8eb91bb221f41198a9b14821b1c0d381a5000e2a841ae8ea51b86068465f82bb1a1a002c24d8cad04de182c4388af119962e4c2918e1705ee1c6467781bb15021d6443e8b7d1c66107c2788a7910ca084c10a82ef0b7e3b4c0b3852f0b021c4c3f880bf058e00ba17dcaa105f5001e7208e3f123a245425a85830fe22ccc683861f0f56001a17dc1a7034a0d7436380c30d4e107c27887f1039a0f045898ab308c217b461582c70301064e4488af30326273c57742f99b86068465f82bb1a1a002c5368d3909362e8461d826918e6332c5c985231c56299c5308e171d4a39540cc82f70e3233bc0dd8a810d8e0be40bc8e3315360a6453c8e3f1c82247448a84b50b061fc43738b331a0e1dbc30f80078cd61fec00342f9857634345d08c3b05ee1c6452387310136370c2c18b3315e62df46ec887c85ef31cc65f8cad0c162f3c54842f39502080a168ce330dfa0b42178c5fd165d0bb62128c3485d72ebc2af85f8836f2a8c45e8a4b036d0ba65e68dd91099040e523878f183104060818aa1020a0402081caa1114a25bc2e68039039a2a7c17f8103149e13cc251841f18722e4436381a505d600e454f82ff083e069425186c7187213cc0e682ed15de0abc4ea87fd05d22b8a176caa112de229408181990d8e293c3f885cd07161a2c51b8a350efe214447442eb8d4e095c5e98aef055e27541518ae308a60b140fb89f884af2a841c583890eca1dd433f825705a62b8a081c039153e0bfc3f88aa112de17343538c390d8e040a174c2c508a607dc51142d197c60b42173c80f15b509fe5eb8cef04fd0b56212849885a30bd4101ca4113e6080a15fc25f196d0ae612f86b082032a845518a2f186a04041ca42ad837638cc4108a8114f22f8c14ccd1b053104164b78104840708041018d1c85330ab414c84751d710ade41187fb12690a662e88298855b27243ac81d505de1b241098ea510c90aa63588244853307541008d28852f3a9435f42838c16098213fc82103e109ee0d9886c84f30b0c436426d98c221b20d9c1b318c1) (ReplayFast.packedGroup 6 0x8444ff8a110a0e171c2d4815f013a190a069c09b084a28340d081010f9e0dcc1b886cc813b2ebc4a88945108e09644d2409b813607640db409b95461cc455181a101362e84069409b83321b1c5518a4301c20e5c3c0877903662a8c5218c3b01c20e5c3bf8779117a06842d681510842108c3ba839914c2299c080850500721ad45c884a3013a026c49a86e911d106ce32189390c72160a0d6c2a3053624d204ec1c715062a8c521829b037e288c0fb86cd0896027453d86690ad227941294151984a071c55188bd034232fc0d98cad0bae34fc30581ad04f634e45c98307148603841cb877f0f021de46858e171d4a076472a8101007202145308a670a0a1ad45c88eb9094638ac17f84990d8e063402783b515c6133c25d85ad02a207dc0f58b2904a62d5c5d3809b043a2f5c6ec829b15023044139882101be2a6c321857f0405038655188bd0342040401c86b51722128c21289fb133e1b1c0cc804f076a2b8c0b687f10b5a290c3538a4b01c22cec2bb8b331a0507660d0810100720f4c06e8bd106d60dbc36641c795461cdc52188bd14da16ec3c08300832b12940ca861d103906d610082390425064e5c18192833b3764608419399fa2d940d5417f837224940da417389760b8203dccbf00f5052630d8654828f29ac12d410f9392043a07dc1c701f5043e1008865038e3b4c07dc5bf05dd025e14a82b081272e0c02ac24516ca2df2005c00b00aa2a8c20f81a7034a0e3c0b0405580aa051c1148a4f00162a7c18780d10e62069c0d28093071e107c64680fb064a043c0f0825d0bda0b045b640938e622a7c00580550802051c0d08aef061e034436381a7034a020c5508d0b0502268451685ab05461ff402c82730436177a02ac14700162a7c0688ba100aa052455181cd0526025c0494147828e2a8c00581a7034a107c1c78161972a2a8a0a3c199028e2a7c00588bd0e62293c18786c7034e06940418aa1145e266c5508a2f0342141c353800b153e0c3c4b5852d065e27644eb8acd03260c6c07e80e110120d2c2ca4149948e1cc42f5822e828f2a7c005830f096e06940a384170d8e069c603832f010614b44b58aa0828b11bc235410390020ffc11a84ea81771b0c4008ccc812f2a8c14e830f03b20344090841f119e13b40c683f91559020e1ba8c208017002c0038a6d191501fe38b8032800f001c04b8103153e002c0d08a43028a1cc404d81a701861a9c52182ff059e0fb42518b91083e216c61c89310d8e12cc25d81a506ba01fc05d82db06820cfc499847d0dbe14a407e407f883e06941ae84a309e20b3c06183e903be1b34041807f131e0eaa0a2c10303b2002c52188bd000e2a7c17f8097059e0fb420f885b096612ec0d381a506ba233c0a48103012e001c54f81a7034a0d740058a4302c233d40a24161834e06941ae841f00160c220a4c0c303ba0a6c479899104aa0b6c1a089968207001c54f8b91012e128c16781a10d4e002c52287310332141c06181a706aa026c525858302060bb4210877518f22afa081c04f0d8e2b8c0708b3b16660c6c10840d3917a040c36340c18c6210e205dc009058a0c1204bc0970342201c55085e500161cc44588a2f000e128c54f8b91148a1a9c0b0899b0d8e013c1ec409786aa34e40d0860b187631cc65f826915422a7c0cc8cad179e06b45c9800b000e2e445218eb909463a942fe88b1145e38541538e551a1a0aec39886a705ee376462c899b0e322f7c57d804f0d8e20640c980971542001c00581a10186128c52188b1145e1cc44cd86c7009e026c35381cd07820c9415180fd126a1c2c56387b10ee62c644b68850812f052461a8a6114ce38ac4108a9b05e63b3476789cb13a2268c15b8c6a80db2ae4070400b80da002c04b81a7034a099c0ce4097812e01b40d38aa303ba10d40ec86cd002e1f2204bc007153e01b400586f50bc6293c35382ff15460b3c2788199083e128c61c8c81167624ca03dccad04a101b600587e50d8601b45518aa1114a001c0cc80970fa61fe43e888030b9a03ec4b588850c1a13d44c3807b03e6341a04bcaa100da002c54f80071546076404b841f09ce2294251804f05fe216c25d84b304c60684361826b1322030405d80cd07fe1c4c0b98a7b0e1616242f6809d0d460aac2ad40c183421b0c157838901a614ac3cd80c081a7098c0d086c304d629ec2f6809d05560e9c3668405000204c402c859707650306329845a812f0fc4256890680db2a8c20f80070946068400586c30ffa2a84027828501fa01645168077114a2e8437a8a4f01a617b413189ed080a2b1a027c9e3196100fe4528b52807b1c4c3834033827a00fc1ab806c8017001c54f82ff00162a8425182cf12622a8455184f1059e107c25183e9034e06941ae803d131e0ea2005c355114a2e842fe8d39034232fc61d826918e6332c5c980c31a1a2a8c15d804f1bb22f7c6498b11043a107c00384a3153e0bfc363835912d6395415a8499034e069425f8e2b037200cc167893106ba002c5b48096806738ac0d08cbf149e1a9c75c85fd1a7209a46398ccb1726343455182bb009e107c70a8c1110423a940198e2b10422a8c0d08ea503e22ea410a80fc806707c47668b290782173415180fd04ad002e17f8aa309e20b3c20f84a310b6069c0d2835d012e147c219825d068200cc2678bac800f)) (q (ReplayFast.packedGroup 6 0x28442b0896b1152258c50a8a0501860f0415182810342002c36384f308561e5447888f70d0e11a4077857b119628742a784a716360f7a0dbca47050d06ce25b8025050207340d2800b02c625ac215820711ea021c04081690d9a187400482c108620b64603820f05a62bdc1b4889283230a944208c6882ef291c2f1828682cb291c4b58a5b019a0844418882511be23bc2f68405025e1bb449a4149801e05220b1c2b5153d04e6447820d0b120e02090c00f106900f601e8a2d02110396286874481bf03943eb81a7034a037c1ba8a9f061e308206fcaa1001e2a8c0728139129e25544ab894902422a840078aa3148e037c07281cf050209cc151893b0d8e253c4a480ef02860e02090c4691546291c1ca85b1108e0482072c0e5001e290c55140e38d76038a072c957129e003c3158aa301c9052e6568105187618420a3c87d00f9051671585fd05a102d635381430e16061c4f280b482871c4c387868a825f04f44d9412d954238542fe8d32824304b4482411d820a159c61d410987120432075c3fb0829038645e8aa281572a84282808d18ea081c22480ab074501f667c807c81bb262c2c585eb0cb1032e45e85eb028903166778bcd04be2ed205ac8490a91028e0b689e880fb2df415f809280cb223c108869d0ced003e0128a9f080203740d9800b039a01944c68281001e0c441e583dd07a213cc0438a8b048e161c01a813b083e215435384db031a054453d406583662a7c1878be107a2002c0e6841f02c60fcc55088a90802037403e83c1052a1b1c0628a4703422bb442a828f09e6028c114870f0d360acc04c818700ca0d2442480f3041e31f409783650bda33440ba8177142a0d12051c1b3153e0c3c5f083190016073420f816307e62a8445480dd00fa0f040d381a5018a291c57682810146243c2f18967109202d4323884f050d02d6550890f14b6050c103867f01022a9a051c1b3018a002c0d080dd15da01f436383c1052a0a8454f86cb07e60c3c5f080a307a20c640e6841f02c62a84454840110aa0a3c14081ad090e06342f68add02a22b4c10282070d9a05a404882c113ba1f52051caa1061e073420f8163148e21543238747142a1d0c2b180a301d21a9c1088b7b023a20f465840a387a20c64187841f0a1612dc5f3889b180e04241698ae280fb06cc00581cd083e058c0628741148e03740d08aed09e60a040518a031402032c52d86c3153e1b2c20083f3061e2f84550896b019a0384001871300fa066425b8437180e0a94592816d05221f2c227855115b6018c08f407d8e8202d42e78381097e01f457e40e195421f541088091000a0124079820f0446052a066c69b0f7a1e92065c1b30016073420f81630146280450180c501ba068457684f305022ec4349820711ea09dc0408165153e06443618091148e10045f080eb0196033415284a7159a207405a40cd954225ac31687410422178c24240cb8d861d040a340a38366002c0e6841f02c603143a08a4701ba068457684f30502028c361812101960fcc54f40cb818a06cc00581cd083e058c523874114b6028c36180dd15da13cc1408aa1115208f454f830f14da038406580cd0b0206dc0e085810e261d0445486c3083e13cc16988d3005e1f2c5108adb1389070638e81ff02da1b741e48271159a1f8c317834a836f033406583e7012207fc0b686dd094e118a070caa112d6296c0708c17106205645ed821082432ec410388f504ee2a84048808102ca22a411e83e70322243c48689091216223c47487e3153e10045f080eb02420e240a3c82702ea1d2c46541218d86160415282710d5e2b341c98382814706cc00581cd083e058c140828d094a215c55080a311521c72070c90b02b22f6c1c440c58366002c0e1835509e6073414081210d9a06840d384350c360c5c0708a9f0582051c536896b03061a9406241b386ee0de43664161801616945798087027631ec54540a599d60292025c04b02d22c1a0afca9f115e231410741478d86051c18a837705820004521800b09e607344a5894312aa24dc4a980d10502218c248815f14862d4c05d80db10c6051c3618491047a32a43ff89e506962a6467f856282bf10045f080f30816016402881830e7e173c03487fd138a232c14281d703da19ca0a8c053013e02b4556411f8922083c0c181690ad6291c3fe82430f4617a408f414b80a2102a08dc16d0ce9041608d8cbf0c160bea080c0c30da503c606380430c1621c2070caa1058e0fba06ac1c91611029667c860b1945027667c8c93018e31cc0218cbf195a182c5e781f48137176c37d82bb19f2031a042c2a30ffa09ca038c4f303a1012e0258912804b00c4012406d83de084c14b80fa806300c454f403981ca2a8a018c03101360684080803905fe02745c88c390a0e03c2018c071013600c4082803905fe02745c88c390a0e01b2038c1a1020100c6070809b154213dc0e6807100720bfc3b4841f09460b3c42d8b91031a021461c8a4f02ca07dc0b481fb12662ef425d81a706ba33841d280a507c225dc556840513160a5413980d51506095416d8341178200c408c898f10ea052c5cd40e18c361f9c03886c3169d01c6038819881a70704340409d883e35540b0407181a6026c3f880390342107c25182b5149e04045de89330d8e013c0d381a515d201c459485ad0da2) (ReplayFast.packedGroup 6 0x6f45408bc702da14442b18d0d00f6110c76684a7054a291c00c81651d7228445028a1501d21d544fa86b1063d01b62798bc708922a8438f835d01560f8a035c8871a7200f465f8025001e001c67c82c3039a0664656826f1892332c5c98c450076370c29186c715da22f42798e55083e3a945238d0d0316012c61d807b179e0414633806b00de00642fe896b1d722a7c6ec887d00da221c01283c1001e001c20f84f3039a062c1508281034a069c1f68bb106ba139404f80bf06fe26441668476817f221c007806f12d622f40358025000e073414086c7007a0064564816d0a22158c4b18405034a069c20f84f303160f041508bb106ba139404f85190a36093414a8aed148e31ec05f800105d502fe0c080bf0bda092c24387c1140a285407488a702720842036ce1519de01f40d782f115022a6c520875900da003c72a813d02762e2c0878a791c5638ca036c06d110e009400c8eb912d617f4363803d15da107c75282d301960c3465880fd055e0e2460b8a0514022d2a065c4f3001e395414080070d9a38ac5e38e33088a29e4766810e80db1154226816d0a22158c2b08963080a01b4000830d041a32c4062406d8d9a38ac0408e33151629e463d810f00da2fa476786bd13a612040a740c581de0a12037c06b004a221c0078007083e13cc0e6818b050206940d386c7078200f457688bd148e2a841f68bb106ba139406287430ac6032c163845513c207e4037807301e60efc63d40cb910e003c01e80c50e86158c20f84f3039a009414081a5034e2a841ae84e5000e2ec41e0818b00960a5415083ed01b200ec6e18cf91a7206646568c3b020a32fc161826f1892332c5c98e1719de2b240358c671a1a01ec62285230d8e2bb445e8e551d4a291c0c080bf1c5617b40888125024606f463d8a81174e01bc41082d3059a111454d820f1d9a27cc0018975104a2a7c6ec88df115e21f44fa8b0d0d621fac18f40c5883e221c27981cd004a0a040d281a715420d74272800f000e2ec41f6818b078200f45768a47019a01bc163803d004a2bb455081810bda121a037c09f15420a84279802508aa2b844f081f900e6046403a83bb10960ef4290851880d70094443800f000e2834508806b14222834443800f14ce298401281a5000e1b1c01e8aed117a13cc20f8a47003225ac3ef893513ca32c454f861d01022a2c06687b90f862abc1c981ec80d72a840358ac90236158a035ca11141a0094443800f000e107c27981cd031600ec14081a5034e0f0401e8aed117a291c55083ed17620d740668a5b00d60b4c16682c7030202fc2f6820f14b2000c0ac846b11be24bc412406b89e6009422a89e103f205bc03a80031096093a025c03d001e22f4171856318bd00ee0128887039a003c003841f09e6012c25186c7007a2bb4523803b153e1a9c02783c50e161c5c019806b01fa1a9c52380050596216422a8a1509022702035c20f044e2dec50681528077221c0e68025050206940d3800f000e006401d4063804a01c40ca403b95420d7427b808d00920fa41d2803b074201ac2cc403d804a0d544434035801600c200cca9f00320c540d381a510c6218401280c3148e2bb423480351c2a06141ae8abb0d9a060410c85ed0a7e158a01ac0250186006400784b708561b1c33e803d027a00d41aa829b0a260ee457f8a7b001200b4366403580a2000c431886108d2030c5768a47062a22a40658063001604f4431886108d2030c5768281039a17b42f4812f14f6158c1fe8403052a1a8444d8ab1006a05b4102406382ea03fc40d403d8032218c43081a1004a030c5768a47062a17f4363867d1152018c63e89b70079018e0128281039a002c21f80c315da13cc25b8e2b033210ac36384a1093a376406282d700c62bdc227806f06b605b401a829b0a2605cc11f823701020a2a062cea5001e39542518dc3004a002c67c8cad04de031c6248043197e09e438d8c3b013a148c5eb8a810c162f3c675884d08d2030c576828109e611d40e68183163e343403d8bb5018a208454d89f301f617b424240fb804a030c57684a31b8611d475280fb07fa2b14201811f052a04fc09b411f89421274012800b050207342158cd11136215412080090e0a081a07dc87d09e60a040e6800b0306343458f8469148e030c0078e5501f6030c0058281023e098c09d813281f734e403e86b11c6629e468d820101f63b4c0f186bd0d4e1ae40aa816116b503fe52a891a8197262c06540358d4e14446a74019953e058c6e18121187606846398cbf04d200940058cf90086052469c8b93033232b40828c67050213cc71583551a1a01ec136871b0a46030c1e082a30d8e11d475285fd001e25ac72a842b096e00640018d0f0e2606e454080ff1a1e17f46e1800f1caa07344b9803514721ac40b68cc303560a944108c0715360c344f981811c2a2df47198a791a36080407d8ed303c62dbc35e40ff886e06442538cdd05a603fc1c04019836612dc0b18121034200940058149039a0d545238281034e13cc0d280c307820a8c363800f12d622a40b28a11140a1d0c3a389630ac210140b8840512d6030c00c801b003a04f40978c7b0bda0e2443a884902be20944178bae82e31bb40bb81b7027600d463d8389042220c40b8854a836f00940618149078205dc0db802502921d0c0b18747001e)))) (q (q (q (ReplayFast.packedGroup 6 0x5b40da40779122343c51c80770b4901a603480ed0332003c20f8177154217243f4858309e620d40d08315039a02b452880bb8d86229405d866d020503b6007806902ee2a840e084f3004a073420f814d015a23044c5883514a20c540d0886701862d6463e880704e61b1c447884902561a9c0c34069987600940e18a9f039a107c27980ad04d601a410b829b01d901a60ad8c3b038605dc55081a10c361fa465f8199195a2f3c01a8cf90c1631cc675856500d224fc5358a650d86160c309856309821a843fe81cd083e13cc0568a51029a23044b58d0d156206140f68d230bf61f0c683415b82ee2a840128c3b03862a7c0078199006a160c3f481cd083e13cc0568a510d8625ac64287d902ce009461d81c3001e32145328177154225ac01a84f3083e0534460856f1312261c0d08cbf033232b45e78cf90c1631cc67581cd015a09ac4eb8a1f04c60614686815b01d9059e37081a3087205ac4478277043e296a076c22502ce03b453d41c3806a33e469c8199034205ba081c8a50d86040a0bbc41f02ed07061408024836b05a4474870f17d1051e67c8283028d06766868cbf19963054390887082eb3a9468d8d1f036a054a031ccf904c2051a030cdc3001633e413c82c318760884021871b0c16018c6568bcf00c2148c6868b8708ea20347158ea51caa17f469c8b7502ea38540ce8bd710422a0454d89f302a6080468d8019048a0afc5be8dd910f906f652785f2837332b45e78d0d19f21ac43058b86836f17f45df41b399de20620d7ce2b031d01de3fe86a7019e178c03b879f0f8215aa0d5c5fd103100ee70a803a832b2d7c154419390fa2df47198a790e9e27243ac8ea50412054a0c4ce330311064667e8232831f06e40de85fd1a09062e5f48ba716fd030631980c0830b2ed43058b8682cb00fc59f40c9838a335a03cc0c9002a01e20a9c16502a607520c1c97506a1001e003827e83030bac551417f800e07c206ec80701b905de003832a82eb001c17c4101850204020b9c17f153d05c61898aa2812b218c04a4031884a00c204bc281012d035600580d482cf002c545416383962a120a6c1cd000e137202ac055153d03460c98a9e8127024c54f40a5801633e406382c3031e32fa030ccf90149017e0218c4506c1016e0d08a9f06ee058c0cc86c7004a0dac55080d100be10041bb805b00ba01840b3828f029a029c05481710fde18d40b98aa102be21440a141738d4e061c40480a9014e25bc0b9816d064212240ba80590c9d05d638489e5069e0d2c557878d072619e20b9c02504ea129c5668c07031a2b8c38484bb00b211f429441718b060dac5508377029a02a4053815f00b601840b3817110a2050a0b8c6e10dce129c0b68320829b009414786a706d62a84068805f080225bc1aa8d0d1a720ddc0af805b00ba01840008167029a20440058cf9197e0b0c656826f1892010c5c98c450d4e00941408ea5154217f40af8e151c5618cc3f786370fea0df433d888f1212061c4038085101230ec0e7834b15ea041403d864d142e279410e8c630e120c6c5eb817113ea376475c86b11822024c0a2414d82ea059c1b580d100be1004012828f0d4e016c02e80610aee05cc3878713029905d605f864d18c617a450b85c314b218c46218173804a1b840c384a7159a2b8c3848059031a126429484bb08f905c602c8c3282df32b4082416582ca0bba068c0d10049059e1bd88c6806312fc24c400b801600c20b2c6c9000e1eda0b1c8871545039600380e48213042455141619ab62a8a0afca471545054e00381da821b04345514151910e2a8a0a7c4d7154505263e38aa2827b2ae45514139881a2a8a09bc9851545048e5498aa282431b3c551411f924e2a8a08dc561154504661e28aa2822324d4551410f89262a8a07fc5a3154503ee2a38aa281e7121c55140cb89a62a8a05fc469154502b600384e08157267455140a9944e2a8a053ca2b154502865058aa2813f27f455140758e862a8a037c747154501ae5338aa280a72984551404b873a2a8a01ec99f154500ee5be80199c5617f45bb40098092312a003c1a1004a030c012803d15da001c35383c4800f221c01283c109e6003c14081cd000e107c035849d0942012c00484e500de2a7c02580090002221c0e68025050201ac24584a7001e001c3638199117a13cc20f896b00ea01ac2508887004a0f04029841f09e60734025800909ca02b406c849d02a2027c00c8eb9001e25ac2fe828109160b0400a84a71a7200f465f800719f20b0c0cc8cad04de31246658b93188a00ec6e185231a1a20343638aed117a39547528a4713220ff463d8dd9109a38ac28c80a112d61a9c000816d0892144416d8563041a24f405440a18372148456481ff14722a040538e15012202845e6862d10422d7c54d8719148221f43ac8b7d1c6629e4087816717162d4c0974075951209dc6068bb10122144416d862d041a24f42bd8c5280df13cc550808d17620b1c1d1815100ea07e2036c8bd05c608c2025c06b093a221c0e68025050206940d3800f000e0f0427986cd01022a2c02982a100da2a7c7528887001e395401d8dc31a7200f465f8025000e33e41618199195a09bc6248ccb17260a0427986cd0102012c61d810518ce31142918e2b00d612841e08a8b00a60a8406c8aed117a1b1c6ec887d19fa) (ReplayFast.packedGroup 6 0x2c67c8cbf04f2126c2918e2b1a1a182c656826f10e220344268bab1caa019461d816f179e21f403e8ea515760e140b2400d841604e469c800b19f2068465f82c3006a332c5c98d0d101a00440064069818e002c67c8d0d00f60c2a033c06518763a940058cf9197e09e424d85231c5634343058cad04de21c4406884d007e2eac72a807b02de2f3c007887d00fa2a6c0b28127006d0196070806c80bb11c4550402995360cb47198ea502ea05945378166802f223c37081a9094e115a008c0130052004400b8a9e80532a8409c80130042069c01283d7011a030c1058375157e058c09283ca8043009455082810016023406a8315018e33e46868139034234e465f82c300420c3c54f4021853220346658b93001a187454f400d804a04e469c80091b86002c67c8cbf04f2126c2918aa107da141400e808d1c2e030c063828102b6003400a81cb0cc62afc63a82070d8e02146568295054205b406c805d1bb200a443e81050e32008461d40299c5606ec06c8e551d4a056c0308b7d153605943538e3f1c8202f41328ba71232055c29b8003055e01944d5803680432d645af401d803a09947158e170012370c0118029033232b40d08cbf027234e4002800b19f20b0c137819d17260174410802104f2126c5ae8bd71caa2a6c1968d0d189220340348dd910fa2df47198a7902e901765e68dd9109900de72a8eb902a100a600981a7153e005e0128aa1061e020a004c0250016005c1938329063a0c8c0d38aa107d2023406182810a0a27ac1f689710012009455083e912e2019c0398ae315ee1232004c37f0b32002404583b7075e00dc41f810d00ba00940618a9f15ee29ec25d84b31305005e0128aa107d2023414080c30112166408382c9153e0bfc0128aa107d2023428284a300520cd2009c013002e1b32034c1391a72002c67c816f0e32052c61d8b7900d105ae3588c3b00f502ce46e88cd015902be05980af0162163416f416794f21d8471f8cbd1c81024e6ec80928217008400e82cb0215022e550808b073d059600382ac82c3001c4438aa2807b001c01e406d800e01b45514109800e04220afc00702c10516003814482b7001c0af4153800e06b45514151800e0bca0a7c0070301053600381708293001c0d88aa2821b001c086402b800e00ac55140b7800e02da013c007004d00e60038038827b001c0cb4139800e054209bc007029d04ae00381488247001c6054121800e1d4a08fc0070279046e00381388233001c09b4111800e048a087c0070241040e003811e81f7001c08d40f7800e0462079c007022103b6003810e81cb001c2cf40e1800e03ea06ec0070a622a8a068c00701e5032e00380ca817f001c05f40ab800e02aa064c00718c502a600380a8818f001c07040a7800e029a050c0070141027e003809e80eb001c03a40bb800e0fd2037c00700dd02b6003864c813b001c315406b800e01aa029c00700a5026e00385ba8097001c025407f839e06fc3ce400f90fa2134715800f00c1010e5ad804280ef148c63381ae80e32a8470a8cef036d00ee01d8aa080c338ac03040698cba0372030c23301ee2082021c19f031100fe5d581ba806b312413781991959003e67c826110fa034415c8190800f2a7c003841f09460bfc24c8a9f096e3ae4007803519f2001c54f803f034232fc16182ff0d8e30e45278d391bb205dc55088a50bfa38ac70a8ea51caa0664656826f1892010c02f8b9317ae01843538007004a030c57680fd0e1601fc2d7406182fe2084608816f18762d644038164807f018475c800f006a33e40bb8aa1153e068465f82c304f21b0c305800705fe009413e841f1bb222942fe8e2b1c2a3a9472a8a4f0d4e1ff40348c3b18e6010c01f8a9f000e0bfc61c403f855e03f438580570d161c5c202803316f216bc03884b3097600fc656809d179e0c1c62c8ceb17ae2a043aa81530402290454d88211822061414181cd1a1a337c0724071953e001c17f84a3083e1262034cb630205018654f8b91000d00fe0128035095e01c40cd40078382009403b81cd007e1a9c20f8199195a09bc279814d118207340568a5102ee2a8465f8c49000e3ae403480bb00ee05dc550800f1316018454f4069990601dc0bb8aa1001e395475280691c2a370c2fe8d39006a33e420f8199195a09bc0638043172602ec686809b0936148c0d98a8119de06dc54d8175003213cc0a688c1039a02b452881c1004a2a7c6ec806110fa17ac0de8b59100e2df43cf89111a1e16940ac808702762b3a01fc0c30d1d001e03b817700d2370c69c803519f20664656826f018e31240218b930176343404d849b0192003c72a807702ee2a840348e151b8634e401a8cf9033232b413780c71892010c5c98cef036e2a6c2fe80bb1a1a026c24d8523036638ac752803f1bb2001c56c8192819330ec03d800f1caa2a8470a8cef036e2a6c75285fd0a4606cc5408e2b000e05d47668ecf003212044e98194817701dc1aa802480ef107c0bb8aa1006a13cc2c187e9114a2a7c0d081cd015a29440cc8077013a30ec2e4898b166a02ea03bc00f006a33e40bb8aa1153e068465f82791b860b0c0cc8cad04de3124021871b0fd2073420f84f30d8602b452880691bb221f42fe8e15038200947528e550a4633bc0d981b715022a6c0ba801916fa008c3be80c900ee)) (q (ReplayFast.packedGroup 6 0x4c69c8009034e1b1c042806f00ea0664656826f189232fc6e180c719f2343454f830f010625ac01c802f01be158c38181190d4a262461d807b0b061ac40078d231a4a34442fd87850f86298c50e402f953e37644b5802e80732a7c6ec896b16b600be0128e15001633e413c82c319961c6c5c985231c563434406884d007e3a945d581b705ea182c06f85630d4a30ec5e78063005338cc071812d02e9008e012800b05020d8c52f802301ce036443b837f15a1003e6ec8a9f1b86033c42980d6801b009400680030012069c0cc86c7153e0c3c200813902b6039421280c70136029c28480c300160a0400782a3100e1fec4048abf00b60b041bf8529026601442f6820f14b2160c1cd811102da09c41a5400f804a002400180df001a031c4b5896510c6056c04d800f0d42158c51085e911ae0442007c0f7024500360128009001633e465f82791b860b0c0d38003033232b41378c4919961c6c09c8d391726148c3638a9f061e06940418e151a1a20340ad80c7013602a405380df1bb221345d581ab12d6039421285091d4a182c4a1800d001e17f43528703131230ec50f8bcf0372018c0bc82f51c5638cc5f18175025a2d6c5f4812917b5003e01281a7000600240cc8a9f061e069404180250ea2250c0058cf9197e09e46e182c3195a09bc6248ccb0e3604e469c8b930a463854686880d02b6031c04d80a701be37644268bab035625ac752860b0d4a30ec03d8bcf00c605e417a800f16b6038c35d81751c5604b2007c9d703d204e469c86b10b0622340d180b8801b009420081390186002c140815b0546201c3fd8abf00b60b041bf8529026601442f6820f14b2160c1cd816d03cd000e014886310c202fc0048039004a370c0148dd9027234e40058cf9034232fc1618861001225ac0328c3b18e6332c5c9884d00be218c05f815b018e3a943538a9f0bfa38ac72a81a70c1634340358053033224fc3638cad00f605bc0a18c83179e21f40b9800f15022a6c0ba800d1c2a02342828583023e0834064801d009620a405680b3039620fc5f48ac7015218241638043000600bc35886db022e222201cc123023d00a600485fd1c5604e469c8dc3001633e40d08cbf04f2126c161896b1caa031c305815b0532332c5c985231d4a00a402e806501621b1454f8c3b1bb2213403080c700ba00e4050802a807300244b581a10052019461d81391a72002c67c819902de39540048ea51b8604e469c800b19f2068465f82c3018e0a646658b9300ba37644268e2b0bfa09e424d852302e62a0443e896b0052019461d8a9f0d8a15ec058860b02b632b40348bcf001e2a6c0ba8039029e27dc04a896100d6014c02c8ba9080a261c01b84b7136a269c0338025018637bc3be812902a603e2033c0430d6234444fa8a1f071220c406981a280c301840128dd912d600a40328c3b153e1b142bd80b1018e0a6465f81391a72030c0058cf90502073c1398085052a0a84033806b00a60664034816f004a30ec6568bcf1b8604e469c800b19f20b0c6658b93109a3a9413c849b0a4617f4715896b1caa031c140860b1a1a21f40b98a81001e2a6c0ba801900c6385404683ed18ea081c5d7816d01b225841388043130e2fc2033c6c512d602dc4b18103027a029c4c3898901de2d42030c09d015a01ac0298199015232b4034816f179e21f40b9800f15022a6c0ba800d1c2a02cc16e886f175e02544eb817d12c20e4c35889870ff6010c09480f280bb002402e80c9023d01760d0800900421e5c61d8029027234e46e1800b19f232fc13c849b0586031c14c8ccb1726148c715896b1caa056c056811f041a017401281a10d4e0024005815b018e0274363805300d602b43cb8c3b1d4a04e469c8cf9197e0b0c14c8ccb172638ac6e18279093625ac72a81a70502182c025882902da2a7c6ec819917d232b4034816f00ee2f3c43e8a81001e2a6c0ba803b008631d435881cb107e02e430482c709de0c8202ecdef104a2a7c6ec88dd0332213470a816f031e00340388a9a805302ac453402180ea01bc05f882f0255007601280c70502002c0ad886310c2158c06480bf0096028c05640178bda1a9c1428057002b194c09a401182d62d6a004c975001100367528a81195a09bc6248cbf027234e40058cf91a1a05d43cb8c3b00f605bc5e7887d028e062c7198a791a2229bc3588166801306940d3800d027234e40048dc3001633e40d08cbf04f2126c0088e551c56385c3058d0d00020174656826f10e203c44068b930a46160c00a80cf044e214c5d380e70e320ba40d9882115360cb406e806d187601ec3588cc3153e062c0ba4015953e0094061800b02720684010805d0d8e34e40048dc319f232fc13c849b003a32b413780f11726148c008837f1542023470b82811bb2019c00a8609027234e47158d0d001633e43058cbf195a09bc438880d1b8603c45c9884d007e2eac72a80c700523a9400b80db029a2e9c61d816f179e21f403e8164802f00947528a810002218c05f81391a7238ac5af80170e3218dc43e811b00c2158c54d803d02ea1a640c54029827234e47158d0d001633e43058cbf195a09bc438880d1b8603c45c9884d007e2eac72a80c70a7a30ec03d816f179e003c43e807d15360cb401480db031605d2014cb5f0d6200a2033c1071b8604e469c800100ce) (ReplayFast.packedGroup 6 0x2e2c0b485fd1c562a7c6ec860b058630545c98c5917ae2a040a881751d7200642ee8473082e32b4229844f04de129c169887105ba018c0108bcf0f2e30ea00ec015000e370c0068ea5001238544b5800b000605a42fe8e2b153e376409c8d39147a007c0638cf90c1634340cc81a1061e32b465f826f058621c4078880d00be2e4c38c8bd700e2007417a8eb902ea12dc2398417089e301c16982dd00421e5c61d807b179e1ac40a38e33025a2d6c59885a4802b001c6e180091c2a00342fe8e2b00062a7c6ec81391a72002c51e822919f2182c6868199034232b465f826f10e203c44068b930e3201c443e8be3002a38ca00ec0030036007c5c58dd9153e04e469c800b147a08a467c860b1a1a06640d08cad197e09bc0788871172620344268719175621f40a2801596fa01f46878bcf021230ea003c00d1d4a002470a80030036007c5c585fd1c56376454f81391a7234340058cf9147a1bdc3058b91034232fc1618c1517260c1c62c8bd7000e395401b8a9b036e304438c880d10e206646484007804a069c001800b05021b2c02d86cd107e001a009c4b7008e10b424c400f804a08ec04b400d95420026012800b00060a0404681fd02d201240e58009188e1b32004c609034d001e0408048800b0094061815b093212fc19d833d0d4e14a403f845b0bda0052001c0071d4a001409c8025000e000c0d3800d107e016c3658a9e800b00940018583001205840098d3903423ae40058cf9197e0b0c0d380c30c1634340cc8cad0d8e09bc71588710bfa047c54f8dd900be332c17e84010d962e4c70a805b17ae20fc55f86cd000a02040168021003a210c04a811d187604bc608807b0b5e2de40a286b10125003601280030946105c005810b051e0f6c061828104e615cc10780870202081c1918327008a2b8c075884a800f00340378075000e0a8c0d080030012128c0078425014202ac064804f01f603d4062400f804a1a9c0038003153e0bfc0ad8027004a000c25181a1001e1a9c006807500de158c00382a3153e0bfc004896b034e031c0ad802b01220234043808106661824027802312c6101464f89da8057009403a806f0ac6073c4b580c70502002c0ad82070056027c36380e9005e158c4538bae805f258420280250b0601d403785630186056c45380bf108602540bd815900b22654143402b818e00ac01040278276045408989bc80471a9c063815b013e1b1c33d815716f5003e0018b91153d00360038005804a056c15181a10d4e05540a9800309460a8414a8a9f05fe069c00480c700160a04363825d000a12fc02789e5006218244cd80e50432020428480a9014e081c0ff800f02ba03343dc824902da10f457b815f009621241158687155a083411687170e1a16240e94005804a1a9c151800300160a04363825d0e1603f438b888f006600143768a57041d001e0128003153e0bfc09c81a70012030c1408273039e20fc00086c7000e128c21082c50f66003424c8ae3080a251449f8149097600bc0118133026217b402c8767041a18a2006c025034e04e4061828104e620fc00081cf00060bfc00484a3058a1ecc24c84bb15c6008c0178028800f00940cc81a70272030c1408273107e00040e78003153e0bfc00480c702b604dc04d850909460b142268ae302da126425d8027001e00340038baf14f900be012814106fe04fc23e887708f60f941444029818e2ebc254862901c22c72011c0c702b600f402580ad02da0c82008c62901c22d9a007cb550049001e01280c3018e063423e8027029204cc2f68baf0306001c07f400d804a25ac0638405021e258c43980c08007068454f8139001e009400181a7061e004c0418e151a72002c1478dd90802002467c8cbf0586370c06180c70502056c68686090842072c0408abf0332021401a86c7040e0a541508e2b101a332c02f8ea5001a03642fe8b9317ae21345d581b705ea01ac0298947002234340058cf9101a38546e18cbf0586332c5c9884d175606dc715830f0802031c0ad806b00a6251c01480b50f720a1a007c0251a7200242fe8e2b1bb2000c0d3830f001a004c0418e15018610044b5800b051e3a9467c8cbf0586370c063828102b6343400781cf0332027c04280350d8e09cc4068ccb00be0a541508b9317ae008c4268bab036e0bd44a3804100520f1c56b888f10921a9c0c3400f804a002400181a7001a004c00580c30502003c02d883f041602143638081040e0c3c20080c702b601ac02989470021003e0128d390006069c009830f00160a3c061828102b62f841e887b3005e009400181a7061e00240068013010638542fe8e2b001633e465f82c3033232b41378c4900be2f5c7528d0d101a37646e18ccb172621345d581b705ea251c029806b12a6037c08f84010186031c0ad800105821b1c1bf800f0bda17ac09a8a7b00b20a8c3b3820d0d42050c386402f907e082c55f808100f20a5415082070bda2ab41248a58805332b470a8cbf1b86002c67c860b1a1a1e1c2f58d25187601ec5e786b100c62d6c014401181e61ee405a400f9a1a002c67c8cad04de31244068e151b8632fc1618ccb172621345d581b70bfa38ac063815b14b20f1c4808b5f12121c64094887d16fa38cc5f18175025a03b4008400d804a002c001828f001a073c0618281017609cc14a82a10046))) (q (q (ReplayFast.packedGroup 5 0x28f437b8d390936029460a8b930a4638543058cbf195a09bc438880d0e3233bc0d5800905420a540038ea509f614045408a7f16fa05e454d801902e900362828006800b001454f40099a1a002c67c8cad04de312440687191bb221f2002c1391a72002c0018a3d1a1a33e40ad80c7000e06640d08cad04de312440687190002370c37b849b197e0b0c60a8b930a4608a475285051542385467781ab001200142028401190639540db8af315022a6c01d8174800b1b1c012800b000628f409c8d390002370c0ad80c7000e14240e781a1039607240cc8009015a14145508d0d19f21bdc24d8cbf058630545c985231c2a32b41378c49101a1c6467781ab084a18740c6850109f6006c00f8b8b1d4a1a9c0f280c3001a30ec03d86b100aa0014003800b018e14240ad81cf015a141455080011b86343467c8003147a1bdc09c8d390936068465f82c3182a2e4c2918e15039607240cc8cad04de3124406871919de06ac00d801f17163a9430e842509761b3424c8447028a3ae44708e2b00b617f472a8164800b26440028295012e04c438b80590e1226c475c8144800b001c00580c70a12056c0e780ad0a0a2a840008dc31a1a33e40018a3d0dee04e469c849b034232fc1618c151726148c70a81cb03920664656826f1892203438c8cef03563a9427d850114fe00245be817905ea109430e801b003e2e2c36680051d72004c16c8447057a016c72a8a9b003205d2006c0e1015e0322004cd0d001633e4656826f1892203438c8dd910f900165508e1503562df40a24001804a001c28480030186031c0ad8a9f034e0bfc0b4850509f614042518b9103422a843538009039e20fc27c80ad1336000416286c7006200f416a818d04ba2b8c25d89910906013400280cb001e212416d808f00b60ff4014834d002224fc02c817b0191002600480250272030c140827305420a540018a9f010a0684251800b000e140427d82ff1a7228f467c8d0d0d8e00d44068719001a109401880a1031a03444c88aad07fa005a006ca9f052a001c27d850105420d4c0018b910d4e3ae42828aa10342006c00f8b8b1d4a0bfc09c8d39018e056c0068e550802251c4ed8143013100365508d0d001633e40018a3d0dee32fc1618c1517260c1c62c8e151bb230440d58151036e2a6a004c0250272030c1408273052a001c27d8501153e0a841a98003010a1a9c2828aa10342128c17f85090452031c0ad812101361094055806f031a013c4078991155a03f402b83fd069a005c6784007800e32fc0d04007803a395400a8d0d001633e40018a3d0dee04e469c80071b86126c0068ea5001238544b5801b003e) (ReplayFast.packedGroup 2 0x2c0018199001a140409c80c3050200141398295054213ec53f8aa1053e00d46568cbf1b8634e451e80c719f2056c686809b00ea01bc0078623187601ec3588038801f056c06380070a12026c03780c9024100362828006801300940618281000a066409c8273053e003455080011b8634340058cf90006)) (q (ReplayFast.packedGroup 1 0x2472a8001128e000c114800d15421b1c06f80c702b62b6c3454005800e00345508509018e056c08f80c9004202b2000c025000e142400080091caa) (ReplayFast.packedGroup 0 0x802502720d52000c005004a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x490088060000080a0002000000004000820004000000820080080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x490088060000080a0002000000004000820004000000820080080000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x490088060000080a0002000000004000820004000000820080080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 43, 53, 59, 86, 101, 107, 122, 157, 173, 175, 183, 205, 206, 215, 219, 228, 231, 234] 0x490088060000080a0002000000004000820004000000820080080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 21 ≠ false
    have hv : Q7.OrbitH7.ext p d 21 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 20) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j18.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 53 ≠ false
    have hv : Q7.OrbitH7.ext p d 53 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j16.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j17.mpr trivial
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
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 114 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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

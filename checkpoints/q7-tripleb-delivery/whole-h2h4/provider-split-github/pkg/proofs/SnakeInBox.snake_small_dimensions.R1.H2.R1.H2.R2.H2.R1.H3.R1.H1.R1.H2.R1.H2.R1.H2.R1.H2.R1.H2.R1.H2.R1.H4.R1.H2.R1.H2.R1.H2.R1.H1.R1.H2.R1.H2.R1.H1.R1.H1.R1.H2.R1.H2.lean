import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x165ec4298)) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0x1c61ac32863) (leaf 0x1322240c809))) (.fork (.fork (leaf 0x10b139) (leaf 0x1e639c728e3)) (.fork (leaf 0x19e2bc4888f) (leaf 0xfe5f525e)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1de33c6384f)) (.fork (leaf 0x10a16f) (leaf 0xc4581300))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x1de39c678af)) (.fork (leaf 0x15229c52889) (leaf 0x13e84c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x10d1bf)) (.fork (leaf 0xe21a433829) (leaf 0x1da3ac568ab))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1b627c4d88b) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1ee35c63897)) (.fork (leaf 0x1021e434859) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x148689288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x153876)) (leaf 0x1762cc4d83b)) (.fork (leaf 0x1ca19422825) (leaf 0xba16c2684b))) (.fork (.fork (leaf 0x2782f03e04007a0d01601c) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x3283504e09812a24842014) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1b635c69853)) (.fork (leaf 0xfa1d439855) (leaf 0x123896))) (.fork (.fork (leaf 0xe615429813) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1da2f4588ad) (leaf 0x141852))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1ce33c638c3)) (.fork (leaf 0xda1ac2682d) (leaf 0x11a804))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1f63ac658ab)) (.fork (leaf 0x1c22844f821) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1f636c6985b)) (.fork (leaf 0x20220438841) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xc21742681d) (leaf 0x2023f47a8dd)) (.fork (leaf 0x17a2e45a8b3) (leaf 0x156ea6290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(inc h 51 7 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩⟩,⟨⟨(bitC h 27 0 5 (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 22 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(bitC h 30 1 0 (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(pinD h 58 0 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩⟩,⟨⟨(low h 30 [32, 26, 22, 14, 62, 94] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 106, 10] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 90 [89, 92, 94] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1706d929e)) (leaf 0x1822e45a839)) (.fork (leaf 0x1ca19431845) (leaf 0xee19c1b827))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1e63ac718c3)) (.fork (leaf 0x340580a012223846010) (leaf 0x1035ff3fc)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1a233c48851)) (.fork (leaf 0x1e61ec39863) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1762b4558a3) (leaf 0x1376674cc))))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1c632c61883)) (.fork (leaf 0x1d61b43582b) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0x1da3ac718cb)) (.fork (leaf 0x17e27c4b81f) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1f23646b899)) (.fork (leaf 0x1f61ec3985b) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x14d693524)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x188f0a2ac)) (leaf 0x1822fc5b8af)) (.fork (leaf 0x1ce1dc37867) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1de39c638a7)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1ba35462855)) (.fork (leaf 0x1ee1dc39837) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1622bc4782f) (leaf 0x14267d4f8))))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x1d633c658c3)) (.fork (leaf 0xe21bc3384f) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0xda1442684b) (leaf 0x1da3ac5686d)) (.fork (leaf 0x16a2b452825) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x19623445883) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x10915f) (leaf 0x6604c)) (.fork (leaf 0x17e2e45b837) (leaf 0x15eeb6294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(inc h 54 7 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(inc h 61 7 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 54] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(bitC h 46 0 4 (by decide)),(filled h 37 (by decide))⟩,⟨(up h 91 [92, 95, 27] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x14e86c)) (leaf 0x1f22e45b8b5)) (.fork (leaf 0x1c61cc33863) (leaf 0x420740c815))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x1e6394718c3)) (.fork (leaf 0x16224447889) (leaf 0x130830)))) (.fork (.fork (.fork (leaf 0x240280300400420780c010) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xea1cc31833) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x2023c4748b1)) (.fork (leaf 0x1d22c454889) (leaf 0x1346614c0))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x2023045c8a1)) (.fork (leaf 0x1d21c434865) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1f23a4728a9)) (.fork (leaf 0x17e2844f897) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x15e0c41782b) (leaf 0x1c23646b8d5)) (.fork (leaf 0xfe1ec3986b) (leaf 0x128820))) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1822c4568a9) (leaf 0x1458da)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x15587a)) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xee1bc34867) (leaf 0x20238440861))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1ae27c4c897) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1aa34c4a855)) (.fork (leaf 0x10c175) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x142854))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1a232462889)) (.fork (leaf 0x1da1b43284d) (leaf 0xb7d68236))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x16a2a4528a3) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x3b83f0700dd1a83304e05c)) (.fork (leaf 0x13224444809) (leaf 0x12c828))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x5)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x15b6af292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(pinD h 53 0 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [15, 12, 8, 32, 48, 80] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 96 [92, 80, 128] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 87] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(bitC h 57 0 5 (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(low h 110 [112, 106, 102, 126, 78, 46] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(forced h 1 0 (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x176ee62a2)) (leaf 0x17a2ec4d83b)) (.fork (leaf 0xd219422825) (leaf 0x1722dc1c837))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1ea39471865)) (.fork (leaf 0x1a626c49883) (leaf 0x106605262)))) (.fork (.fork (.fork (leaf 0x248290320340580a012804) (leaf 0x1b6354698c3)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x122814))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x1f63cc698b3)) (.fork (leaf 0x1d62ec578ab) (leaf 0x13a66d280))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1111c5)) (.fork (leaf 0xe21b435865) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1de3ac7186b)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1be3746d85b)) (.fork (leaf 0x1021fc3d85f) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x1f63cc758bb)) (.fork (leaf 0x1e62d459893) (leaf 0x1478de)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x2b7)) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x1f636c5d89b))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1b22644a889) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x10a177) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1f23dc798b7)) (.fork (leaf 0x17e2bc4782f) (leaf 0x145683504))))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1be344678cb)) (.fork (leaf 0xde1ac2782f) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x16e2bc538a3) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x1fe37c6789f)) (.fork (leaf 0x10f18d) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x640a813024043084)) (.fork (leaf 0x1ee2dc598a7) (leaf 0x1626bd296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(inc h 56 6 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [20, 22, 26, 2, 50, 82] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(bitC h 33 1 2 (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(start h 3 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(bitC h 58 0 4 (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 103 [104, 101, 111] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 91 [89, 83, 123] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x168eca29a)) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0xd619c31843) (leaf 0xba1340e80d))) (.fork (.fork (leaf 0x7a0ec1982b) (leaf 0x1e63ac728e3)) (.fork (leaf 0x19e2bc4f88f) (leaf 0xff5f73ec)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xc658523e))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x2023c4778d1)) (.fork (leaf 0x1622a452889) (leaf 0x13365f4bc))))) (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x2023045f8a1)) (.fork (leaf 0x1d21e434867) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1e23a4728c9)) (.fork (leaf 0x3343685d09c1362484501a) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0xfa1ec3983b) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1622bc56891) (leaf 0x14968b288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x154878)) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x390360680ca18822024) (leaf 0x1a233c2884f))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x13e2644b893) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1e636c698c3)) (.fork (leaf 0xfa1d432855) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x2a4348390560a814c21012) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1da2f45688d) (leaf 0x13de744e6))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x19231c62889)) (.fork (leaf 0x1da1c43684d) (leaf 0xb5d64234))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1662ac51883) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x2642c8390360680cc11012) (leaf 0x1f636c4d85b)) (.fork (leaf 0x18622c41803) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x2023fc7d8f7)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x1498e2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(inc h 52 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 21] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(prev h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(low h 77 [78, 73, 69, 93, 109, 13] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(pinD h 59 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 33, 57, 9, 105] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 86 [94, 70, 118] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 54 [56, 38, 118] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 25 [26, 27, 17, 9, 57, 89] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(up h 127 [128, 125, 123] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1736df2a0)) (leaf 0x1722d44c839)) (.fork (leaf 0x1ca1b434865) (leaf 0x1622bc1882f))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1d2394718c5)) (.fork (leaf 0x1a625449883) (leaf 0x1318b2)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1ae354698c3)) (.fork (leaf 0x1e61cc31833) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xe214426849) (leaf 0x1f63dc79873)) (.fork (leaf 0x1d62b45588b) (leaf 0x1386694d0))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ca354628c3)) (.fork (leaf 0x1d61ac3184b) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1da3ac6586b)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1f61ec2d83b) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x1fe3ec758db)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x14fe9828c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x18c7112ae)) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1722644b889) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x2ec3d83f0780ee1c82b036) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1de2fc578a7) (leaf 0x144681286))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1d633c6584b)) (.fork (leaf 0xde1ac3384f) (leaf 0x11d88a))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1be35c6789f)) (.fork (leaf 0x1962ac45883) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x1021842f851) (leaf 0x79072)) (.fork (leaf 0x1ee2e45b837) (leaf 0x160eba296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(inc h 55 6 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(inc h 62 7 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 59 [60, 57, 63, 43, 27, 123] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 87 [83, 95, 119] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 91 [92, 123, 27] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x16ced229c)) (leaf 0x1722dc54839)) (.fork (leaf 0xd219431845) (leaf 0x14227c1081f))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1d639c718a3)) (.fork (leaf 0x1a224446889) (leaf 0x1025fd3f8)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1c234467891)) (.fork (leaf 0xf61dc39853) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1ee3d479873)) (.fork (leaf 0x1762bc568ab) (leaf 0x13666527e))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x19631461883)) (.fork (leaf 0x1d21a432849) (leaf 0x1de3ac678cb))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1de3b4758e3)) (.fork (leaf 0x17e27c4d897) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1b235c6a859)) (.fork (leaf 0xfe1ec2d83b) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1e22c456891) (leaf 0x14c691520)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x185703604)) (leaf 0x17a2d45683d)) (.fork (leaf 0x1ce1dc34867) (leaf 0xf61cc35863))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1ee39c718a7)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1b235462895)) (.fork (leaf 0xfe1dc39867) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1de2c4578a7) (leaf 0x14167b4f4))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1d234464889)) (.fork (leaf 0x10716d) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1e23b4758ad)) (.fork (leaf 0x16a2b4548a5) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x19226444809) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0x4e01c)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x15deb4294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(inc h 53 7 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 79 [77, 75, 95] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(prev h 60 7 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(bitC h 53 0 3 (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(filled h 13 (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x152874)) (leaf 0x17e2ec4d83b)) (.fork (leaf 0x1ca1b432825) (leaf 0xda19426845))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1aa2d44a893) (leaf 0x1328b4)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1e635469893)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1e638c69873)) (.fork (leaf 0x1d62ec5588b) (leaf 0x13b66f280))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ae33c648c7)) (.fork (leaf 0xda1ac3284d) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1f63ac718cb)) (.fork (leaf 0x1822844f891) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1be36c6585b)) (.fork (leaf 0x2022043f879) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x1f63ac6d87b)) (.fork (leaf 0x1e62dc598a3) (leaf 0x1546a128e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x2bf)) (leaf 0x17e2dc4f83f)) (.fork (leaf 0xd219c32849) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1d239c728a9)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x1021e43b839) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x146685508))))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x19e32c6384f)) (.fork (leaf 0x1de1bc3382f) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1fe3bc758af)) (.fork (leaf 0x16e2bc53827) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x2023846c8d1)) (.fork (leaf 0x15e2444788b) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x1c619c32863) (leaf 0x12620c09803)) (.fork (leaf 0x16e29c4b837) (leaf 0x164ec2298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(pinD h 57 0 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(up h 125 [117, 109, 61] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(start h 7 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 113] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x14d86a)) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0xe619431823) (leaf 0x19222424809))) (.fork (.fork (leaf 0x7e0f41d82b) (leaf 0x1ce394718a3)) (.fork (leaf 0x19e27c4788b) (leaf 0xfedf63ea)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1021c437851) (leaf 0x11f80e))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x1de33c5786f)) (.fork (leaf 0x1722a453889) (leaf 0x132e5e27c))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600a804) (leaf 0x2023045f8bd)) (.fork (leaf 0xf21a433849) (leaf 0x1f63ac5d8ab))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1d239c64869)) (.fork (leaf 0x1b62ec4d893) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1622bc568a9) (leaf 0x148e8a288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x17def42a6)) (leaf 0x1762ac4d83b)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xbe16c2784b))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x111195) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1e635c69893)) (.fork (leaf 0x1ea1d439865) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1da2c45682d) (leaf 0x13d673282))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1ce35c678c7)) (.fork (leaf 0xe21b43284d) (leaf 0xb4d62234))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1f63ac5586b)) (.fork (leaf 0x16629c51883) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1f636c6585b)) (.fork (leaf 0x12622c41803) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x2023f46e8bd)) (.fork (leaf 0x1ea2f45a8b3) (leaf 0x157ea8290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(pinD h 52 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 21] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [12, 14, 2, 26, 42, 74] (by decide)),(up h 96 [95, 94, 128] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(inc h 58 6 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(bitC h 9 1 2 (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 90 [89, 94, 122] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1508f0)) (leaf 0x1722d454839)) (.fork (leaf 0xda1a432845) (leaf 0x7e0ec1782b))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1e63ac71863)) (.fork (leaf 0x13625449883) (leaf 0x103e003fe)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x10e1d1)) (.fork (leaf 0xe618c29833) (leaf 0x121892))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1f63dc798d3)) (.fork (leaf 0x1762b45588b) (leaf 0x137e684ce))))) (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x1aa324628c3)) (.fork (leaf 0x1d61bc3582b) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x105147) (leaf 0x1f63b4758cb)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1b235c4c859)) (.fork (leaf 0x1f61ec3585b) (leaf 0x129822))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x1762d4598a3) (leaf 0x1468dc)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1578fe)) (leaf 0x1822fc5789f)) (.fork (leaf 0x1ce1bc33827) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1ce31c53867)) (.fork (leaf 0x13225c4a889) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1ba3544a855)) (.fork (leaf 0x1ee1dc33837) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x15e2ac5382f) (leaf 0x142e7e4fa))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1b633c6588b)) (.fork (leaf 0xe21bc2782f) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x15e2a4538a3) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x15626c45883) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x10c15f) (leaf 0x72064)) (.fork (leaf 0x1722dc53837) (leaf 0x14b866)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(pinD h 55 1 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(prev h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(bitC h 39 1 0 (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(bitC h 34 0 2 (by decide)),(up h 117 [118, 125, 101] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(bitC h 46 0 5 (by decide)),(filled h 49 (by decide))⟩,⟨(up h 91 [92, 83, 27] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x16bed029c)) (leaf 0x1822e45b8a9)) (.fork (leaf 0xe61ac31823) (leaf 0x7e0dc0f817))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x1e63ac738e3)) (.fork (leaf 0x14224446889) (leaf 0x101dfc260)))) (.fork (.fork (.fork (leaf 0x106121) (leaf 0x1e2344678c9)) (.fork (leaf 0x1e61d439853) (leaf 0x120810))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x134e624c2))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xf21a432829) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1d239464869)) (.fork (leaf 0x17e2844f81f) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1f23646b8d5)) (.fork (leaf 0xfe1ec3585b) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x2023e47a8d9)) (.fork (leaf 0x1622b454831) (leaf 0x14be9051e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x184f022aa)) (leaf 0x1822f45a8ad)) (.fork (leaf 0xde1a433827) (leaf 0xea1cc32863))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1d239c638a7)) (.fork (leaf 0x16e27c4b893) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ba3646a855)) (.fork (leaf 0xf21dc39837) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x140e7a284))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1d232462889)) (.fork (leaf 0x1da1b42682d) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x19224444809) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0x7)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x14a8e4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(inc h 53 5 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 2 (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(inc h 60 6 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(forced h 2 0 (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1776e72a2)) (leaf 0x1f62fc5d8b3)) (.fork (leaf 0xea1b432825) (leaf 0x20230440841))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1da3a4728a5)) (.fork (leaf 0x16a2644a893) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0x1b635469893)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x102151) (leaf 0x1f63cc59873)) (.fork (leaf 0x1d62bc5582b) (leaf 0x13ae6e280))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ae324638c3)) (.fork (leaf 0xe21b43582d) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1f63bc7586b)) (.fork (leaf 0x1c22844f899) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1f63746d85b)) (.fork (leaf 0x1021fc3785f) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1762dc59893) (leaf 0x15369f28e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x2bb)) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0xe21a433865) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1b22844c889) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1b235c698c7)) (.fork (leaf 0x1021e43b875) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1de2bc4782f) (leaf 0x145e84506))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1de344678c7)) (.fork (leaf 0xfe1bc3382f) (leaf 0x11e80c))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1de3ac738af)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x2023846e8d1)) (.fork (leaf 0x11318d) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xce19431843) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x17e2dc4b837) (leaf 0x14c868)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(inc h 56 7 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩,⟨(up h 50 [54, 58, 18] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(bitC h 39 0 0 (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(start h 5 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(bitC h 5 1 3 (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1696cb29a)) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xe619c31843) (leaf 0x7e0bc0f80f))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1d6394718a3)) (.fork (leaf 0x12223c46889) (leaf 0xffdf83ee)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1e61dc3a873) (leaf 0xc758723e))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0x2023c4768d1)) (.fork (leaf 0x1d22a452889) (leaf 0x133e604be))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x2023045e8a1)) (.fork (leaf 0x1d21a433829) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1e23a472869)) (.fork (leaf 0x14227c4d897) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0xfa1ec3583b) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1622bc56831) (leaf 0x149e8c288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1816fb2a8)) (leaf 0x1822f45d8ad)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xea1cc2a853))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1ae2644b893) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1aa34c62895)) (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0x124818))) (.fork (.fork (leaf 0xb215429845) (leaf 0x1f23d4798d5)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x13ee76282))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1b232463889)) (.fork (leaf 0xfa1b43282d) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x10a133) (leaf 0x1c23746d8d5)) (.fork (leaf 0x18624c41803) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x15a6ad292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(inc h 52 7 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 96 [94, 80, 128] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(inc h 59 6 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 24 0 4 (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x151872)) (leaf 0x3703e0600b916c2a04c038)) (.fork (leaf 0xea1a432825) (leaf 0xee1cc1b833))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1d239471865)) (.fork (leaf 0x16625c49883) (leaf 0x105e04262)))) (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0x1ae35469893)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xced96242))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1d62bc558a3) (leaf 0x1408d0))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ca35462845)) (.fork (leaf 0x1d61ac2582b) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1f63bc758e3)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1f23646a899)) (.fork (leaf 0x1021f43a83d) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1e62d4598a3) (leaf 0x150e9a28c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x2b3)) (leaf 0x17e2ec5789f)) (.fork (leaf 0x398370680ce18823026) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1422644a889) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x106a0b) (leaf 0x12689c))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1ea3545a875)) (.fork (leaf 0x1de2bc5388f) (leaf 0x144e82502))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1d636c6588b)) (.fork (leaf 0xfe1bc3584f) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1e23bc758af)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x15a2444688b) (leaf 0x12e82c))) (.fork (.fork (leaf 0x1021842c851) (leaf 0x610a212422843084)) (.fork (leaf 0x1ee2fc5b8b3) (leaf 0x161ebc296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(pinD h 56 0 (by decide))⟩,(low h 92 [91, 96, 84, 76, 124, 28] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(start h 1 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(conC h 2 (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 87 [83, 71, 119] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 91 [89, 95, 123] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x16f6d729e)) (leaf 0x1822e45a8a9)) (.fork (leaf 0x1ca1d432863) (leaf 0x15a29416825))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1e639c718c3)) (.fork (leaf 0x1a228448889) (leaf 0x102dfe3fa)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1e234467891)) (.fork (leaf 0x1e61dc39853) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1f63d479873)) (.fork (leaf 0x1d62bc568ab) (leaf 0x136e664ca))))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x1c631c61883)) (.fork (leaf 0x1d61bc3686b) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0x18e19c23843) (leaf 0x1de3b47586b)) (.fork (leaf 0x17e27c4b88f) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1c23646b859)) (.fork (leaf 0xf61cc3583b) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x1fa3ec798db)) (.fork (leaf 0x16e2d4598a3) (leaf 0x14ce92522)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1568fc)) (leaf 0x1822fc5d8af)) (.fork (leaf 0x1ce1dc33863) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1ce38c638a7)) (.fork (leaf 0x1ae27c4b817) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ea3646a855)) (.fork (leaf 0xee1cc33837) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x17e2c45782f) (leaf 0x141e7c4f6))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xe21bc3584f) (leaf 0xbbd702de))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x11e23445883) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0x5a034)) (.fork (leaf 0x17e2e45b897) (leaf 0x15e6b5294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(inc h 54 5 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(up h 35 [33, 51, 99] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x17a6ed2a4)) (leaf 0x1762cc5583b)) (.fork (leaf 0x1ca1d432845) (leaf 0xde19c27847))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1aa2d44c895) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xf21d439855) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1da2c4568a5) (leaf 0x13be70280))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1ce35c648c7)) (.fork (leaf 0xfa1b43584d) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1d638c6586b)) (.fork (leaf 0x14227c48821) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1be36c4d85b)) (.fork (leaf 0x2022043e879) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x110a1f)) (.fork (leaf 0x1e62ec598a3) (leaf 0x1488e0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x17e2bc4f83f)) (.fork (leaf 0x1d21a433865) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1b627c4d893) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ee3646b897)) (.fork (leaf 0x1021e43a859) (leaf 0x12781e))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1de33c6584f)) (.fork (leaf 0x10116f) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x34c3985b0a814e28843026) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x2702e03c0400720d014018) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x15e27c4888f) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xd619431843) (leaf 0x18620c21803)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x1656c3298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(inc h 57 6 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 95 [87, 79, 31] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(bitC h 54 0 0 (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(low h 83 [84, 81, 91, 67, 115, 19] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 28 [26, 32, 20, 12, 60, 92] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x165ec4586)) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0xe619431843) (leaf 0x15222414809))) (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x1ce394718c3)) (.fork (leaf 0x15e27c4788b) (leaf 0xfedf625e)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1de37c6784f)) (.fork (leaf 0x1021c437869) (leaf 0xc4d82302))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1622a453889) (leaf 0x13e8cc))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1101bf)) (.fork (leaf 0x1d21c434867) (leaf 0x1de3ac578ab))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x1021e42c839) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x148689510)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1538f6)) (leaf 0x1f62ec5983b)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xda1ac2684b))) (.fork (.fork (leaf 0x10613d) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x10e195) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1e635c698c3)) (.fork (leaf 0xea1cc32855) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1da2c45688d) (leaf 0x1418d2))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1da1b43584d) (leaf 0xb4561234))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1f63ac6586b)) (.fork (leaf 0x14e29451883) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1b634c4d85b)) (.fork (leaf 0x20220430841) (leaf 0x12b826))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x2023f4768bd)) (.fork (leaf 0x1722d4598a5) (leaf 0x1576a7290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(prev h 51 7 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 25] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(bitC h 30 1 1 (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(pinD h 58 1 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩⟩,⟨⟨(bitC h 29 0 2 (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 90 [89, 92, 82] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x150870)) (leaf 0x1f22e45a8a9)) (.fork (leaf 0xea1b434865) (leaf 0x7a0ec1682b))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1e63ac718a3)) (.fork (leaf 0x12e25449883) (leaf 0x103e00260)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x3a03c0700d119832048050)) (.fork (leaf 0x1e61ec39853) (leaf 0x121812))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1d62b4558a3) (leaf 0x137e6827e))))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1d61bc3584b) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0x101147) (leaf 0x1da3ac7186b)) (.fork (leaf 0x17e27c4781f) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1f23646b859)) (.fork (leaf 0xf61ac2d83b) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x16e2d459833) (leaf 0x14685c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x15787e)) (leaf 0x1822fc5b89f)) (.fork (leaf 0xde19c23827) (leaf 0x17e2bc4f88f))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1ee39c53867)) (.fork (leaf 0x10d197) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1ea3746a855)) (.fork (leaf 0xfe1dc33837) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1de2c45782f) (leaf 0x142e7e284))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1d636c678cb)) (.fork (leaf 0xe21bc3382f) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0xa21342580d) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1ca2d452825) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1be36c6789f)) (.fork (leaf 0x13623c45883) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x10aa13) (leaf 0x6a054)) (.fork (leaf 0x1ee2e45b8a7) (leaf 0x15eeb656a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(pinD h 55 0 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(low h 104 [102, 100, 112, 120, 72, 40] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 6] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(filled h 41 (by decide))⟩,⟨(up h 91 [92, 83, 123] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x14e8ec)) (leaf 0x1722dc5a839)) (.fork (leaf 0xe61ac31843) (leaf 0xba1540e815))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1e6394718a3)) (.fork (leaf 0x1a224447889) (leaf 0x1308b0)))) (.fork (.fork (.fork (leaf 0x102121) (leaf 0x1c2344678c9)) (.fork (leaf 0xea1cc29833) (leaf 0xc8589310))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0x2023c4688b1)) (.fork (leaf 0x1d22e454889) (leaf 0x134e6227c))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x202304588a1)) (.fork (leaf 0xf21a432849) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1f23a472869)) (.fork (leaf 0x1be2fc5089f) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xfe1ec3985b) (leaf 0x1288a0))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x112a23)) (.fork (leaf 0x1e22c4568a9) (leaf 0x14be9028a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x1558fa)) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0xde1a433847) (leaf 0xd219c32863))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1ee3a473867)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1ba3646a895)) (.fork (leaf 0xf21dc39867) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xba15429845) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x1428d4))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1b232462889)) (.fork (leaf 0xfa1b42682d) (leaf 0xb8569236))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x16a2b4528a3) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0xee0dc19817) (leaf 0x10f1dd)) (.fork (leaf 0x15224444809) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x85)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x14a864)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(pinD h 53 1 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 0 (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(pinD h 60 1 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 11, 59] (by decide)),(bitC h 45 1 1 (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x176ee65ca)) (leaf 0x1f62f45d83b)) (.fork (leaf 0x1ca1a432845) (leaf 0x17e2ec1f83b))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1ca38c62865)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0x2482901a02c05009411004) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x122894))) (.fork (.fork (leaf 0x2a0340380600a213824010) (leaf 0x1f63cc69873)) (.fork (leaf 0x1d62bc5588b) (leaf 0x13a66d4d8))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x19e324638c3)) (.fork (leaf 0xe21b43584d) (leaf 0x1f63cc758e3))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1f63bc758ab)) (.fork (leaf 0x1822844f899) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1ba36c6585b)) (.fork (leaf 0x1021fc3b85f) (leaf 0x12a824))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x1f63cc7587b)) (.fork (leaf 0x1762dc598a3) (leaf 0x152e9e28e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x2b9)) (leaf 0x17e2dc5789f)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x17a2d4568a5))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1722844c889) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x10c177) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1de2fc5782f) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1a233c6584f)) (.fork (leaf 0xfe1bc3384f) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0x2023846e8d9)) (.fork (leaf 0x11218d) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1ee2fc5b8a7) (leaf 0x1626bd578)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(prev h 56 6 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 26, 2, 82] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(low h 40 [39, 36, 48, 56, 8, 104] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 117 [119, 125, 85] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(up h 125 [121, 117, 61] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(start h 4 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(bitC h 58 0 5 (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 103 [104, 101, 39] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(bitC h 5 1 2 (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 91 [95, 83, 123] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x168eca592)) (leaf 0x1822e45b8b5)) (.fork (leaf 0x1c61ac33863) (leaf 0xda1341680d))) (.fork (.fork (leaf 0xf60f41d833) (leaf 0x1d6394718c3)) (.fork (leaf 0x19e2bc4780f) (leaf 0xffdf825e)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xee1d439833) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x2023c4778b1)) (.fork (leaf 0x1722a452889) (leaf 0x133e6027c))))) (.fork (.fork (.fork (.fork (leaf 0x105115) (leaf 0x2023045e8b1)) (.fork (leaf 0x1d21a433849) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1e23a4728a9)) (.fork (leaf 0x10d19b) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0xfa1ec3585b) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1e22c4578ad) (leaf 0x14968b514)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1548f8)) (leaf 0x1822f45d8b5)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xba16c2a853))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1de3a4738c7)) (.fork (leaf 0x16e2644b893) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1e636c69893)) (.fork (leaf 0x1ea1d432855) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x108153) (leaf 0x1f23d4798e5)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x13e675282))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1a232463889)) (.fork (leaf 0xfa1b43284d) (leaf 0xb6565234))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1c62cc51883) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x108133) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x14624c41803) (leaf 0xf15db256))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x159eac292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(prev h 52 6 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 61] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 57 [58, 59, 25] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 2 (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(bitC h 12 1 0 (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(bitC h 40 0 3 (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 24 0 3 (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x173ee02a0)) (leaf 0x1f22e45a839)) (.fork (leaf 0xea1a432845) (leaf 0x7e0ec1b833))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1d2394718a5)) (.fork (leaf 0x13625c49883) (leaf 0x105603262)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1e61cc29833) (leaf 0xce595242))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1ee3cc718b3)) (.fork (leaf 0x1762bc558a3) (leaf 0x140850))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ca354648c5)) (.fork (leaf 0x1d61ac3182b) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1da3ac5586b)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1b235464859)) (.fork (leaf 0x102a03) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1762d459833) (leaf 0x15069928c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x18ff1862e)) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x1be35c4f897))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1b22644b889) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x105177) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1ea3945a875)) (.fork (leaf 0x17e2bc5382f) (leaf 0x144e82286))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1d636c658c3)) (.fork (leaf 0xde1ac3382f) (leaf 0xbf57723a))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x1e23bc758cf)) (.fork (leaf 0x16e2bc548a7) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1be35c6785f)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x1021842f821) (leaf 0x2102202402803004)) (.fork (leaf 0x17e2dc59897) (leaf 0x1616bb296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(inc h 55 7 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(up h 121 [123, 113, 89] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(prev h 63 7 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(bitC h 58 0 2 (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 91 [89, 95, 75] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x14f8ee)) (leaf 0x1722dc4c839)) (.fork (leaf 0x1ca1b432863) (leaf 0xda19416825))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x1d639c71863)) (.fork (leaf 0x16228448889) (leaf 0x102dfe260)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1c234467851)) (.fork (leaf 0xee1cc29833) (leaf 0xca58d240))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x1f63d4798d3)) (.fork (leaf 0x15e2b45588b) (leaf 0x136e6627e))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x1a631461883)) (.fork (leaf 0x1d21a432829) (leaf 0x1f63ac6d8cb))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1f63bc768eb)) (.fork (leaf 0x17e27c4d81f) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1c23646b899)) (.fork (leaf 0xf61cc3585b) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x14ce9228a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x15687c)) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xd219c23827) (leaf 0x2023c440871))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1ee39c71867)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1ea3646a895)) (.fork (leaf 0xfe1dc39837) (leaf 0x12581a))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1622bc5382f) (leaf 0x141e7c284))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1d236464889)) (.fork (leaf 0xe21bc35867) (leaf 0xba56d236))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1922a444809) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x4f01e)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x15deb4566)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(pinD h 54 1 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1528f4)) (leaf 0x1f62fc5d83b)) (.fork (leaf 0xea19422825) (leaf 0xea1942a845))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x16a25449815) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1b635c698c3)) (.fork (leaf 0xf21d439865) (leaf 0xd259d338))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1e638c59873)) (.fork (leaf 0x1622b45288d) (leaf 0x13b66f4dc))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ce33c648c7)) (.fork (leaf 0xda1ac3282d) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1f63ac7186b)) (.fork (leaf 0x1c22844f891) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1f637c6d85b)) (.fork (leaf 0x2022043f871) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x10ea1b)) (.fork (leaf 0x1e62dc59893) (leaf 0x148860)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x63e)) (leaf 0x1fe2fc5789f)) (.fork (leaf 0xd219c32829) (leaf 0x1de39c578a7))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1d239c72869)) (.fork (leaf 0x17627c4d893) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1b235c63897)) (.fork (leaf 0x1021e43a869) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1be33c6584f)) (.fork (leaf 0x2dc3b83f0700de1a82702e) (leaf 0xc357f23c))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x1de3ac678af)) (.fork (leaf 0x1ce2bc53827) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0x202384688a1)) (.fork (leaf 0x19e2444788b) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x14620c11803)) (.fork (leaf 0x1ee2dc53837) (leaf 0x164ec2582)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(pinD h 57 1 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩,⟨(up h 50 [58, 34, 18] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 64 [63, 56, 128] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(finish h)⟩,(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(low h 55 [56, 53, 63, 39, 23, 119] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 91 [83, 123, 27] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1686c929a)) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0xe61ac33863) (leaf 0x7a0b40e80d))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x1ce39471863)) (.fork (leaf 0x19e2bc4788b) (leaf 0xff5f725e)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x1021c436869) (leaf 0x11f88e))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x114a27)) (.fork (leaf 0x1d22a453889) (leaf 0x13365f27c))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a03403005409004) (leaf 0x2023045f8b9)) (.fork (leaf 0xf21a433829) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1d239c54869)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0xfa1ec3985b) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1822c4578ad) (leaf 0x148e8a512)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x17e6f52a6)) (leaf 0x1f62ec4d83b)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xf61ac2d84b))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x114195) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1e635c69853)) (.fork (leaf 0xf21d432855) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1da2b45288d) (leaf 0x13de74282))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1ae33c63847)) (.fork (leaf 0xe21b42682d) (leaf 0xb5563234))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1d632c5586b)) (.fork (leaf 0x1c629c51883) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1b632c4d85b)) (.fork (leaf 0x14622c41803) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1ea2d459895) (leaf 0x149862)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(inc h 52 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 2, 26, 42, 74] (by decide)),(up h 96 [95, 92, 128] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(inc h 58 7 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(bitC h 9 1 3 (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 99 [103, 107, 35] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 90 [89, 74, 122] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x172ede2a0)) (leaf 0x1f22e45a899)) (.fork (leaf 0xda1a432825) (leaf 0x1622b41882d))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1da3a4728e3)) (.fork (leaf 0x16625449883) (leaf 0x131832)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1e61cc31853) (leaf 0xcd593242))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1f63dc798b3)) (.fork (leaf 0x1d62ec568ab) (leaf 0x13866927e))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ca324628c3)) (.fork (leaf 0x1d61ec35863) (leaf 0x1f63cc6d8d3))) (.fork (.fork (leaf 0x107147) (leaf 0x1f63b47586b)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1c23646a899)) (.fork (leaf 0x1f61ec3583b) (leaf 0x1298a2))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1762d459893) (leaf 0x14f69728c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x18bf102ae)) (leaf 0x17e2ec5b8af)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x1de33c5788f))) (.fork (.fork (leaf 0x10ca17) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1422644b889) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1aa3144a855)) (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x15e2ac4782f) (leaf 0x143856))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1d633c6588b)) (.fork (leaf 0xfe1bc35867) (leaf 0x11d80a))) (.fork (.fork (leaf 0xda1342580d) (leaf 0x1da3945686d)) (.fork (leaf 0x16e2a4538a3) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x19626c45883) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x1021842f859) (leaf 0x73066)) (.fork (leaf 0x1722dc4b837) (leaf 0x14b8e6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(inc h 55 5 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(up h 121 [123, 125, 89] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(inc h 62 6 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 6] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 91 [92, 75, 27] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x16c6d129c)) (leaf 0x1f22e45b8a9)) (.fork (leaf 0x1c61cc35863) (leaf 0x13e25c0f817))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1d639c718c3)) (.fork (leaf 0x16224446889) (leaf 0x1025fd260)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1a233c64851)) (.fork (leaf 0x1e61d439833) (leaf 0x120890))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x1ee3d4798e3)) (.fork (leaf 0x15e2b4558a3) (leaf 0x13f84e))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b806) (leaf 0x18e31461883)) (.fork (leaf 0x1d21e434865) (leaf 0x1be36c678cb))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1d239454869)) (.fork (leaf 0x13e26c4b88f) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1b235c6a899)) (.fork (leaf 0xfe1ec3583b) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xf616c2984b) (leaf 0x2023e4748b9)) (.fork (leaf 0x1822c456891) (leaf 0x14c69128a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1857032aa)) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xee1a433847) (leaf 0xee1cc33863))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1d239c53867)) (.fork (leaf 0x1ae27c4b893) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ea3646a8c5)) (.fork (leaf 0xf21dc33837) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1622bc5388f) (leaf 0x14167b284))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1b234464889)) (.fork (leaf 0x2d83b03e0700da1a83202c) (leaf 0xb956b236))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x15226444809) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x87)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x15d6b3294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(inc h 53 6 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 49 [53, 57, 113] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(up h 121 [122, 123, 113] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 15, 3, 27, 43, 75] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(inc h 60 7 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(low h 54 [53, 56, 50, 62, 22, 118] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(forced h 2 1 (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1776e75cc)) (leaf 0x17e2ec5983b)) (.fork (leaf 0x1ca1d436865) (leaf 0xba15426845))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1d239462865)) (.fork (leaf 0x1aa2644a893) (leaf 0x132834)))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x1e6354698c3)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xd159b244))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1e638c698b3)) (.fork (leaf 0x1d62ec558a3) (leaf 0x13ae6e4da))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ce324638c3)) (.fork (leaf 0xfa1b435865) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1de3ac5586b)) (.fork (leaf 0x14227c4c821) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x153ea028e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x2bd)) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0xf21a433865) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1d239c728c9)) (.fork (leaf 0x1b22e44c889) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1021e43b859) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x19e32c6388f)) (.fork (leaf 0xde19c2782f) (leaf 0x11e88c))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0xf20e41b819) (leaf 0x2023846e8a1)) (.fork (leaf 0x13e2444788b) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xce19431823) (leaf 0x11620c05803)) (.fork (leaf 0x1ee2fc5b837) (leaf 0x14c8e8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(prev h 56 7 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 25 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(start h 6 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 91 [95, 123, 27] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1696cb594)) (leaf 0x1722dc5a899)) (.fork (leaf 0xe619c31823) (leaf 0xbe13c0f80f))) (.fork (.fork (leaf 0xf60f41d82b) (leaf 0x1d639471863)) (.fork (leaf 0x14224447889) (leaf 0x1005f93f0)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1e61ec3a873) (leaf 0xc758730c))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x2023c4748d1)) (.fork (leaf 0x1722c454889) (leaf 0x13466127c))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x2023045c8b1)) (.fork (leaf 0xe21a432829) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1f23a4728c9)) (.fork (leaf 0x14227c4b88f) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xfa1ec2d83b) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1822c457891) (leaf 0x149e8c516)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x181efc2a8)) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xee1a433863) (leaf 0xf61cc2d853))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x16e27c4c897) (leaf 0x1338b6)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ea35469855)) (.fork (leaf 0x102175) (leaf 0x124898))) (.fork (.fork (leaf 0xb215429815) (leaf 0x1f23d4798b5)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x13f677282))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1d232463889)) (.fork (leaf 0xda1942682d) (leaf 0x11b806))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x15a2a4528a3) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x16e0e41b833) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x18628c41803) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x15aeae292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(prev h 52 7 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 61] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 22 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 96 [92, 88, 128] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(inc h 59 7 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(bitC h 57 0 0 (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 91] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1518f2)) (leaf 0x10e1b9)) (.fork (leaf 0x1ca1d434865) (leaf 0xf61cc1d833))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1da39471865)) (.fork (leaf 0x16626c49883) (leaf 0x105e04406)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1ae35469853)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xcf597242))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1762bc5588b) (leaf 0x139e6c280))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x388350660c818a30842044)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x1de3ac738e3))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1de3ac718ab)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1b23544c859)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xeadce252))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x1f63cc758db)) (.fork (leaf 0x16a2cc51833) (leaf 0x14785e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x2b5)) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x17e2ec4f89b))) (.fork (.fork (leaf 0xa611421803) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1722644a889) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x108177) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1de2bc5382f) (leaf 0x145683286))))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1a233c658c7)) (.fork (leaf 0xfe1bc3582f) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1e23bc678af)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0x1be35c4f85f)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x2402803004003004)) (.fork (leaf 0x17e2dc59837) (leaf 0x161ebc576)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(pinD h 56 1 (by decide))⟩,(bitC h 27 1 0 (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(up h 89 [90, 81, 25] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(start h 2 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(bitC h 58 0 3 (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 103 [104, 101, 99] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 91 [89, 95, 27] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x16fed829e)) (leaf 0x1822e45a899)) (.fork (leaf 0xca18c22825) (leaf 0xde19c17827))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1e639c718a3)) (.fork (leaf 0x1a22c448889) (leaf 0x1035ff260)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1e234467851)) (.fork (leaf 0x1e61dc39833) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1ea3cc71873)) (.fork (leaf 0x15e2b45582b) (leaf 0x13766727e))))) (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x1a632c61883)) (.fork (leaf 0x1d61b435863) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x1f63b4758e3)) (.fork (leaf 0x13e25c4781f) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1b235c64859)) (.fork (leaf 0xf61cc2d83b) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x1fa3ec758db)) (.fork (leaf 0x16e2d459893) (leaf 0x14d69328a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1887092ac)) (leaf 0x1822fc5d89f)) (.fork (leaf 0x1ce19c31827) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1ce38c53867)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1b23544a855)) (.fork (leaf 0x1ee1dc39867) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1de2c45788f) (leaf 0x14267d284))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1b633c658c3)) (.fork (leaf 0xe21bc3582f) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0xa213425845) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1be36c6b89f)) (.fork (leaf 0x13623445883) (leaf 0x12d82a))) (.fork (.fork (leaf 0x10615f) (leaf 0x5b036)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x15e6b5568)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(inc h 54 6 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(inc h 61 6 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(bitC h 46 0 2 (by decide)),(filled h 26 (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x17aeee2a4)) (leaf 0x1f62ec5989b)) (.fork (leaf 0x1ca1d432825) (leaf 0xa213c2684b))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1aa2d44a815) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1b635c69893)) (.fork (leaf 0xfa1d439865) (leaf 0x123816))) (.fork (.fork (leaf 0xe615429843) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x17a2c45688d) (leaf 0x13be704de))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1ae33c638c3)) (.fork (leaf 0xfa1b43582d) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1d638c5586b)) (.fork (leaf 0x1822844f821) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1b634c6585b)) (.fork (leaf 0x2022043c861) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x2023f47d8dd)) (.fork (leaf 0x1e62ec59893) (leaf 0x1566a5290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x37c3f8600bf1742d84f03e)) (.fork (leaf 0xe21a433849) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1e23a4738a9)) (.fork (leaf 0x17627c4d88b) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1ae34c63897)) (.fork (leaf 0x1021e43a839) (leaf 0x12789e))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x147e88288))))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1de33c6388f)) (.fork (leaf 0x108a0f) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1101a7) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x102139) (leaf 0x1d639c728e3)) (.fork (leaf 0x19e27c4888f) (leaf 0x12f82e))) (.fork (.fork (leaf 0xd619431823) (leaf 0x12222408809)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x1656c3584)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(inc h 57 7 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(low h 95 [96, 93, 91, 79, 127, 31] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 27 0 0 (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x11f47fb4309a072152c81d430793422fd2182d049039e412a181c6f714cd0bee4a282fa86032e945e742ff917e06a217ec1bb04450bee4a181a885f31ddc63f877885ef2dbc5bc8bf485eb22fc48242f3889230ec22542f1931632944c241f19cc607c47324083810618fc5f142ef97ca1114226806b08f206b2175c07d00fe2d645f141839306060c4c442e9836a1eb436986cc85cf052c23342e38f5a0b865ac8b3e85bb1e443cb82ba85b7262c64a898885b32df4495898285ab215442b8bf485a72d645ae836a859f287450f81a8858f23a448242bb93260aea160c9cf139a2fd215ec343068a069215dc997035d01fe03f87ce857303d407b81ac856f24a449681a8856b07a461081e484d309a4159c3bb17b10ac619d833703490abe5ec83c5055b01f406242aba0d641ea11fc23f1d890aa611f8ec2854b08fc76042a1847e3afa14fc23f1d79075e0eb8ddc853b075c6ed429b83ae376214cc1d71bad0a4e0eb8dd4840b08146e74291840a3732147c2051b950a1e1028dc8850b08146e34215842a36c2140c2151b5d09fe10a8dac84fb08546d5427b842a36a2118c2311aad09e61188d5484ef08c46a9427584623542105c20b1a71087610e8d2884e70874693421f843e346a101c21f1a3107ce68581f3040633f2138c1f319f109be5eb86fc84db2f4c2f7426b97aa0a8204dcbd5013509a631f826084cf0a445f2426597ce2df4131c8c514cd09865ec804101890976376877e84b31e1436c8752849b1ae435d8bf48497018c0d2424781d62f6a11fceb900023aea11ecdb30dc236d211bca21144606a2110c75505da01045ec4219975e2b220c3c1870ea908566d281b51b4d08166e18dc5029b1bec0a68be6840336cc60e8db483db377c38f8de083af37440e48dd28017356c005822b046236340eb8d491aae359c0058d8f1ada35da0ebcd7f1afa34fc60b8d40801708dc11e82311ab208ac6a582211a7a0874697821903da0804102821503ae002c83c9077197d002e0058ccc83af075c66d4215842a3392102c20519e508061008d0283db07b468942198432348211ecd5b1ad508de6b68d7a83e707cc67381b119d107ce0f98cea846335340e38d4e8457082c1108d3a841708ac118820b040607cc6868d0f1a0e33ec67e8cf719d603cc6744231843e3472115c21d1a550886110821f0432347a110c21d1a59087e68a80031a2d087669181b31a4908660f6820b1a2107b610081ed1a010806102820119e1081610a820519c5085610a821920ee41d465e42198016332a10ac1d719b1082e0f6820319fd07b610081ed19dd0806102820119c10816102820b20ea41cc65d420b80163322102c1d719ad080e0f681f319d907b610081ed19bd0806100820320e641c465c42038016331a100c1d719a907ce0f68cdd03e60804837906d196908060058cc283e7075c66841ed83da07cc838906f196d07ce0058cc483db334c0ebcbd5199d002e5e88cc080130024630800a83a7002462f800a839f002462e800a839b002462d800a83970024628800a800f002461a800a800b00146028006839300146018006838f00146008006800700145ff8006800300045fe8002836b00045fd8002836700045fc8002836300045fb8002835f2f5c5e98bf0835b2f545e88bee83532f4c5eb8bec834b2f445ea8bea83472f0400541a1972a002a0cfcb0d001506764fd800a832f27e4005419393ee002a0c7c9f5001506364f9800a8313235c003418591a2001a0c1c8cd000d0606465800682ff2244005417d910e002a0bac713000d05b6388800682d31c3c00341678e1a001a0b0c70b000d057e383800682bb1c14003415b8e06001a0acc701000d055e363800282ab1b0c00141538cea001a0a8c673000d053e3378006827f19b400341398cd6001a09bc669000d04d633380068267199400341318c5e000a095c62b0005049631280028243187c003411f8c32001a08ec617000d046e30980068233184400341178c1a001a08ac5e90005044e2f280028223178400140ff8bbe000a079c5dd0005039e00385db0009039600385d90009038600385d70009037e00385d50009037600385d30009036600385d10009035600185cf0001034e00185cd0001034600185cb0001030600185c9000102e600185c7000102de00185c5000102d600485b9001502ce2da8008816316cc00440af8b5a0022056c57f001102ae2be8008815315e400440a787da0022052c3eb0011028e1f38008813f0ae4002409d856a001204cc2b30009025e1578004811b0ab4002408985520012043c279000101d613b800080e709c4000407184d60022037c269001101b60ad800480d70564002406782ae0012032c1510009018e08f800080c3046c000405f822e000202ec0b90009016e05b800480b302d4002405781660012029c0b1000901460578004809f02b4002404781560012022c0a90009010e0538004807301d4000403580e60002019c06b000100c60328004805f018c002402d80be0012015c05d000900a602d8004804f015c0024025805e0002011c029000100860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e0028019000d005600080170005004e00080150005004600080130005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x9e482f43e18462419a19ac33520420f8480c4335866a40aa1efc3df203e0f8480b43df866a40a21edc3db203a0f8480a43db866a409a154c2a907b23ee2154c31d1f890a9615283d91f6d0a9618e8fc285430a8415283dd1dc50a961f28ef085430f8c77f429b85360a841ee8ee085430f94777429b87c63bf214cc29905360f7476f429b87ca3bb214cc3e31df50a3e147829907ba3b7214cc3e51dd50a3e1f18ef8847f08fc14784151d510a3e1f38eb6850f0aa414384151d4d0a1e1f38eb484fb0a9413e84151d4909f61f38eb284eb0a8413a84151d4509d61f38eb084e709cc14d821f1b760a3a139c1ed1bcd09c61388299050e09f46dc427183da3792101c27507b60f7c139820304e20fa2176c04117b1031e7d283bd1f4503165f08bd9007e031c06282ed18220eb2078c65b17b6025432980f0874715742b083a317cd11360d986370c650f463c283d088172f945ae8b5908161132091c1b507ee04a4091448f8366024c03b437797ca11ec1bb4147836a05cc0a381228603002418042e796fa2f9c5c182e688cb2b64567446188c211940ef448d84aa21fa245c225184a08a2244cbdd0fae31a43ea40ef90f600244f88bce81d703ac07742f385e62f92174ca1f05d102ee0e380ba88cf119c5f344878fa62f72242c7d117b9120e3eb8bdc8903001c44a436b86d62f8a23fc001114511f65348be688e729c45f341cf839e2e62238ca6717cd074e0e985ae819303245ec446f838e19e2236c96d17c5026e04a809a88d725bc5f1446980061882222c44517c9118e0da812286d30da45f1437386e62f8a1b8c37117c5117e0e4871488bb06cc03b40cd819a2f6222dc0c517b1115e0638bd88197032c5ec445585da2f82229c44d17c9110e2218be4889311245f24447888e2f92225c44b17c911462348be6889f11c45f3444188de2f9a21fc46d17cd07360e6850880d3000c034426f829a09ba21ec1b50d9910ee0e98bc6887300245e744378f9e2f72074c0e917b510ce0d98632885f1a945ed427f8d5a2f6a13bc6a717b501060208be0843f09fc13b8d9b1b3a364c6c88d6d17b203f46be8d831ae2356c10f427784ee35b46b88d5b043d10a6128822e884f3dec1ac8f7c85b3231416c44259c221e3470940ed81da2f6a12ec78504b90fa61f48d0886130c2481f4421861240f213bc2771b110f7e1ef8d3487b70f6c6a1441f85920b34564441d9cc6204c732441b97ba203436c87d688333dec4cc8f7c882f00140d644159d3e095474e44139ce239cc7318e651cae30c472742b3851a0daa130c2b304c1104615e853888170a345f1440983ce077c23780470735101e2cf822e88032d4c5a78bf487ff2f945ac8b5d17c60a3422243fd874a31021fdc39f15910fe64ca899117e90fbe5f2828908f211221f6cbd9019a302406443eb8e461ca40d441c5838a070c0d2422b86fe26645f142158e6e1ce40d4420b97ca0fec25c8444840b11ac5f34201836217aa0ebc7330e5a06a204bcbe708de119c04b88c704d5002e10083eb03ae081410e8dc1042a002c6ad820b1ac635b46ba400b9ada08ac6bb8d8b0016368a1f5c1ed1bd508066fe8dfb07d608046f643eb843a36f4148829d050307b46f4421d85020fac13b8d8b043a08ac6bc43eb9b4209dc6c38d7d1afe367c6c98c191b2109de10e8d6d1ae9087e0f98d5e843b07cc1058d6483e709dc1f583ed043a087c1f481f287db0f7c69b43eb87b635121f4cd050c16341a1f3ceab000e3ab21f2cee5000a3b9a1f1cbe1059a3bd21ecc3e317b63ebc1ec8fb087c73ebc4f78fb087c32f94808837d20250c265f2830884f3416c0e9905c8463418c00490648457082c6b4823107b608ac6a4420b84f20f841ef820a87c30f6c6a343df9a622f74699808317b10f7676b88c71db10f6e69f80951a810f560d781c703590f46376877c879f241448785ff079606bc48a8bf48797244c1df43c997362b7c56543c795b22b3a1e0c7d517b90efe48c81ae8773053404a87f903bd0cbe1978be082b32f740ae81590fa104863bd83af024206ba0a9cbdb0272054c35343b592d22f8a1d8c7cd17b90ebe3bb815b0ef50eb6198832b03590eae7318e6510562f721d4cb7d142a2cf21d3c2b9007a031a1d1c8c513190e860a481de873f238447381a8873711e423d81ac826b2f6c35481350d490e262a183fb0a710e1e4d589af035d0e0e5f2838307f208621c1cac914362f9a1bec4d117c10dde09782f286df11c460f846a86db050c0fa81e081e303c40d7800505710d96295851d03bd0d8e73181fb1cc90c2681c903b06122d6c5f1435b8efe318c3be4359934a267c0d7435794fa2a045fa435585f62cf21a9ca19142e06a21a7ce171c590d364f189ca86972df44a188c306932634635898681df03bc5ed434792e62f8a1a0c8c303510cfe5ed825701e10cd681181cd20490cce615822486532f6c12880f0864f093c17e43259fea3fdc5428a87035d0c5e4628b7d062d0c8e5ed825f01e10c860788bda81d72f6c60a80ea812b025432e8bda863f3d3c7b1431d9f76072c7de431ba08a0c6a153c4ff054d0c16182904e86370c14826431386262f8a174c7170de60ba218cc86d10fa0bf218bc2fb13050c5645c898a86270dbc61d837086231e1c3bf430f959e32cc566430d8f0e1e2c5fa430b9fea)) (q (ReplayFast.packedGroup 6 0x1e140d745af8a5223145be81210b5b260c234898d027206ba039c07307ae02cc5ed84670c12231c482407397ce27ac2d58073118e24143048bdb04a20f3411181df0a4612b40128093061e06941be805f05e516ae5f3820508ce148c25181cb079a0c3c2978bdb0f0e18243bd45a78f0e1dea2d2c90f120a048430482bb17b6262c128809503bd16562ca81928b4306241df459d9702196c4c1459b873611222cbcbdd104a15120cec2cb058a15b209fc5830a360e942b7848b044a08a4256871d061e09440ce4133827e04cc13b419d97b618244f584fd02a62424328898904ee2dbc5bc819d0d6614ba2cac60109f9164e7f58ff88997398c40c8e64890b132c242459197ba203c31e82788b1b2f7442a880b0911162e1468454890b15240e9427997ba1214639848683e735b40f9420384f2010410145899e163c7a2c3ce110f2a384a0d5ce110356384a2c2c6570351160e1dd8be08b03157c2ae854e8aff2f9c1028c3d088115f65ee823b0a8a1b640b487528af718244f484fd0af3265c32889888aef3f647f545758a4608122b9ce391c8115c65968b2915910e1e731881b1cc90b5e7bd83871ef9096e5ee86d910aa0f02124c24904b6148a168c2d705a206922b7cbe105960b142b6c1b70372069205dc091017515ae4848c91121515a62ff8908849b2f6c2ff865b049a09da2b3cbdd101a1512292cbe71fce0c2c26c8fed1ffa14922afcb7d0aca2f9a2adc54502ba05a438e877e8a4711dc2914553931a04e44c14551847208cc5f9454f968632cc5a0453d901614f22a6c60917b5152e041845a8a8b2f7411d86d9078104166c98d91020a042c0d6416782ce0f022a0c4e317e514f64088bf48a6f3dcc7c4407980f2117229acf891f35048606f80d902360482299cec704ce3b22298c179044511ae16582c5038911a645c898d0312243a193c1c509162f7411d86d9086e020c22e832702e606920c9c1930576262217ec25105f9064e63686530a1904763a6811d0ea501fe2458adf15b202545ee823b01b2037432d8bdb04ae088c0b981a508ba020c05e807f090e0c843a3873d1022202c305852f07f20f2c235819308d114be56c8adf17e914b67ee8fed1ff914a6462890e845708ac0d6452589be0f6c182849f05020c6c14e452388ea2fca290c80f035d143e2878be68a3f09445ed451b874a311228cce411cad145e2898c910c02242a289c6011211144631c84328a1f11d427184408a1b0aec0d788b91319142e1118c230451142632b8432848b08cc122822889db2db42768be2829f10dc0a783c08a0f247c48d8bf4877f0efc41288290a0d0efe4108829105620941df8bf48a0f24740d7405980b2014c0654505944208dc10a8200833f063c0cf8bf489df06ec277419f833e2b32281c84f0a031c6442444ff8f161dea27ec9051212060409044fb87ee0fd40d244f98e622b22279c84f0e4e2122278c4ed0a862d0a0a2c14508c51036207840d0349101620283b38a8614e2159cbe309da2f945f182b107660aca277c24f046a0594117436f86de2f9a276c54b17c913a633d843284cf099c5f040cd97b20334609845689cf020406444e59eae3dc2270cf571ed512767988f46892f3c1c78d43e79e0e3c821f1c3e707c512567348e7c892739a47414491874e394a20ace3d1ca50f9671e8e5885270a4c71641ed83da38221eecdf11c110a7e6f88e02851f09d420a8f3284eb09d41f28f1c84eb0f7413a828f053e3b3a1eec3dd1e1109d61f48275093a3a521f4c3e1092e39fa1f0c3d5092a39aa1eac3a7092639521d3c3a7092238fa1d3c29307d238ba149c28505263862142c1ed050a38120f6c27b03da37ca19ac01b00320e9c5ec4077836601f40dc807686570cc448b892106560f52155cbbd110509c65de86fe811715b404541ff8b5607fa0f9c1f31b0609c41f08d9884f707cc13d82ab1b090c2619a830887bf0f7c18444a5866a129226fc3df094913767f8900289b73fcc80044d99fe2400226bcfd11fc513567e88fe089a73e7c15444d19ef23e3a266cf771f1d13267bc8f8c898f3ddc7c644c39e9e3d92260cf271e7912fe7948f3c897b3c9c79f44bb9e523cfa25bc2a11e2508fe744823e896b3a2c11f44b39cc239d2258ce611ced12be71a8e488017002c71244ab8016388a0f9c4ab03e63582255cd5d1ae508c68298230853b41441184291a0a6415a140d05120ad087610e8e0c84e70874705400b843a002c707421f84e637d210ec4ab05020a74148821f043a36fa255c2731bf1129e1398df6846341541184305a08e0c12184d0370611129681a8308884340cc210449fa062108219ad00f06690f7e806833487b740241ef43d9a00e0f6a154cfad05510a967d582a4863b3ea418e83d91f690c7618e8fc0882b3c641f2c3dd1e090a8676a82a085373b4c14d42999da20a621f1cecd051d0f7614f83e307ca3b2c1ee8eda87cb0f9477443e387c63bda11fce9b047d0a1e74c828684fb3a5c13e43e79d2609d214fc49d053e0f9c74884151d410f9e1f38eae893b39ec24bce67092b3944249ce3b092338ac1f4ce1505273804142c1ed1bdd09ee6cb827083db0f840f68293050a36dc6ca827a83db07b46f143e19b020aae6ae8d6e840733dc101427999ea080a118c2ab046209e48304231846241a2155c2ab07c2) (ReplayFast.packedGroup 6 0x14bc5f38acd11860faa129c07704a60a8c2018be4854706f411c82330f621eb45f280010abe2d1c5128a1517ce158c2a88523098a114a129c077047208cc5ee8be1086e2f94370840316860ea459f855f17ce2894223852304a607942b682c483c7249c4e58bae800307940f1825117b60a8c000834b0bc60692201c59f03760e8c1d98405080606922f6cbdd0bda10da30bc9891701132e31c84ca818f031c26a46159e063c2a309c5fb0bfa2fca2ffc5ff08322f8a308cbdb01da303c190460f9f0a18362e28f97063916c63c485b08c0721a442445ff9ef60e147be45359ee614d4152432586160c945f345fd9e560cbc79645fb9e5a3cac1968be08bf33cac6248f2c8bef278c2fac609121117ce343868506a517be39b8a1915910b1e46282c689db13b45ee45af97b60944076416f82d605bc0d245118b5e2f6215bc2b70a2117b664383b0859b0b345f041038a46040c084839a813b02740d645eb9cae39b213dcbd91ada09ea296c3db0b8614b2180c87b060107c61b181f117e502ee15c80ba899724fc32c8432870f132c1c381ae8bd3398c2da8e648bb32d642ec45e79f123ff47cd8fed054a17962e18fdc8bc705245f345e18d0e1a140d445df812a260a096cbdd025a213c21b45dd93b6260a2edcb81169117665f185d9051a2f922eccbe3078a0dca025c04b01d5020e0418bd88baf1ea45ac8b488bab04b45ee884f0f52174e5ac843682bb05743be45d1918611fa2e7c1e7182a078a2e6cbd9007a0f1406545cb96fa2f9c2e04045848e011407445c99e2e3cdc78184968a1319f428445c78abe24f45a145a788b6014422b453990ca169a169c2d3051a2f92292c0f901f62fca09ec13d08c5140e436850289a73f9c26c84df060a0f8c7f68ffd07b6127c18d8bb30a7109ee0f9827b049a35f2253c1c9035d0f8e80d852487bf406c1ef40c7818e134a1ecd01b07b10c76063831c847b08f425343e18a660f8a14cc5330531080e11e820307c23a0a14dc533053512de29984b684e708f4139421f847a087a0f6c203047a07b210ec23d043909d611e8533040609d2248c23d040612421eac23d04060f52147c203047a14cc1478f4687d308f410183e88a77080c11e83e11cf90a4e11e820305250a1611e8203050909ee11e820304f507ce11e820303e50e9e11e8203074e3962257c00b095d137e80d84de8613406c18444a5a03612921edd01b07b5135e29d84d689ab14ec26a42a5818e0a92154c0c71f420aa22e2c53b1f99170e29d8fce8b83052423144a189420df418745bf82e605dc0d245bd97ca06b41cd8289088d16ee5f385b98296079a2dbc4131c6e39022dac829104a06ba2d7c0cb180e0322195cf2b06563cb22d5c6091209020e0418bdc8b4b16a45d8848a8b430b1416581a48b37194c4c34595976213e22c8cbe3076e0c4a2c1c251045115ee101823d050a10941a7456f91ca276c4e545318bee17b410044ab860a127c18d8538801708f4255856f1bfe156c298800a8adf09cc005455b835637b229dcfc7144a3f2211ec23d17b9080e1018bd8818f031c5f04539a0b208c2298c21f043913ae0228043019106260c0818913150c9e2758acc85cb2dfc50a8b48854706a40eb86810c060802126cd9301fa36420ffc67d0d0206a20fecba9087107ee49e81d99702153a0c2c189030a11b20e5c60903ae13f20b0c8c514e504fe1be8be482730df41f5830e8243182448240f1886e058424340b5902609e2059c53b0a7102963c286eb0efd025e2ae853880ff024c03b4079811e01e2039c24f0a6100262c183a50a362f9409f856f17ba08cc11c89eb00e6093c111802502e62f745f082c5034a00245ac8be300fa0aca004c24f04462f84162802513d6002429488c516fa0b1c2a784691306263408d809502720c9c0d74009849e088c0b9802502f21c7c1878be1058a069456f8bdd046627ac5f3814b0b0201fc00480b507ae02cc5ed84670882025c463847b0546243c0ff859d03be079c04a808f131616840fe407f97ce16040a5850f049e088c0b9802517c20b140d28ad915be0df45ee823b13d6029456c8adf13d62e042b3854f060214e41d9853b17c615440c983cd00fe09344ca8988814b077c0f3808f006603c40e580a50242208441582f706022fd2090cbdd07821b8406582e5007a166a078cbdd046608e411d85510a4602b40fd844b0dc20f02039c71d0ab601cc12e85ae80e71c744f58be700e6158c2b280f104a20f342da40f197b6182427e865102a62622039c71d13d616cc5f3857b029a2d645f18b4f00e62f9c5a789eb17020c042348121118e16440a6814303b21dfc3bb87850f121e2c3c3860b035e1004078899b1311164623380b30b550486234890f130604843fc86530b621dfa039c9eb0b6601ca2bdc77f0eee1e2c3c3860908022f6c0e5825107ae16d22adc71d046608e411d89eb0ab616bc38e89eb17ce16042bd8b810a9e0ecc5f185910b2915ee2bd871d17ba05340a4877f0eee18245ed8251044612b4012830f17c21cf41628437034a020c247457b8b6e27ac2d2857b118e02cc233457b97ce27ac2d288c7040a119c29184a303960f341878bdb15be2b642bd86090b4e0bda2dbcbe30766153c5b78b7900e5054609b815104ed16d61118523095a0c3c5f0837d081516ce5bc83008b63))) (q (q (ReplayFast.packedGroup 6 0x7f231fcd5b17b635fc12682848c770e7c2b5427b9ab609ea30dce431cae186a31bc31d1e4514b6124852c876b2f8c1da8c9f08d9103620681468c672f940d6828b05dd00ee018803a8c633cac1d68f2c8c5f09f47368e808c5b3cac1c48f2c86e718b459e43718dee29ca02bc36b00ae0dca091c149024509f61b8827c87c30dc41f0428786e20a1a25ac371096908fe1b8823e84eb0dc413a428f86e20a3a316cc89168d18ae5f281a5025218a65f284fb07360bca313c8c7121d189612782228c47278c27e403b97b200ec066462196b224ac5a042e192660b82259c0d501a2182425945739ce2104c20e857286fb0df451284448ab318042ac461f8b6a2f7211dc8e504750ebe304886d075d187679589211e59186e7378e370829186647286071209185e3708bdc8c232f7431c87b1086d17b62bc850c8bc718043c4877a8bb700140d745d9976a171e3d4850280cb09440f2806503bd01ae03584528b8b1e143a845c38dc221543c381868b770244308444d8c9a11322d9c7ad0f6206a222fc6d9101a1e1422f457d8dea10f2172c7a105c9135e1be8be486e33a3c2658e8c843b135c10e809f1c0d087610e8e1e813f38447098c291bfd023635b86bd035d0226044808d06e1026604f809906e10ab65ec82ad0349158633d867f0351157e4c18c9d13091536008800f17ce10342ae8149040914ce5698c81159114267b98fed1f1209242f244ef84aa09442a6877a86670ccc11343bd877a2f82274cb87087112ce0eb8776860f266c183447197ce1bdc23844b1896612c47318e651cb6393c61844d58376160a204c67b0cfe08da176c40917cd0aa615482ec85330aa426a427d84fa0a62139c2731c3d135e10e8e2085db170c26b42a185da3e047cc429b853614cc1508f1489cf0a6c788431d85363c3a176c31d0b890a967ce82a4830f0bb40c344cb90b22f7215bc0d1056d11fe06a8a21073e099c23f40bb803e02ea262c2350af904e625c813885672d6415944a7924e18e4284420b9256082a131c26317cd121627685d8887715742e3440397022df42af85ba87bb12e41be872715a10f0e2cf84ee87471e9c31c84e88713245c1d68921094d0e164f385b287070f0c2424379837a1c7c41e8222810b020c5e8808486a308f41ee426589ce2f6210bcbdb012203b2000c05b009e00044f5835104ca085c4f480ec84cb0d44000805d009e0e0c5ee83790b3e24ac5ac825104ca2ecc5a3438393d22f6a0f1cbe506fa078a1bcc379098a167c0e5437997ce28521aec79f09950d46000835d06a20d2a1b0c8ed11d606a21afcb7d168d0d2e4f589db07490b8e5ac8b4285b72e045a142a38f522cfa132cb8116fa0ad45f342499f360a92103ca2305c5008e304877680030b34011800117ba2f8423581ca83c711d422940018046071c1a8805b009e017402b838106f20e141b0835d06be00041038023038e0d4402d804f00ba015c1c08379070a0d841ae835f0002078a103c92b170204944c686590cb6081c2cf81cb17b9081e5ed83a507ae09945ed88c517ce22fc22e8207144a08dc12483210c160a8c10a82db17ca08dc51280ff17b20e8c5ee42db84a60802151cbe504461ca45f085a100be11142504207918a2f9c45f845d040e103c2d08be0840f2f6c5c0892b040e0cfc12b819904462ec42eb8bdc840f075c5f28be1083e16841648bb1036a04e40d484450c0e017c10384fc84cb072c5ee425385da032a124c25504ae075c11dc60709f9081e12a822283c7146c2cf8bdd039724ac5ac81318f420762092c92b17022622078c92b0805008e1c2802317ce24ac5be88c51319008e02d804f00ba015c1ae80f1056a008c10380c88047071c1a8805b009e017402b838506c20d741c0837906be00040788023056a0954127825117b6146c01bc0370241008e01187b117b9008e0118bdd16b1008e496845d0046094415a81e517ce0b6c5c6865704a6153a011cbdb0cae0b6c5f382b504aa195c4968bdd0c7213a45ec80cb0192081c5f28009004613ea089ca1504c903c60dc81b70b422f8201bc8bf0395000649381e300022f640f1859f01962f74493803717ba2ebc02089270d02044c5ed82530a220324105823b046608e45128a1517ca2f9c1a5852304920f5c0764037806e1ec409581250a1226245c08252806f2d645d78927046e06ec38e8be505460ecc1c4838280032ebc21d8001037a30ac1d48bdd17ca2f9c5ac8581167e07845128a21029a052c01b812b024a14244c58bd906520324305823b0e3a03c445c8559035d00de11b868101fe2f6c2d78bd907ae0e8a000c43b175e249c0008131024a14241d48bdb098a2f9a000c43b0002285411b8be70d02147c15a400188762ebc4938bd917ba01dc0658b5905c601045a3855f000200dc5f045598f121df2262c251056910ee21d87a117b910ee0fd8b5917b910165b3843a880708dc10543a38a22032411d823304720fac291834b888e114c370837d0e990d060dd8096854715842ae898d16922f9c3d6834084172d64105425397b606ec12883a303c9082e3d085da83c7249c0f189b5139a258c4b28be117b22f7406580c905da00dc42c8253047208cc5ee88590c2e31b432c898d17ca17b437087a1168609e4105880b10221f7421c82a30b3e0fcc1628447038a148c2ac83b28547) (ReplayFast.packedGroup 6 0x53c0b381ae8ae739042db8e5d0ae5186e4ed88e3118a24121bac28d06e9129613d823d1c0e1adc72183a70c362f72249c3db0949121e31e848687ab0f54249441797b6024c20b44a5894a2ec2380c9df0e011ca63db8b3c8e4b06f431247238ada1892390c8c513d2241238fc58f0b322fca38dc2510ada142a38ac4010e2915f64638466852f0e6c14b844e80d701ac22242cf859e15f2333c6830ccd1c5e04981de8d0b0c7c26340ab8db202aa170c7a9176a0b8216dc7b705b50b8e3d482e286bb0fe44c441698d0a0d7208ec4890ea604740b4459397ce3f9c18585928e2b073c5fa471384be1872298c531035118762ae814b03bd16e62ae85b88bd717ac35045bb86a2109435b457f918e260a25ecbdb01ea16ea0a0cbe7028211ec2bf421797b603d410b43879e2e130425e8f2b1e5a18747918917063a0e1c388ce6d050d1c3e5128ac88e1b21144238ac88e1700fc1dd84568c7f2f646b6863e8e130f2c29e470796722ccc56447059e72130a1bec37d15911c0e06c82d68e03196c4c4429195a60c3c399823684630a4411846c5931232444c345ab918a27a42d5449389261b14101434d8d060d32152cf850549188e5ed886d13c6188a37fc4e71e451bf600182ba8383070424741c5838a08d411740ab8f3612ac24440a7814e02aa290c601124215aa209cbe1059105a60b482ba853b2f9c5be852085030a0414e434f869e1054209459b9922166a237c63d0ca611ba0b1c23502ca058a37dc1f3053d1be679c866e8d133d9c270466d8d6619cc30e84970bd219322aacb890aa910e65c48438896b265c4c5440d83860044206429b896a0a6a11fc23f053512de25a84b6860b08fc25b4291860a0a42140c3050501130e33684c28ce319b47b0466f8cda3d7a139c2730ce1087610e8670850f3a1c143465d9c3a19ba2ecc7a90d1114ee05b865c89df1a0c2ec42b7816e0ada23fc24f09dd034e069847e8177007405d4241899609020fec87b03f9061e30b818684d7231c13543e18a760f82296cf730a591bd65ed852501d9012e5ed80f700951b4611a86d08d87364c6c886c302091bce7b385348a5315ac294860b13d603a2378c1bf03821682355c6ab1fe91bbe5db88e315911ba6433879b1091011e0ef804703cd11c62388be68d9f39b4249461b8d9e186a13ecf671edd080e101827c8dcf06ec12884068dcb27641ab469193b614a233cc8c50d210eae7318e65075619e223ec16d08f91b8e1a783e48c33276c30c46e184a206ec285453b9c6e14ea36fcb9b16a22d1a36ec5b30c411b6e1cf88c5051d19ce79b86728daf2f6401f823508ad1b5611b82a287c717941f146d3944a0fcc15146d182de10a2367c6c51cd902ae0558bf28d9b06942b685c08d970fbc0d646bb898e3dcc35d46c993c60482259c87309651ab66c98d910d5a0412363cbe508a6306c223416384ae08ba0a2c16302890a8e5d882a28d8b10747274495892a0f82361c00501191b0673183bf1cc919867318e6503eb07d4330441784be03a20fcce631cca17a40fc81f5082d17e6795891b1e59125632784948af73cac796861d0af5172633985f90b911afe6c9810f1b2112ce37884b28d7b041c08146bb9f12031c269c2490bca134a35cce85050d1ade70d866e8d6b133c5f246b39e6a19ca357cb590f622cfa356c1c901191aae24c8ff68d530d3c721437d86fa2b32011c86d0045193e1a7841488430f6418dc4210635104e32784128d4f125c31684128d4b3c3478f46a39e6a19cc7ad46a19d0209f234fc34f1c86395a1f4c3e907c1126624c849b03591a6e43380a485cb2d641724699909e2f7234bc2c113951a565b38b6117e90e8e32b83a28baf28545d88b7d0bad1a4e24b841285472d641514691873e19aa346ce6303f23992345c61702391a260de82510445171e5d885c68d03094411145079e56141c796443d8de210f22f6c9e90bd9118e229844909da118a33cc82117e919de3c286d90ea9166e4cb859a8ceb131c0634471918a11c2330c1f9035915564f6843882bb05a40ae40b38aaa02ca32fc90b18ca243a2bdc917035d127e24f831a89a71984269449d8cbe356c2bd43e38cc20f8a209c4130939080e6ad865f0405130e20984c2863f104c18f41ed9ab607b2248cd5b0cbe12421eacd5b0cbe0f521f4cd5b0cbe0fa229dcd5b0cbe14ea149cd5b0cbe0a4a142cd5b050907ce6ad81f2869f197c1a743a78cbe356c1d344af8cbe12ba005c65f001638d472543058cc20c1218dc661063519ce2098f4a8ce3197c719466f8cbe38c2336c4131e9919ae4f48605120914864628472895720342904471971611c2231c617086d0a3e4f48120827704ec23142758cbe104c6ad8275093a198c14744a58cc2129425541358c1204d427e46698c121dea249c49304f9199e434879b09e5027602d80310139188e09a86228ccb2f8426784548cc717e478b46618cc22f9c8208b8d2085198682085652085104e7a084131e8224bc7a1441397c60cf47a141759cba104a0b3c17502cd051609481448cbf389c0de8e288b6f393c72d85b68cbb02e4303863a8cb316a42cf8b468a5b3e2429646558bca3fb2327c4970c9b12541f04443851a110a325ce6303ea3992323c2510a1519165ec8081078a1442321c5a300e519066c98d910d821afc5fa41fd93ca)) (q (ReplayFast.packedGroup 6 0x1e7e30680ad1f09156e35b855b03e51e7617d835e896b193c2ad84148743194425a41bf837e0e823ccc67d0b6d1e5e4f4855e8f2b0a7c327444b8e2e173a223c44b1872111a2f5cf0317c21be4337832b1e3e10943258f0b0d5217aa09ecbdb0d0604f20f9c1f30d6e197404f86fa895f1e443b04305895e0c1211fc49d0cfa12c42db823e85db0bb45f3466f9e7619ba338cf3b0ce1130e79d84c289cf3ce433841d589ce07523b1c4e71e490c7618e81d4850f39bc14346a19cde1a82139c2731c8d002e139800a843b0874722467d843a391a24ec21d00150f9624e83e4882b127420a4351893a390a13dc27b06a108f613d823c83e707cc1a8429385261d8a091c16f0245092e1258be487ab0a4c1ea46358e32217442688488ba3285c2e844a38cfa18d2132c26517b10b3e3dc82ce889b0b3425140b9925a113205bc0b9016d1c5e06e8716897f025425f413d827a2f6a3c9cf0303d90e9e5ed8d7f049a0e9a301cbb10812180a3c7c4ed0b01013e02780ba860b12c418247519e0607b20b8c23502e11d1e20485c6847f1ae411f43058ea208fa0f6c1ed043a09ec11e41ed801638dc72284b1060a12dc73c85731ada09ec11e874703da1e3c4238bdd0b8d1e3e6b6827b047a07b45ee878e8f2307cc11e478f8e321ea4281867f0cf608dc20f40cf81ea02040674667976e199a097c4cf025d07b65ed8d7f049a07b23c6c0b7073e0d4c564444f918a113a156c2cb055914d678b8f1f0b910ab61db82c5007e0ab203acfd50992031c29a80748947128c187476b812a1594362443997b6097c21c473797b60f4c3b545d191c2174234cc39b09320a722eac6990c2e17543b28bdd0f8e12222d6c11b0b59091e12389eb0e6d1dae5ed8055082d191e5f183c506d60a345f2432380920c8a047c3ad08a901ee03d808f067606e422e44d39ee63e2426944a78b66129a2ddcbdb1afe191c0f98ded0b75194e7a984e50ca51cb63968bd88ce71e6c425876a8237046c48245c98b921aca015c02b006203aa24bc6b30ce6198c24b478b810609e23c3cbe7028611ec10241238ada048c0d247818bc631e42ac477b8996213c114471781ce187a171c92b05c50e862ae83a0866715945c0871682e305c419946c991c61b220d1c8e303451d866ff842503411d462b986b88a0338dc2b9416d82da057c3be41158b7e1892088c111022a1d4221ccbdb0a021cbc07443bd8a7a0ef421c4635929618d2363c6c701a917763b08f7a897f23142ee44bb9c9e395a0eac4bb097e198c79141d183a20754074429f84f60a7a280c05507a603a20d1c6c9030217da0d0ce070d6d06360d1818d03422fd2093c3f7024d116e4338500877b21ac29e4347868e0ef422d477980fa11722c5c72715a22f845f284d70b1509065ec824101911dd61f983408e532ec4394477391c62b323b4cf5b134a1da23b8ce5b1ce11dbe18381ae8edb219443d8bf488bf1bac22f476b90b621223b4c62d0d65046e08d890e8ecf0534023476597ba1ea41e0446d91c611b23b1ce3707a91d863a18f7c8c472d3c5b7854e827b18243114127824e04f225cc4d709722b423afc4ed0a8610321c0cbe30a8e0e041b442039c6e109410142ed82960bb209dc12702751d7647682008eb71d5c32647599e3e19b6359866d1e591d5e346875685eb237c17a47578bd2000c32581ac88df12ac15d846f035d1916781863684ef2f6c30489e910e6196c13b46038f6e180a145c39f159d04a65f2812907ee1122057cbd901ea1912056c42700060352037c06f015a02bc5f941a7876e14420c5c377051504be0d3812f031511b65db84f888b711b4041845a8e67135c56684b917c91c2e50a8ac886bf2df41af8c89167919b6359866d122e3caa344c60d0ca71a247c3459b8ca6265c5c0892b0b360492145cbe5035a0e6c145451197b20ae428881ac8c932f8416446358c6a192421945658aca2e345f3467997c6036407082bb125611b228fc60b0c12147c074427384e6384410e821f1bda309c70944a597c62f645f083c513a109b65ec804104d90f561ea8bdc8407080c149c29309490b3e05c82ce816f02dc33c45d78e662f6a2aac70b17b1110e49585d6881f103c0df85c0881b2d146528b3e874721dc2aa4355925a0e8a115c00f081903561158f7a8183030406a8b7d06a902d60418b590f4202d20cac14d032a1df21f1c25510d2077a125c4ed16b20ffc5f18c53088501d65f28fd507c5009603a802504951b1e0e48426889f2df44c641e197ce113c610843e80bb21bc1c2404380a6010c0f0404f80ba013c0f0428b85161b1a115cf7d0bfe08aa35ecbe501060204081c39b08c5040608186bd02020e6a022cbdb07a6015402247558a460bca132c0f504c9026604c8089087d1d4e5f183b700fa0daa3a4c2510ada088a2f9c03d08a910be50a8748848717cc3774241885e03f4358408b8482022c121474d9eea134406384d909be08c424f83db1ffa3fb42f282490e9709f47c54749975e238c2994747884a1ada3a1c99d13462fd239fc4191ea50a5e5f3829703591cee5f281ad05120bba39ccbd9007a03dc22b47378bbe0c8217ac9db05e91cd67c3860c8e67097c25e45d38ba62f720f5c14b04be07aa397c60b1209144604085108e5b01f428841ef817607bc0fb8bf28e57217443783f882cf) (q (ReplayFast.packedGroup 6 0x16fc1b285b9045e011c04a827b01c6165c05040e380061cec2de84d70d15028615d8315035e16d4243409b909e082c08e89e917ce052c2ae8be506122d6447487a907fa02d437882c5049e1dd400881bf0456079c02380e30136185c2ea842d0142053c412854d054e231c135811b0bb5082e08e83090e4e213c5d88603041504761e1811c826f2f6c07b8049048d047618484430b3e2f6c5f082bf17ce2f94427825f06120b2409b8be117ce1c9c42783090f3624ac004822b0c2e163424487e110221f9c3f483850d8a2644297811c826f06ec2dc8b59001206d411586170f522ec42ea8611029e20944158821073e017409b82910a760f2c297414197ce13dc0a043098e4e15045d8861917ca2f8c1a08be6811738dc7208e4f1cae2f945f3830b1fce3c0c5f08f5317c63f54247808b1e163dcc08c84d11eb6031c3a58f6f09b209242f28fed1ffa0f6c184823106360f642c98fd90c1a194c7c28f7d133e26941bf8757084a18b41a743e784aa0f9a02cc6b30cda039435681a6809f010c02c804e89930c7c26442b58836109a01cc09300720ad2292c525019515fe2b2857f03c105160db83f70289139e1fa84fb066715b419944b790d60e12181cfd5096e0c7431b831f0cea3f545f281eb0d560c0a0c4c1890c9912d6325832a834f0a1425a408589ce0214338401f803e007400b81a717b1062e3938adf17422b32055c84f01ba039c05540af97ca133c057818a8683167c1a041f583ea09e222bc7310dd107565f38be506163f5480281d50bd60c7c35d403197c22f6401e858b0062115a2e4cf0d1e3e1722097c235007e04ba30cc8e90e1517ce73287171cc50086010801f03d5036606c80dd0af5039607280e70af5006600b801903d517ae78184f8816738dc0fc80b289d32eac274458797c200fc1e2828d187e19920e0cded0b0e07021a0c3f30681156e5be862088fb1b8c04b4473892e3d6a175ce070ab5056e0ad847c84c7393c175415f97ce2314239815f04c512ee5f082be83571e443cc8287035637b41a884ba8bcf0a1c20e8710850f1aa4143454385c63d4c18f854286830ce41a04543a05a0b8c03a8f530df10d062a18340802b005400985a08ba71acc33843238a8e114a14bc649064505060a08296892717441a88e56850f393c72b8493050d17462128096891f393c24744f99e1613e2045ce4f1e0618dc2f5808b0b0e025c78541199e061d64212864e822f046408b874e8a832f84164453f92521742175c6a905d5143635486e289f31d8c045448f9c6e146424744bb9c9e395c1438425092738dc327448f884a025a1f7cad915990c0e26c86f906050f9e43480468767120c3b2808305a50c8e1668ac882872f9c23d83f302861574102432197b6024407a8320805f006c00c8bdb05720c8a014c029005e03aa016c4cf17c1009e013802d01d50cb65ee8e370f42390425d43298d26192c34681ea84f7019c13d43039ee6179c24942eb9cae025a0edc1db03ba03a2161c6f900e90af638c869a84f711ec22342299e1a0f9a112cb7f060507ae3188be083cb1c1404284c283831bec3274189884a193a045c6f90cde02163318f1e80972f6c1e9804a80e30b0c0d2405180a201c404580848303132c427822482fb09544368222826f08dc2ca40ed873e14ca061c27b0d6e197404f829e816b167c00440979c6e025c5ee40b38c9e1b3a04bc62f0d421074727864e806713d42a0400980120ca45f382cb057a1bc438e8bb117ca0fcc04b8bdd09da213c3d480331092030c164800905960af41948be717ca2f743d486f10e3a0fcc04b84ed016a00cc36c85a10f4624ac5d882cd0776123c05980830bc609e41a584f905762cb436281370a19030e5ed8409083d00ce5ee80090f520b245d8832917ce15742d086f105960af40d982bf059a09540618083006609e43f0817d0c3a077c0f2814d105613e44378559061e08dc30f852f122614ea061c1c110da2f6a05ac00917ba1ea442785a105960af417581c117b621b43d48bb11092102420f40b38aba123c04981eb016a1c4a004c2c90b3e1c7415f82cb057a0eec1a5832917ce16840d982cd17ca1e8c1f9892b17ba0cb4059825504a2093c0048bdb006e0864596857881670b2415f82cd0de2167c38e82cb057a0ca45f3855d17ca0c3c26b8bdd0b421e8c1f9892b0eea0eec1a58079044602cc041863d038211745ed8095051e18242fa8189118e0e242d88195040a10ac2f9839a81670b3416482bf05960af42cf832917ce15743788be50452132c11185a103661c745ee832d061e135c3ba853f0f462d641f9892b076602cc1dd834b048a01e41f782cd05920afc18784d717ce0eec01980bd018606045ed80ed06420f341eb860b17e6148c2b58905065e06144638455040a099c0ca86790b610fbe2e981c10c2e2f6c1f7828f0302231c01e878703590cb63d68b3b166a0fea0c0c28f0c1217d446381810f0e0eb422a8267085619e410285b1032901be196832f00dd0d4e2da88211056244c5fa432986a6167c2d082cb057a0afc37883bb059a0d2c2d582c717b6182c2c1848f012602f4194435385960afc1dd83530c320d4c15f89eb0c0e0b1a30cc2bd118a18642cf83a48f5700f43d3c02b08a90d4e16485a103660b341a9853317611e964ed85ac8f472f8c14685430ea5) (ReplayFast.packedGroup 6 0x52c12b8be5051a0f1435e80eb036e051c09d8047085a06b41028399011103ae5f081a5058901ae00e8bb50e4e2f9c5ed82570f52213c03584d70ee501d626b843508460c9c03a406b97b62f945f18be1051a114c23c806b05720f140248be30d7a0bbc1b5838f042d0126024839301d5063600e8bb50e4e238c1f789db0f5224f45c084b7052e1ca40fd8a2114461784279867313961fd40c68988852f2f9c5f2834117c509ee7b780d90d4509ae4f48585062d058e26e816284cb01f415941458a6e0512115c52d01c508960718280842b1374097830b1fc904b67ec812c8427126c3cf420b88ce158c29141ef9e060c720edc8bf0b3907560948f6f018e03ec0a2c4d9049203e432a82311ffa05120d5c4c70a6e031c12481a789b219540b1c0f91ffa0a040a2c3db01c505067c282a0825f179426d412d8bca3fba095cf751f1504a67b984cc81f73dcc7c5400b801612c207cd02d09bd038e816849e81a3020c219404b897a012a060c00d0b4102e61568bd8815f21ac2744051817a0142055c22517cd026e0558bdc8133111c5f2405580660f92027c7b10945013606882ce8067030c1a8401d97c200745d880330812171a019c727083d00be2bf8440803b026c00e8a150f522ec406083a9128a085414b401d97c22f6c017801d077608d419a401f86622f8200ecbe117b600bc165803f07762f945f3814b0136007c49586d317620b8c2b2801d04be013c1cd836f028a059409781ad052a0ccc2d0401f805e2ec43d48be702962f6c5f08be517ce2f8c00f839b051a133c16581290562082c1658be317ca2f9c00f839b099e0a3409482b1076e02bc1bb85490a8e14442d0807d0e5a026407c80fb006500be01782c917c1012e10b832113d61cba017c02f17c20afa017c09b005e2f8c20c8f511e2e40146bf8791093a37b40f9867d096200743cc8bdb049a40b47c88d6d0c7e06ac14d804b003213047b3831f17c23c0c1dd83350c6e084c161404b97c2026c0178be317ce35fc5ed824d04be00746f68bb105c635b4816863f03e606ac7a887910f32127433e84b10536012c0268f670aca3c5c802814b1fce3e441dd8f0300aa03d40218047041a0322026ce4f03e60d4472b864b0d9e38dc0d3402f97b6047404d8bb1005e0b8c4958be717ca1b4c5ac83b70f522f8402680f7066a173410682110106168409685ca809b2f9404d8bdb003a0edc017892b17ce1b4c5d882e30aca3c0c5f0814b0a1e081c393884f04be1ea4816804d09ea02e410b8001010209941e6823903dd02e678b8ded0c7e2f6c1268d7f03e635b40d586370f221e6424e867d09620a6c18e8be5051a04745f3814b0aca143c20c8f67200a0c2c7c88fd507360dbc46380b917b6393c6f6824d1afe07cc6b683511cae04ac1658be5076e0d8c325866103f20a542d080e30f1215b40a3854906ce061c292412b8d9e38dc0d340b981723c2c3828f1f098e1acc063808509a5047619d807e81733cb431689970c7a118c26b830f073e23c405c812b05e101d65f38be508821e3c223402f97b600747b383b71afe1e4424e8ded03e619f425887991c9e093404d8bb1205a35b431f835103562f847818e57005e3d4c14d831d063e3c5c31b90051fce3e4408e86cf0be6192c346832b00aa02b437c8335042601d202ac0d5060501365f3844105da0e6c1068264809710647c88f6703a900c66bf8ded03e635b431f8492805f38dc0d3401d97ce026c5f281cb17c600740a2802f17b60ac40268397071607440b1402f97ca026c0e58be317ce00740a28bdb00fe2f842d0401d97c20b246bf87911bda07cc33e8be50136072c5f38be117622e045f1804b17b60b2c71b85731c820a343c98f03093a12c478b83b7083a052c12f824d200a007419e833706760ac42df856d09f6049c6b683e50e220e1c018802f009203dc19a8055026e07740758233047213d446383cd0ae900c631b8be31ece0edc7a98fe717b640b47c88be501aa0c0c10b808104ca0e041c683d7046608e40ed401da00a35fc3c88ded03e619f45f2809b03962f843d48bb117022f8c0258bdb1c6e15cc72087931e06213c78b83b7083a09347c88d6d07ca1c441c38637003a000c00c80f7066a3d9c2e6821301060ad42a1401d813600c45118be503962f8c0258bdb17c20b2c03f8f171e0610746bf87911bda07cc33e8e370ae639045ed824d1ada0f94388863717c21e4c1c38f6703962f8c5f083b71f220b344278bb10f52116c5f38be509f640140e58be3051a1c9c25b8b8107de0c3c26b8adf0d7a0b4c16d82fb01fe14ec33b801d0c52185c1d9814f0e1100c65f2809b0f522ec45c081cb17c6012c78b8f03083a35fc3c88ded03e619f45f38be117b60b2c71b85731c8209346b683e50e2218dc3c9838700fe13ec802828d109e0edc7c8875f07ba191c02b806b01061af40f5841b00623d9c056814083b7184c2a1401d803a17fc132832b0283084c2a1405597ce052c5ed825f005e04dc0ee857c80972f9c5ed804b0e6e175c1e9805503b605041fb82d08417289427d875f0ea504768028f53063a0c7c78b8be517ce0c2c7f38fd50bd60754785874d1ef63df42ff8f1f0ed1026e184844317c20afc2cf8be10f520f0c04d8343068a0c244978727109e082c08e89e917ce052c2ae8be507e62d642958515049e))))) (q (q (q (ReplayFast.packedGroup 6 0x1ae43cc877103e6398c73287571afe182403a88b913d2241a086c2070d5e0fea058cf17033637b410f801d015e001c0e58be706163f9c5f08f9108323d9c3a88f0302f2401473c8145016208e411985630aae184c260831f098e031c0b18655049214dc37c86370d72030c3cc40b1984a051410482ec80ff007400385a917ce052c5f083bb125605dc0b9828d05620b341a583fd0b42067403e807f00ee01ec2d2824517b6025411c80b106ea066c01784230d3200f422a801f0be9042e3ac8163010a1422058c09517ce24ac4cc80a305e21b143b588c706de0b9c27a8522800f2f94003408b927a2ebc50a835e800f001c0bc842f17ce276c49e88e317c22f8c1e2817702e605ec158808b1442288c0a580b10a8e04340d9807d00ee01ec08e8237012a2f6c30281ff040209fc1308253021e042c1cd8169005d04360b98be10b4103be78585eb1e3e04a40ea80c71eb6136435980f90032036411886c7045502c65f08be305620a340e2408b91c60862003c00717c20afa003cbe5059a05dc5f0817317c60a3400388c516fa285415883c502f205ec29983c9078e16a40e2834b09da168404581bd1662177c3bc408b97c601f42c888c517c20f142d4834b174a2df40ce80770b4a02540e1400797ca0b345f3814b016205dc5f0817317c60a34158817902f60fbc0e78a2101162cdc59585b303362b340e28adf0a92079403e811d00ee16445ed80950cd603bc36288c706f61d0c003818c8117073c5118be7029602c46f6821f003a05dc5f081731c6e08745f1828d1e2e0ac47c88f531ece1d440bc90051cf2076417d81c50a92079403e811d00ee06e403c859117b635f433581f31ada231c2b986b903de081418f81dd01160a146c98d910d7e066c086818c840b2f9c233820509ea0e6c08085cc83cb2f840b985a083b302bc00e8179016205ec1f78ded043e05dc5f081731c6e08745f1828d1e2e0ac47c88f531ece1d448028e79159a071456f84ed09e207645bc8b6f03ca01f408e81b900f216445ed8d7d0c8207cc6b68573050a1ae404581ef063d07965f081730b41073e05881790a6507165f087530b4102c65f08be3051a2f9c00e817302ee0ac41e2817b02f216a45d28b9b19660b341a583fd078e168403e87530b220acc2a38549014602c45988ca50296067403b85a5048a02540e188c702d206320e1c11b130a1d0c1ac881d0a8906365f3820b03c1062e0638f5b02c63dbc32a812b049102c605185490a8e00745f083c50b520d2c1668cb3051a2f9c0a5819d00ee01e42d28245012a2b3c09f816917ce2f8401786990a4600f4058845508ce007c313416989c613d42a84043898e010a0adc0e30461051e6f6829e828b122c0ce41258eae125202ccf17003a39e402c409b973e026a08cc425034103f680283da81d70d841f580ea81eb185c21880f5090502be5f0801d015d0166359802100b103d6041836881e32ea41d140af8b3e093c05780b481d707fc29840af82e6070c111409b939e215c202409193260c52028c239118a0ff44f582c70b42157c305809508ba014419f40858c2a0212044c61503c901d61a989150b6901ae40e825a80933c2c0f28119098e0214021c0c70289007600e8be1059100765f082bf0e4e01240218355003a2edc471806b0bde1e32035c043003a2edc024892711c60d3439383ef17ce052c03a87a900d501d60248be5003a010c3d48be70296249c3698bb711c60d344e6872707de199c42789df0d06093c279885f10e20b0434a843b008a06ec04485b907c620ac04a84890db20282035c9cd0d062edc279885f10e20b0434a8045087606ec1f3404596de0b8a021c04317b601ac12b8044808700740358bdb0086186c30582570641010e00e8bdb009201ac07a8be700ea2edc0e582e30aca095c0a5804700862f8410683ec80eb012400e8be7176e1c9c47183ef17b601ac048825f0136238c4ed8bb702d201d434380f0813706ec30e406b8092007449388e3176e01ac1708a21040e17844ed89cb139e273417187a90e4e0fbc31a82f680d701ac5f08bdb04ae0b1416581650b3e0712035c06b17c20afa035c72717b600745db8049124e276c47183ef00d6062c30d88c50dde090c3488be10c16046c39982570776026c0dd80af16fa00744ed884f0092249c5f281370aa61e941c481c90db2056c0d68289044102be52d84bf0e25026e024801d124e276c5db88e3139627343938bdb04ae23145c583bd015e19cc12382c10d2a0fe407e81cf01360d5c237406b97c2012400e8bdb00d62f944ed88e3124e2f9c369808904be213c0dd87130b72025407584ed0f52028436c87170ec903ae427801d037615740248be5124e1b4c4ed87a916b2167c165841102e617042ea8717014101ae024801d02d21c9c5db88e307de276c035868701e101ae3cd8727176e249c27989cb0ce621ac3fa89cf00d502265f3855d00060e6c1b788c7023501d63cd8727176e249c27989cb0ce621ac3fa87f7139e0d72035c3f90249012600e84ef0091016e5f184450d7a0bbc0c3836900b6032a024c01d00922f8421782c880932f84164801d00922894236404997ce052c3938be10f52007449e8bb5109e2f94471818d00d613b42c0807517b62f8c08e804917c205cc2d04049811203dc024408997c20b2c5f1811d17ce) (ReplayFast.packedGroup 6 0x40147a9830503de0c7c017893d1f22014c7208055015e32cc50a8fe71faa2f9c185801d1cf238dc6f6821f043a00442b986b91e063d4c18281ef063e014c0a385d11ada004a027c5fb0c26148c191402f815e003450a8be105920eec5118a21196601b44f4807f0f62195c38e8609005e3e4447181ff009e1dcc0d185f707de272c0688adf0b62063c25289d304e2023c471871d13d22f845f18007142a2f9c6598b81026203c438084f100b5023e0478b1705ee219435882410f0605fc2a2826e811f238c38e89e917c22f8c0038a1517ce32cc278854f0d8a07f402d402f9bda087c00e8e37043a39e4057800d00220c142b986b903de3d4c18f8a1517ce2f8416490051e2e3c0c31b8e4106163f547f38cb31ece014c01780af001a32cc50a8be717c20b2438e806d00fe195c3d889e917c6001c1dd8b8102620e8c27886c500b60b32017ce4f1cae18bc2f9864b065602b4017405b96a62d3c2fa83ef159a0df40cb8401027e0b5418685c308aa007c02d407f803a2f84001807f1f220674047409f8ada023e1ce862480ff0074057800d142a2f9c5f082c91966288c1cf8a2107d60fbc11b81b100da27a46f6821f0006093c71b821d1cf2004418285730d7207bc7a9831f200a0eec7818e4106163f547f38053051e14ec09c8acd11722b7c162856d0c4a08b42cc858f099608cc03f8be30f422e04098865b074613c436283ff0816065c291853d06f603d203fce4f1cae18bc7318e65077e01e65bc830080db01b47c8801d17c20b2c0018bdb17c20b143a4839c80db02bc0068cb3142a3f9c7ea8be70616007473c8e371bda087c10e80110ae61ae47818be1059240147a9830503de0c7c0298e4100aa02bc0068cb3142a3f9c7ea8be70616007473c8e371bda087c10e80110ae61ae47818be1059240147a9830503de0c7c02981470ba235b40094055813e18fc23e40539e2e3d9c07740438eae0622018cf7b1efa0dfc4cf84250249004e5ed8d7f049a0152008cded018500360188013015e00740dc86430366010c0578be1003a06e4008800d0c8601f4159840d0f5a06cc1cf853280872f8c49582070085004e0188013001a007400185a90e45010e1cf8532806300c45f04039836e1892018c031003a16840db86430a660b32018c01d000616a4312819c805f1be402140179e0635b402c4007851a2f92001cbe50976001c4958003002e238c03f819b000e000c01880af039624ac0458be10776005c5108baf11c6276c5f3814b16b230941768563087616cc01c820f0b1e0e54029802f087e0254463806c807302bc003800301162f9c00e8031029605cc2458be113b624ac0458be7072616841cc8079073600bc21f8095118e117405e86c90b5d00c65f0819c802f02bc5d7820702f605e435783fa800712ec001801700fe0b3200bc0af000e072c0018a1517ce052c5118a21196624ac5ac8be1003a30940b981791cf2005c10d8039142a2f9c1858fd51fce32cc7c881cb1c9e10647b38751200a37b410f89e917b635fc12681f30f321ae40f7806f1ea20c7c26380c709b203e411880e307b63ff432a82490a6e00c42f540398072239c1cf85b3036618e45a185810b7e100c023839b06de0a540fa403982f202bc0018cb302f60fbc00b821b000e072c50a8be7029624ac5ac8c25007215945bc8b2b0806077c02382ed012a0e6c193809106de2b7c46382f1121e046c1fc83bf04b60aea01cc19b015e001c5ac892b0a9e000c51085b3002e163c2cc820f0436072c50a8be702962f841dd8c2500720e34029802f087e0254463806c807302bc0038b591256153c0018a210b66005c10d8a1517ce052c01c8079073610fc4638607120901fe0cc8191033628545f3814b17c205cc0bd84a100fe023c4f589e9082e1682047cbe1007a2f9c1dd86070a76241400f88c708aa01a40f084670212041c23a84770856158c29185510e3e074a03fcbe102e608dc0d985a080df27a45ed811d0b4101b6335843880a728545f3839b02020324275805303d100e65f081730b41005e0038003142a2f9c0a58fd517c20eec495817702e602c47a882b10696168403b807b012a0e6c0cd802e80072f841dd80af000e24ac612817b0006156c5be88c50f621eb41cf84a10072005c01e813713d215e405b865f071216cc0698454807305cc5f08007000602bc2ad892b16fa1eb43d8839f118a04340b98be1000e000c057855b037a24ac5be86df16b219641af8ba50b4a1eb43d8839f184a072c3bd817902f60f1c0bb807f00a2128411c88c5029600e4144828301a616fc36e8035016e07a40ef804b015211642b181ad039201b42d689eb0dea0b7c23081cc80732d644958b7d0cb21dec5f083bb00de27ac4f4821717b6168434c8039006a112429485af00ce02fc047406f918a2df449582d9089e243c2d6809507f21b640f481df05ba11642b1822100de114a086c15f0b5a27ac4f485a10332105a028c8c516fa0eec495805106960d2439087970d3a1a3c2d683f9103a0b74240407f87760ac41a585a100370b6404a8076800702bc003892b02f605e40868be706163f9c78b801d1f2202bc00381cb1c9e10647b38be10ea23c0c0bc90051bda087c73c85a9174a2e6c71b821d00fe3d447ea80b10006006c00c84c1063e131c06381630caa092429b86f90c6e)) (q (ReplayFast.packedGroup 6 0x12a2009cbe3000200742d48baf076e004c28d8087067616fc01c807117c1004e00e85a917c62f841628013000616ac5ed4013823a0b2c2b6811480072f940578be700020fc40098a25000624ac10386af073e14ca009cbe500022f9c00183f1144a004c3d887ad073e14ca009c0af00022f9c0018be3144a1034009400397c20afc5f0801d1cf202bc2d48ba5173637b45f3800117ca0fd4029802f039624ac00181bd164e1ec43d6839f144a093c1bc83f1078e005c35c8115200a0c2c1fb8fd51e061d4420c8f671e2e2ebc7c88b9b174a16a47f38ded1cf207bc31b804f164e38dc0e58e4f125610647b38baf1f222e6c5d285a91bda047419d807b00ee01bc5ed8d7d012a15e40f986c50c5a0cb44c889950e0a0eac32084c70c5e35b40638f0b082a042a027cf51063e131c06381630caa092429b85eb0df23cb407286c10c5e030c19640179c9e37b410f87990ee216ec7318e650be60eac41485ed0796145a001cbe1015e00bc0008a250c422dbc00e81cb175e16a471b8e4f125610647b38be717ca0fc4802830b07ea0fdc7ea8f171f222e6c5d28fe71bda087c73c875100aa2f6c6be89e903e61e6472086b91cae07bc0278f510e3a000c5528f03059618dc2b684fb05621de404a8091002e1c14044806d1e59005e26380c702c619541248537002e18bc36085690bd1005e7818e371e2e37b478580851e3e005a001c0af0ea2007473c802f039637b410f800117ce2ebc5f28a250c4201546be81f30f321ae40f78e4f049e16a471b8e411cae2f6c5b78b59125610647b383f1200a0c2c7ea8f171f222e947f3805b02ee089c26280590dfe01f45ed8f17159e3c0c7858f1f0d660394001407d811202140d5405b803a39e40578fe70b522e945cd8baf1f223f545f3800117ca0fc41858f67005e10640e58a250c422dbc02a8d7d1bda087c0f987990d72393c1278e371c82395c3a881ef009e3d445ed89e916b224ac2c0814b18a60fd41fb856d09f60ac42d284030ef21dec474844d098a025422880910142231c08b898b121a257c02d406d8d8218ba02dc3bf04f1013e8028f17063e131c06381630caa092429b85eb0c5e39942f980490c8a1be2017cbe1003a02bc5d785a91c6e2f9c0a58001144a013c4a388e917ca0fc44a2894307d60f1c7b38be3076e0e944f583f7164a2c6c5988f531bda014c802830b18a63f5478b8f9117362e947f38e790ea2001c0ce85a1005e16943bc8245023a01f42a48547012a35f42c881f30ae61ae40f7831f1e06070c31b88c712ea3df426380c702c6195412485370df2184c27a856308a1014e10f8e370439013e0578baf17c63d4c5f3800117ca0fc4802830b07ea0fdc7ea801d1f222e6c5d285a91fce28946f6821f1cf2013c3d087b10f5a2c9c3928e4f073e05ec0bb85bf1c6e0f1c158811d00fa01dc10e8f6717b635f42c8809503e61b1419683050ae6268c4ce86b90c820eac0f7862f1ada0c7c2f5841502521934029404f80b602bc0008a25009e2d045b7801d17ce2f9412785a9029615945f18c5307ea0fdc5cd8ba5154a2f8416580550e4615b427d82b100de2f6c201877b0ef201f404a859100da1b640cd8451118e262c08d835880db053c1e0871710420f3c463819b08a1016e38e800117ce2f9451283f111d22b3a02ccded0c5e174432586c31ada0a1202ac14b049e0b2c27340539e1a14d40c5404f97ce00045f28be3002500be3a985a080270fdc5f082cb04ca13ea008c2cb17c100060008be4801b40140b1400180022f8415f4001800200bc0098639015e1ec45ac892b001a32cc5a189e90cae024413c81b317c20b2416689e900f21c7412785f5159a2b7c1df8403036e1682001c9e91e563cb406c85f9123e23bc16a83a104b206ba000c003001a00745f08237036200047c882c5013d000678b801d1cf238dc6f6821f043a02bc00680110ae61ae47818637060a07bc72080130396393c72b8a1517ce0c2c5f082c9005e1824511863b073e32cc1488adf051e22e44f480790d8218bc04490051faa3f9c0278003001a02bc50a8be706163c5c6f6821f003a093c71b821d1cf2004418285730d7207bc5f082c9002600bc511839f051e22e44638cb305222b7c11b81b10c1218ec6b689e91c82072c7278e57083224ac5ac90051e0618dc7ea8fe71ece0b142b68625045a16642c7823300a62cac2bc83010d8218bc78580891e3e131c06384d901f208c407183db1ffa19541248537010a1acc02c862d0c2635f4000808103ee02ea029cbe70296093c0578b430b022de42018047077e1e2c102404f9ea2014a024c507103e15ea017c01d17c22f6c1658003005e3e441628749073900be057800d196628545f3830b003a2f841649005002638dc00881cb08323c5c73c8ded043e08742b986b91e0618dc18281ef1faa3f9c7b3863f1c9e3c0c71b848f0091004e00e80af001a28545f38be10592401478b8e790006093c71b8ded043e087400885730d723c0c31b830503de0c2c7ea8fe7144628846598f6717c63d4c003831f005e24f44a282fb1f220e7c0d88013051e04e44ba82c51efa15b42638625045a031c2cc858f0466136407c823101c60f6c7fe8655049214dc02786f8802702bc0068cb3142a3f9c7ea8be70616007473c8e371bda087c10e80110ae61ae47818be10592) (q (ReplayFast.packedGroup 6 0x7c401886cf176204fa0c8cbe31ea210640c78d7f0df601543428be51faa0c2c06384d901d20a0407180f10caa092429b8e37024901be7ea8be503963d4c38e8781084e1e847b38dff1bda087c3b08273084a12cc03781891f220a7c05f81911cf22ec42b0850283232f9c1858fe7084a1ae40f78685018e1364074828101c603c432a82490a6e17ac71b8096831f2f8c20c892b1ea200046f6821f0ec237fc00d8e4f1ece2f843a88f031fce2f9c5f28fd5061605fc73c86b903de1a1406384d901d20a0407180f10caa092429b808502d338dc28c413f8b12048203bc64d00ed007e5f0803d003e115208dc7470b29044e0008f031e2e37b410f87611bfe006c2128d7d0df60a1c31b8be10ea201547b38e79028e162402180c709b203a414080e301e21954124853702d202f2018cf031e2e37b410f87611bfe006c2128d7f0df60a1c31b8be10ea201547278f671cf2044c0a38e370062162403b41139e063c5c6f6821f0ec237fc00d84251afe1bec143863717c21d4402a8e4f1ece39e40a38e370b12010c32780c7017a136403d8112820700046f6821f0ec237fc00d8e4f1ece2f843a883bb1e062f9c78b871d084a238c5d78acd0e1e2f947ea84d701d62f6c6bf824d0df60a1c02a818d17c63d445ac84190d0a35b409f82930b1203ec14c8115054a3dbc351811b0af639e43d48211109e040a0c6c4d717c2001c1628393031503ae5d7871d11c62b3456f8219144628844ed893d0c1217dc03c81ff031214e44e580eb033e1ec4311418b80222f841dd8bdb04a2047410b81a500be1eac3144189975e1c744718acd15be08645118a2107de276c49e81a30c1217dc03c81ff035e14e418389cb0ca226245b7819e82ff1ea45d8850308120a8a083cb810f42196c083417b9bfe37b437d821f084a068471b850c82f32f6c1268d7f1c6e0f52081cbe517c6071c4cb863d076a099c19a810282ef0bec2d64175927a1e920b9c6090a72109c2ee887b0bc501ee29b807b016d05a67278dff1afa1bec71b864e82cb04cc0a883b082c700fc2a587390b4e09e421b836d0c2e1b2a0afc537049204565f38fe706160452039c6f900e504862e980fd016e048203ac075077d056e25381a8829735b41494061844601840ef41479c9e37fc6f6812d0df617420a2c083019504fe5ed8d7f049a124209cc04b075904de36c85c480db01b423940fb9ea213e42c48f5117c614dc07d827b05ad04d62c4807381fa1a8c03981208263193c05e410781ce038406e8873020d043643980a482171c7408640bd8ba6042c05e412f90c20c4208dc6a30216046a096c4af1bfe37b421286fb0d3d04666f6821f0bd618bc08c851882571ec44a28b4082533c5c2e885890041049621280e58a323c5c32785e70c6e17ac37c84b50d9d015618e8425050d010e78b86ff0181008602a86a30042039402140399e0600e2042c6b9010900be7b7802e810b17ac042805a801709cc00540f981f209ca04bc50d012d045e08b8be4816f14dc0398419016d00be7a8802e81833c5c0608f030b11032678b86a501910226044847080ef1a4c03b4121818e092408a4039884a00e206fc0c309f21094131407581be01d208dc22908e5045e07a8fd4822b19540978116805f0454070802e80ab3c5c02a411781d203c40ad41159ea22f8c3078703005f3c5c01740f5825a0854074828101ea038a089c24901d219540788224821f28545d28b77168d03d607880f506163f942bb410d87a2318c12e410b804203943ad40ef8b662cd459d88e11591034e12a886d0a15032678180bc816f3d4c35140778ba602dc03982490caa03c40648f6f018e1364069828101de3fe403b8576821319547b780f10c1e034c2bb82811ff203ba083c4ab035e1bac404410181a603bc14040fd9ece032207cc4af0f220baa07acfff01f903c67fe80fc81df401421040e9a00a03e2069d00507bd034638281288193130c09440c3863e04a2060c4c3098d02fe3548174817b125c33840bb892e3d7205bc6b31eb902c60898be6801f003c0604033874e2f6c6bf824d006502be1658be080f327b403c409b95be026a054c2c517c1028614d81ee80ff01fc124409f92ee25e4482408f93d222e4166812080733c5c1f083290071005e5ac87a1002d022616487a117020dcc2068943128a075c1fd84b9087a185c12540879762115a042c64b0c5d01fe363853680ef183c39f807680fb16cc206407b81b2109a03bc4e50d1101ce13e812a80e327ac1e985ac80df27a44a181da80b337fc02c406d884a0fa202dcf170d7218dc2f586f90c5e17cc19540599bda10943ca40558b923d6a029c3af1afd014638e8780809f147c17c40399e0609d201ac13517b500be30787350bfe1a9c270401d847a1d8200bcb81002d006e13985b6802f24ac5a14001803a093c000823502ca08b45f0819c8027031c001d0050a6e09247f38be717ca3f5418581a68003000415f8be08003007405780010006004c0458a2516b22df449586590ab606f4127822302e605dc00b835f174a1c743bd80730b4a1b7c3d687b1073e0f1c5f08051010e16fc01a802f118a24ac5be8b59016e27a413583490b5a14fc4ac83f90db2006a017c38b003a06f41278223033203a200dc81d0761005e1db82b1004a0d2c00d4013859a004c0008a250a66) (ReplayFast.packedGroup 6 0x37b410f87611bfe006c727800501163e445be8a1505d223147b3871d084a009c1668005142a00040458be100520a7416480250ab63d4c3a88f031bda087c3b08dff0036393c7c88f671e2e1c742d5830f0b2a2f6c6bf8be51faa135c73c811d0d02005437d812d028e004435c80851c6e015406f8589034a04a4063807b00c6017c7b7824905e6084c08b402797c63d44221841916b224ac36f8e790256043c11f86b90db60e7c0f78d7f0b5a1a1437d812d028e38dc2f5864f0a6e09241548be113b23d447278f67059211947818be51faa0eac09480f50c9a00ba012cbe1000e0edc5be8a1505d2231438e87a90f621b6c1cf80ed05162f6c59884d704a20474340801517ca01c4008804b034a009402f82f30932009c3d34029800e0b2416680218e3a28542d5830f0b2a2f6c5f284d7048a047434080150b0600440c5823909f606941eb83cd00be1d52002c00117ce00c40198be117ce0004018804900ee2f8c0dd82cd125615745ac8021009e0bf412883bb016a103c0a481bf0b9e011c04a806700de001445c8091035a0ae414789eb004e00a401580690c1615ac0a2818480df05242e782cd17ca09442ec85950baa16d438e85e30ab2180428b811f10720ee415b8504809f00c401082cd00022f9c03b8be30e3a2f6c18c89e90c1206ec5ac818109fa2f8405a840f0c2e0592024cbe1059100e614c8f6f054a0032018c00100722f84018875100de2f6c7818f171bfe37b410f876104e60084280841d1afe05ec388863703963d4c1c382c505960b345f38be506163f545f18fe7084a094408e819d0e92038c2d081271762165404381b5065628846b685e10df205e47c8813480730b245f040319ece00840008f171bda087c3b08dff1c9e006c0188b591256106401c8f51009e2f84781875100ea2f6c6bf824d0bb21bec2a786231c6e01540928b790d0a14dc0748f9101363f5414c800d1ada0a941018f6f0b121a8c03680491cc903a67b38031083200040278be11c9e37b410f87611bfe006c78180391ea201d471b8d7f0df6049429b875100aa1a1412482a9001901d60278039000203ac7c8818e809f0b245f04039806224ac5ac802117ce1c740278be100722f6c2ec8251023a16042a78b7901c60b34165819d058a1684187874902922f9456f86d303ce1b3430b85d50c2201d4072c53b0da9038e265884f044d00367f38be717ca3f54185800c8073013c018841911d200e2027cbe1059100c61668be3076e00845f380010e3a00c41878be109ae001c008804f0bc61e24290825508aa0674162818102fa088c0c38bdb1762047438786cc809f109c5f380010e3a00c45f2830b17c21d441878adf1faa3c0c7a98ded043e1d846ff801b1c9e3d9c0108fe71e2e109471b851900722f6c6bf85d90df6039402a84c90a6e0a6426c80e90502038c078865504920a947c88f6f175e24f410c81290c4628845118e790bc2017431a85070d4635b40bc858880732f9c0008be506162f847ea80211fce03ac08d8f91033a1a04089403197c20b22010c02100622f9c000803397021c743c0807717c624ac15d81930d8a27ac04a87f50ff2013a010c2cd17ce12b4018803300021c7403b8be317ca0c2c7ea841912563d447818be11afe3d9c7f3830f15b22b7c01080010e3a12b41878adf006200cc5ed8be700ee2f8c5f2830b1faa37b410f87611bfe006c00584251afe1bec143829b03de3d9c20c8f510d0a24ac7818be1049a393c7f38f1713b6086459684690b5a35b446382931c6e050c2c480fb06561a8c14c8f6f09b20a9432a80f102023fe42bb814109c21a4c01c83e91cf2398c73285e900ba01d428940219f2200842ca8b2d0206025436282bb0e56178a081cbe117b609440df80b4804337b410f87611bfe006c00584250df60a1c14d81ef0d0a031c26c8e4f025a3c5c73c8085028e38dc29b8589004209240844033859a2f9c00084ad00621c7403b8be317ca0c2c7ea84191ea200cc7c88be10ea23c0c03c86091ece37b410f87611bfe006c7278fe71e2e0c3c147811b0ad62b7c46388b91cf21b040a186b9065607bc31b86850df2031c29b84d90492195407881011ff215dc3078f6f0d4616240b4862e80ef0d045f240338c121c7447181890bee086417a8be5023e288c0ff83410eba056c5f1400d8caa0032018c001095a2f843a88f031fce2f9c6ff8ded043e1d84139871d084a3d9c018841d0f02072c2138f5317ca3f54185806f17b635fc12686fb017e00cc0e58be30e3a238c187818c80673e4403b8bb11ada00cc1c387110d0a031c08a82490a6e17ac71b83d480ef39e435c81ef0d0a031c26c80e90502038c0788655049214dc2f58e37012d00c67b38001095a2f843a88f031fce2f9c6f6821f0ec237fc727801b02063e440c884ad02063e440008ded043e1d846ff801b1c9e3d9c5f087511e063f9c5f38f170e3a109400382cd058a0c3c5f28fd509ae0c2c0188be7095a000438e82cd17ca0c2c1878adf15b2135c7ea8be102063e446f6821f0ec237fc00d8e4f1ece1d447818fe71e2e27a403c85f5011e05cc360811b1cf2044c35c811d03de18dc2d080251c6e017c28c82f30c5e11ec2c48059065601da018cbdb1afe062c08e86fb025a0f5c1e685a1004a0a1c02a805f1c6e18dc17984450c9e11ec23a85490656)))) (q (q (ReplayFast.packedGroup 6 0x2f8c05c400d800605c400080030e3a034c33482cd0e8a0c3a002c9e900020b3401a841308121c32001cbe1057e2f9400187a1000a0004375871d021a0af45ed80b1001a13541a0856716b22f8a006c00503920004001871d021a1e1423f845f02da182c19081eb1ece3c5c7818dff1bda109410f8761057a00a473c86b90c6e2f840f6831d1afe1bec71b80970b12174c06886eb0162181c05287f510ea04bc36c81cb17c63d4c0178007016e1a8c7b78fd5053200343d08249054a3e447bd8f7d175e07ec471899d07de1002006c00d009a0c5c166802113d60742001c001000a000c38e825d04aa0f4436c801303761dec12c867709ae03cc5f28be116fa285437680e701ba02c40b083f3150e102c16480ef02cd004e0008ded043e1d846ff801b084a0014001810b1afe1bec143800b05363c0c18e8be10e3a097412a83d10c162df40e4832103d63d9c5ed8a1505d2393c2f9808b1f220afc78b88c50c0e18dc3ce82fb17ca3f545d882471cf203dc0a38e3701aa16240e080c10ba6193406385370d26092405d8f6f0c1e03d4164400397c20afc5f38003002a01dc5f1841916b23d447b38be10ea20eec781855d03763f9c00286d900021e140e480e101ba1c7478b847f0ef6096433b8be51faa135c19280130e3a001400181bb0f0a11fc3bd8be7002a01dc5f18b5917c2157436c88e304322cec02580b480273e4405a8149008e079c0f584c10d0a031c26c803101ba03845f283251faa3c5c6f6821f0ec237fc00d878503921c7421280131ada088414f8289050e041431b86f90a6e092432a80f102023fe42bb860f1ede1a8c2c482630526014c73c403181de165c13487ce802b2f8416440138a76181c1d687670ef9000e5f082bf17c21d44781800308323d9c5ac80011bda087c3b08dff0036393c00285f30e3a109478b80151ea200c40098031002a3d44000871d000a2f843a88f03000610644958f671bda087c3b08dff0036393c0e48425175e238c4ed8219040e0fbc510829f0d3e015434280330f52011402e85e10c6a1a5a009cf9100722b7c7ea8013075e1ea45d8804500ba35fc37d828700aa18dc34280c7001a092429b86f900d6141a01cc0010e3a00143c2847f17c20eec4958b590db2037409b8259061e0104265884f10aa1dec088854b037a09b40ac854f0be21dfc1ad8b7905561232009cfd51cf21ae471b81ef02321a1400940339faa3c0c5f08e7900b638dc29b8129007100c65f082c8802b000438e80050f0a11fc5f083bb000624ac5ac8be70db2001c00a804909ae2b6456f82cd033a1dec1108031000600547ea8be700663e4400080051e2e2f843a88f0308323d9c6f6821f0ec237fc00d8e4f0be61ea473c86b91c6e0cb40f786370c5e010c2c480c7001a092429b8059017900c63118581009e0cec08e834b00622f6a027c5a100970f040a4871703cd012638e830f11d100ce5f083bb002a001c000871d000a1e1423f892b16b21b640e4809b175e238c4ed877307de135c008819d07260b143bd82210066000438e8be1077600143c286d9002a2ebc3b984d7000e11fc3bd82210cee238c5648a2107de276c04d892b01c21ea42d98b2b044614ec11d860701fe062c48d886502da05742b7887b12aa1c52019c62300622f6c0c582170e920eb430880e4806319a42fa891b0ed900565f082c88007000c5f082be80072f845f3802f00662f9402480110006135c000871d000a1e1423f8be3000e0edc36c81c909da092c00a833b066e0ac427d856d00be1dec1118221075e0e2c10b802b0c65005626b824b191213b45f18007076e001436c83fd05a612143a9819d0106028c2d084fb0ef6118c0a4805f03c6120c23b822f0e2e15442b181e68007000c4708aa111ce2a9403e400397c62f9c0178be500663e4402484d700222b7c56c80010e3a00143c2847f17c2001c3a88ded043e1d846ff801b1c9e1b642f981c9002a251c19b82b10ada052471b877b0a321c440f7838b00060ebc3d4876517b6160422540039faa11fc7818be11ece3d4c5f18be71cf2088c02d818b018601e43348865018e177400140158e3a00143c2847f17c6001c1db86d903920d2c0ce877b044200c400a88bf051e04e448740498e3a0c3c1664033805e1c74002878508fe2f8c5f08007076e1b640e48baf11c61dcc38784d7073200cc2768057033a0e4c319877b003e08842fb802a80671c740178be517c62ebc3b984d711c6086451080050f0a11fc5f08007002a00c43bd819c80632f8c1db86d90f0a072438e8677044210dc020808306260274065401597c6005438e80050f0a11fc00383b70db207240de87a90b6609143bd82230a76181c11083ad065e06540408057008e0c4c2b180a6805f2f84164402984e638dc2b9402797c20afa002c00517c20afa012cbe1057d005611c8382800b00540dd8005002a009c5f188c500021c7450a8b7d125600943c086f705ca166c0c98371025e2e6c5d286e5035d00961668be308862df450a88c50b5600940ba8bdb13d609440258be10d02094449583fd0a2a149c28e80b517ca017c0308099012a1a6437e86c4804f005400283b7067223a41a58025918a241430382e916fa05da00ac02517c20054008856c804b001401281cb17c60b3450a88c501562f8400382c9004100965f0819d0002) (ReplayFast.packedGroup 5 0x2cc00640139e2e37fc6f686fb01f212bc21280bf050e18dc5f38be506163f5438e8fe70ee63e4400980d90242052c2c440138ee63e446ff8ded0df603e42578425017e0a1c0068d6d0525003678b863717ce2f941858fd51ea63f9c2f58589018601cc063801900fe0452002cbe7000a2f8c004c0090b0e2f92004c00317c2001c38e82350776168c2d486090d6a0b34387856b06ee0312002c003000a39e42d4871d0e8e2f8420f4005800a3c0c5f38be50616009c06c80dd000237b410f87611bfe01447ea829f001100165f082bf1e06000c2cf8be10ea200046f6821f0ec237fc002810700361ae418e8be717ca0c2c2128f531fce168c2d48f170c6e3f5414f82630bd6162407e800b1f2201cc0638019022a1b1c379400b80060e72002cbe1057e000c2cf800100f22f9438e8be317c22f9c2d4860913d214e400287a1170221cc32d8089096613fc512800b11ce0bec2a7898903062d4c3b7400b80021c7433480030b52168c4f4860917c2001c1dd8acd0bea13f426b87410e7a007c0e3839b0816053a002c001000616a42d1859f1faa109c5f28dff1bda087c3b0800b1ea63c0c5f08e4f0036001435c8f9101423d9c34280c7022a092429b80851c6e1462004cf17000237fc1398425017e1ae431b800b01423d4c7f380030b46167c2d48263000a16247c88072800b000c2d1859f000203aa001c025000600140048343068a05bc19c8be30002003411a80150599002600088e9001a000c11a80050042004c5f18009002b1cc40dd86e7045e2f6c12a8609004627a41478355006e00d409988bf02a22104418856102aa2d643ec4009800605ac002800917c1004e5f08001001a23a41db834b0052000c11a8005002611ac00a840680271cc45ed801300460a3c209867f0e1a19ec0ab82fe8053000c11a816b01722f82010c8e9000200343988005000608d409e86e7000605ac0028be1016900561fe80db0aa900360028003037623a400086e117b6034c38e81710e0e15c45ed860913d213f432881530d890016010800d00062ec43988be10d6a00fc1dd8235039600545f18be5015e0a3405482cd000a115438580cf00760abc3158be680432f84001803f001a08d40e58be3015202bc38d8bdb04ee041c047808d019900565f082c8800b1cc45ed886d000900360068be10339004e5ed886d006900365f08be5000608d40068bdb0b0600b4009803f07762ec411a81b3023a024c5f18b5912560b8c36a85650a76239c3038065013e0d1c13380c4802702a4368400d97c2000438e86090006034c3bb814d046a0eec0068bb10dae0014214825101ae05ac0ef856505c6)) (q (ReplayFast.packedGroup 4 0x1bec143863717ce2f941858fd51c9e10647f385890086048406385fb0bfa04540f882491c6e14dc0648d6d07d1001e00080030b52167c7ea8be5000a24ac6ff8ded043e10940d0801700362f843a88f0302fe002c73c8f91053e1ae413180551ece3c0c78b85890c6e001400185a90b3e005c72784190b46010c0638115049238dc0988536800b00145f082be800b00145ed8be3000e2f9c5f280a9015e003608e8122800f00145ed8f670002000c2d485a30b3e2f8400380511bfe35fc07c84af084a37b437d80bf049a1d44781839d1f2238dc2868387083a03e437d80bf1e061434388800d1ada0f52003cf6717c600145ed811d1e0600046bf84af1bfe37b437d80f9084a02fc001859f17c21d4402a8e4f0b52168c7ea8be5000e09347a98be70026135c00884fb1c6e005406e812501860e741c882c5033a16847c8818b0276031c056815e802b3c0c00080051afe12bc6ff8ded0df63c5c07c8425017e000c2cf8be10ea201547a98015007a1b1c34281f91c9e04b45ed82870b52168c7ea8be5049a38dc32786cf0bd6162429b8299022a0a947b78d6d00d9005600080030b52168c2cf8be31e0600146bf8bdb049a12bc6ff8ded0df603e421280bf17c21d4402a801309ae393c0968287000e0eec1668455073a0e442908f910056) (q (ReplayFast.packedGroup 3 0xeec0028b590ea23c0c6ff892b0016001400185a90b3e24ac20c8f67000e2f9c00085a317ca3f545f08e4f0ea23c0c6ff800902fe3d4473c801d00361ae418e8685073a3e440638115049214dc0428e370a31002e5ed8d7f04a212bc00d839d1f22002c7a8800d1cf21ea442786d30b02058c049800f0245003620c8f671faa2f9472786b9063a1a140638115049214dc0428e370a31002e05480110019001e5f082bf1e0600046ff8ded043e10940d08005000616a42cf801700362f843a880071afe1bec02a8bdb049a168c2cc858f1ece002c001839c80173e440058d6d0525002e78b80171bda087c21281a10036) (ReplayFast.packedGroup 1 0x5ee8bd90006167c0008a150b4616a41af894505d203b2000cbe1057e0014001859f0396001c5f38001000616a42d1859f17ca02a45f086b5046a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x84810008090000000a0001000000000000000084008000890000004000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x84810008090000000a0001000000000000000084008000890000004000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x84810008090000000a0001000000000000000084008000890000004000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [26, 52, 55, 59, 75, 86, 91, 156, 173, 175, 204, 207, 215, 228, 235, 238, 243] 0x84810008090000000a0001000000000000000084008000890000004000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j8.mp hpred)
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
  · change Q7.OrbitH7.ext p d 27 ≠ false
    have hv : Q7.OrbitH7.ext p d 27 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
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
  · change Q7.OrbitH7.ext p d 37 ≠ false
    have hv : Q7.OrbitH7.ext p d 37 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 36) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j16.mpr trivial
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 117 ≠ false
    have hv : Q7.OrbitH7.ext p d 117 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 119 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 54) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 54 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j14.mp hpred)
  · change Q7.OrbitH7.ext p d 121 ≠ false
    have hv : Q7.OrbitH7.ext p d 121 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]

import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x19543004329851606a450486270c010c961948325050105de0bb8a06876f1fd455c87f8875721841d543b585ba0b7c13e43b3847e210c1d5c86505090ea63128600874f281c3568aa10d4d0e9650484a500e6070a1d1c7ad11d222da1d0c2db05b209f211fca0b107e08fc42142a5854a0aac140437f9d463aca178c2f119c90df61788ce286f70bc4670437985e2337a1b4c2f119b90af615e8bf886c70af45fb4361857a2fd21acc2bd17e50d5e15e8bf085830b045f5435185822fa21a7c2c117cd0d361608be486970b045f142cd859a2f321a4c2cd17950d1e1668bc8868b0b345e3433d859a2f12189c00b17790c461798b6a861f0bcc5b4430d85e62d9a185c2f316c90c2606a8b4885db0bb459c430785da2cda177c2ef16550bd61778b2885932c6c17a82c916190c1617a8b0881e7280407940db93fa036a023ca01008d0c0e4cc855f0e1d0c063e088d685ff206c1b7834285f70b5413e42f999ee1f0c67c42f199b2000466d417582ea281a173c93f11c10b965a08561168501de2b8807714110b365e0828b17850b065ef8be101e318ac50380f10c5a282215fcbcf149a2f4208ecbfb17fa047215ecbed05362fba06ccbaf175a291c5c240b7816e2e62005c00b17522e6415d800b059e0bcc5d480d916b62dac5be800b05e603545d480d917562e445c98b8516f22da417c8b5885772dbc5228b7081b32e645a88a3916a5002e17d80d905e62db41678b5f05e22d3c1768b3f057e0af416082cd05ca0aec0058eb11d5e2b3a005c00b15b90aee15d8aea85cb0b9457a42cd859a2c0a160c2c116250af615e8b22857f0b9c59840d985e60b3c06a82ed05de2e045c18b7116d62d6c5ae8b5316962ce459582ff05920afc5858b0d160e2bec06c8af885ff2c6c2e18b1685f70bcc16780d5172a2e5c5c282f716fa2dac5ae82f996922d0451a8b4285ef2e145b78a4116e10bd617a8af7050e2be217ac2bf15f50bce5b0829116c50b3e06a82f11699035617982f5059e0b2415f8b1d163e2c5c5858b0d160e2bec06a8af885eb0bbc59642f385da2cea178c2f105de0b9c59742f185da2cf2177cb2500062c9a176cb3305122cd2173c2bd059e2c8215ec2c1057a2c42160c2cd05822c02166c2e5059a2bca172c2e505ce3abc7568acc85cf002c56d42e585762ba2167c2bd05922c3a15ec2c1057a2bfa160c2cd05822bc2166c2cd059e3ab47558aca859f002c56c42cd85762b9a164c2bd057e2bf215ec2c1057a2bba160c2c105923aac7548ac88593002c56b42c185762b9215fc2bd15da0afc1608ea71d4a2b12160c00b15a50afe15d8ae0857b0af415f8ea91d4e2b1a15fc00b15a90af657182bb94022b7a005c9fd15a100260048a8300150ade0048a8100150ad60048a7f00150ace0048a7d00150abe0048a790015001e0048a61001500160028a29000d0a6e0028a27000d0a460028a25000d000e0028a23000d00060008a2100050a2e0008a1f00050a260008a1d00050a1e0008a1b00050a1650189ff14290a0650089fd142509fe4ff8a03142109f64fe8a01141d09ce4f7800a84e327a4005426f93aa002a136c9d3001509ae4e8800a84d32734005426792be002a132c95d0015098e4ad800a84af255c005424f92aa002a126c8970015092e449800a848f224400542458faa001a120c7d3000d08fe3e7800684731f3400342338f96001a118c7c9000d08be3e38006845b1f14003422b8f46000a114c7a10005089e3ce8002844b1e6c00142138f26002a105c78f001508263228006840f190c00341ff8c82001a0fec63f000d077e31e800683bb18ec00341b58c72001a0d7c637000d06ae31a8006831f18cc003418d8bfa000a0c5c5fb000505fe2fc800282d31614003414b8b06001a0a4c581000d051e2be8006828b15ec00341438af2001a0a0c577000d04fe2ba8006827715cc00341398a92000a09bc547000504d62a18002826314fc003412f8a7a001a096c53b000d04ae29c8006820f14dc00341058a6a001a081c533000d0406298800681ff14bc00340fd8a5a001a07dc509000503e6282800281ef140400140df89fe000a06cc4fd0005035627d8002819f001c27c80048193001c27b8004818f001c27a8004818b001c27980048187001c27880048183001c2778004817f000c27680008177000c27580008173000c27480008167000c27380008163000c2728000815f000c2718000815b134400440ab899e0022054c4c9001102962628008814712ec004409189720022046c4610011022622f8008810f116c004408586fa0022041c37900110206138800480ff09b4002407d84d6001203dc265000901e6131800480df08cc000406d84620002035c22d000101a6113800880cf08940044065820e0012031c10500090186080800480bf03fc002405d81f6001202dc0f90009016607b800480af03240004055818e0002029c0c5000101460618000809b0304000404b817e0002024c087000900ee03f800480730184000403780be0002017c05b000900ae02b8004804f0154002402580a60012011c051000900860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e0028019000d005600080170005004e00080150005004600080130005003e000801100050036000800f0005) (q (ReplayFast.packedGroup 6 0x3c4501862e8c7b000411a463b9086282a2a0c0030a8118e614580ca8c030a6c32345fd850e00a20bcc179140d118e159846289a70a2c30041c7838e28220e4c1c9141107160e28a088397072c5044347856e27b2186c00913e90bbe144854a85770024269408f868e023c5db8bad0bce2eba047c5fd061a2e6415d830d173217f404782ef17162dcc185857305ca0c1c17a8583060a2c145178b0685772e145c482bb05dd023e5b7808f16e118de4de84ee812b026404a827c8c6b1da42af85ac8c67281c072818102f918b661886b9186518ae1c6827c8c3b0024269461590e221e450c45838b062c62186c30d174115ee2bd8e768bff15ec73a45fd861a2e8a172c2e5168915ce2b98b548bf724d448e45f9941201d411081c28bef15742f945f58d4a281a2f9c73f0e1117c672989431ca90ab66a382ad1a9117be6418743190917b6504873d0e1a063c39a45eb9b32219c6cd45e98d8e067414280050501174665f821b1979172e6488c931906321463b8a5f18dd17264398a188b8b1cb450445c3868628fa2dcca2d050516ce50484ad00e2070a2d0c9290a6d1676505835482f705ec503459b9326263450c45859292137c48b450b90c6217c50c43f9895a070a193c43b0222100a191c6550cb209fa10dc21b0f122822189c20303e90c3e0d981b104f9067e204819f02a10c26503862909910bde333866904fd0bce143850a859f198c32e827e853f0a7c1a142cd8e1a2a7438442c1932e0afe3058704857b2824310873d0e6103561fc8a08816f0c9c1918a1680170afc2c282bd05820bb45ee82cd061e0c2400580d5059e0bcc5de8bad177e2dbc17b80b716e22ebc2cd8b42816f2d245ae80b716e22ebc2d98b52816f2dac5ac8b6916fe2e4405b8ba486130c245bc831301b22e32187c31301b20c3c5c88ba700162efa2c2c11d180d0afe60d8c190b0a0afc605458585da2f641a883630693047460242ed869216141868ba705da0c3c5c9458597760c345d08b9917722ebc5248bac861b0bb45c78b8d05ee0bbe1648b7485db0b241848b7a85930c342c2859d05da0bbc2c182c88b3b0b945a345858ae62d5a2c1cb150a562c5a003cccb000e33322c0cd05000a341a2bfcdd3111e37522bece490846392a2bdce73134e39c22bcce93056e3a52188ce9b00123a72187c30916fe0c442b982cf16b50c26187857905ca0c222bcc57316b1070e0e18a088aef265c30987048aeb039c0c0817a8ae72d4403b8b528ae32eb45d785f70be20a122b0cd411aaa355c6a38d491a7629bc699454d850a0a441404549932e260a2a3c2590469151630f86a88a73000429c45439012286229fc7f10ff6147c29d82851002286229ec7fb0fea08cc28f82848a771ffc29a4539847a08d229bc91d157a246225ec35f06aa12f42d643e99c4e0fa47144535900a0a12299c245047222da298c58b0a1e142a297c8190aaa152a296c5b70b5914663d688bd046609143f9451781e201dc39481c28a1313a4283c5890b1609fa1ddca0712920eec28387bd0a09141e26f87f08a0b0eec13f45038ab60a2440c8563082114064cc870689ff162426f422d846208b427d41dd835e063c383413182620a140ee81ff0e0d13f650386a7035604c414244fb941613dc560884489f322e455a88ba8297050c0a585d489ef20f450541ab940e13240d586a689eb0ae4158828083a7281c3c286230991073e50481cb038601c414081d3039e285a279c071050113c66418753190909c66cc8d9b065621ec50540f38ee609c41ef405d941207240e1805d01e513be4be8ac113050bee16882fa839b073450444ed8236104c0a844eb940e063c0ee86a489d3175c09f84e78bc20a12272c9951309138e1ae835f0b5d138607681c289bf1f6c3ee827e89bb0e7c1ce827c89b7265426b44d99416210c55a8844827f175c09f85d289af20fc50544d589060e2423c44d18be617d450c44cf91d6239c47288e9050a17b42f78a18899b389c4768e28899721dc43e828489931a8c50344c7843a04340fb44c59906076c64244c39cf212c473d44bf91de23d450c44bd8ab6282a25dcc37189912e62f185e508ad12de2dc85c50b5d1236313848c896b2a242ee44a9908e282a248ca090f0a15a41fa43ed87da285a247ca0702fa29440bb448d937a122e46d8ab911bd122632986090c01121e09d81450bb1121672e82b31cbd120630f828488fb29740fa4473842a0faa195cd990656366a235ce271c5223ec47e828488d329cc1a144679ad63602232cde1055e378a22ece7d08b91186169834288bf1cdc5044405880a3a1a22ec4051d09116e47388e514310ef632486250779115e4da89ab143111463c287810f1a0fac504444b8bb22a1c2ed4443937a188446b441f93be26d43c189f48837195c4f1891c8833223c20ac52907e10fd61fa8a08882316242a5440f8c1e0a12203ca07087605da1f1ce2707c638a2202ce81056a3a0a1fec62911ad0fe63c283f487ef235c11988de87df14a41f743f5937a18a439643f393ba27d21f8c5d3152a17521f7c7810b1a174a1f5c1a903e50f9e327892082fb05f450343e58292077c14243df8b522a542d343d7935a26dc50c43c79906074464243b38766282a1e1c2b5097d0f0650380ef086a05d21dec28b0c0e18021ddca070c4a1a8a1dcc28b0c0e) (ReplayFast.packedGroup 6 0x14d63a487510ea61d3429a8a188f2720241424791926e248c48f41c7838e293c0e4478f8c4219523c6c1810561197e0a88a4b02ad196e32f865b04fd045e08b827c8f1301dc03a85d28ecb1ea43d886468ec71fc43fa822f09f9097e31e854704be1fc23afc071038d1d660a081490bb11d5e2ad85df0b591d3e30882848e8f184438347378ece195c3b047359416157438481690c75117e2b2873f08be2a8c3284733894a12c44be473191d223ac142472f8726265c4bf41cd9412072c51d81cc8e5b195c49489208c570e2c3154729937a2822392c0770ad60c62391c23b0c791c8612e863c8e3f035c0aa470d81d218e237dc39b073209f237cc14d14a6053a37bc181030a0a02241c48308f11bd6018818502a5168632b85a08de726544bf46a38b2a0bba34fc7bb0c8d08a611488d68d3b369c6d4832b1b1a35bc6bc46999c56152a34bce031c391a567018e1686f337cc6e483788d27367c6d946919aea3622347cd4d1ac51a360038d368d17348c69b45819a4634f21b4c3690b011a266448c9c8d0f32246514683869631ca318cc5d18e517a662e8c7885730ae46264041808230a22e8cc0f1851160e0208c228aff303c611457d8afa38b43518e148afb15ec3518e188af715f42bd869f1be915f62bf8e048af715ec1bc869d1b9515ee2bc86991b6915e62a686971b4115361a686951b150d361a686931aed0d3618386911ac90c1e17c868f1a9d0be600385d11a71001e17c8307069a001c67742f985f23492183c4c1060e1a3465a44c189661a2c64f44b386ae1a24645435786961a1c63a434b86961a0c62f434b8572160c62742b9823a0d5c61c411d80820d2c6124041867a04746084029850e010401442b18572200c40682b10a99122635f81950bd1104640f8553051215ac2084377851612221b1c9c90c61013e1bb804e81eb12cc07a41a38982068a06ec4c101b90b26164836285eb0b245ce82f50afa2ed219ec2c9067a15e45cf4485890a15ea354c6a90af51ab624286ac8de31aa435646ef9c4a38e2376ce231c711bae7128e368dd3388c71b46e79bf63842372cdfb1c1d1b8e6df837c8dc3365c6d646df9b2a36b236ecd971b551b6e6ca8daa8db335ac6c146d79ada360236acd451ab11b4e6a28d5a8da30d8469742f199520bc2367ccab05e11b366408c948d9731fc64a46c99902325a35ccc5518d11ade62b8c6a8017002c62246b58016310a1b1cb9d06790b261b182c916ed0d8e5b98b8a86233a2c18843519d120c421a4ce891d1d023e0478c2c860b023c615400b811e002c61742ed860a304a047c6b506920d8c1a8808f05da2f6a35ac305182d1ac61828c1486233a3418844059cfe10122bdce6f0af51ab6736857a8bff39ac2ff46ab9cd217fa242ce4709091aa672284848ae7390c2b946a79c8215ca2a5ce3f0a951a9671e854a8d4738042bfc69f1be10df66e8837c86f7373c1bd44659b9a11942bf8dda88cb11946f4469f8d3a1a7c6e3857f1bad1a7e2328de48d3b36c434ccd9d0d2f361c34acd730d273584348cd4b0d1f34d42e8c2f91a410d8667a836086b333cc1ac434f99e20d3a2c0cced06990be600385d10b0233ac17c8cfa8b03160468445d19a263452178ccbb05e10d1665c8344861732dc185436999660c1a003c68d06d2001c65885d11981001e0038cce8d1b326c345cc870d1331c4343cc5b0d07312c2c1cc3506af30841a5c11d18190cf65d982f4823b15f408e835706962f4c5d8833c823b04745ff457d973615e65b98b8685cb2c1c172437f960a0b92188c37f062215e474c431186223a821bfc37f0afa15e474b457d86223a7a242c4851cb615f47284485890a39922b9c5731cb215f47274573890a398a2a5c54b1cae15f4726454b890a39821bec37d0afe377a1bec4651bd90dee1bd857f1bb90dee2328dea86f30de42bf8dd886f311946f3436186c20de417c8d0286f3160468843619a2634721acc35906c20be468043618b02343a1accd131a350d3e1a7835905f233fa1acc5811a190d3e6898d18869b0d341a782f919f90d3e2c08d0a869b344c68b42f185e20d342e88cc8869b001c66b434586fa0d142e88cc6868b001c66a430b86f60c2c2e88cc48617001c669430786f20c1c2e88cc2860f001c6684305860a0d840478bd7069d0c1608e8c0285eb0bd41ac834d068a2f5217ac11d18010b96185857305ca0c1c17a83050b05150e30584d28a7f37141af452d8fb6141c26f82890aaa2064296854a8a631cec39f87410e7a14fc3db82850a3e1fd429d854282470c8c26f827f0a4a14c2065c28b024603a406545c99b32366c13885c88aa30a242a8854a8a8b281c3588544856f0adc4ec89ec8a8f00042a3438785160e1c06880ca8a5f0a2429746818512162429744d1850e14c2267c8e511ce13442674235800208f41c28234855f0abc438889c87e70a2c09080eb0195002600483f28cf7223c23046778512104220fc009083d0b9e12e825f05cd0ea614583a88ceb0c7c51b83188ce716ac54685b087c307d452b81f882130a6c1f080e70302035c08445878aba0a443a788790b0d19be3c5800912a222344fa46598d4e281a32ac7351411194e3988a088ca31ccc504464b8d52281a324c6ab140d191e00087a48c8b0acc4b04643856a275a320c2910b0d18fe4208a0a8c5f))) (q (q (ReplayFast.packedGroup 6 0x34c382899693e3185c0a9476b8ece1dac0a849ef9a66354c68f868a90d7024c43546b3940e1df435949ed986230cc0ca819d0501139e2ef84e680bf053c02f815093d7175c54885da858b0b1412e872293d3020414049e78436085c2ec41798b1e16b2073ca0701ce06040bc49e585360a124f0c7c70509256e50589990f5d18fe50584a90c7d1f262f88e210dde256c3e448698be214fc6f78d571ad2354443442ed86fe307c5038c0b107e0bb46138c3a8f9f17c429f8def0f9d277e2f887c88d5317c435446e38a7e1b8a1bccdef0a7e0de234cc5f10d311a962f886a48af70dfc6f7853f05ca1f642bd8e1c88cb14fc23246b186fe1ac21b4c7d906d1001e1bf87d905ca001c69e434f8fb20d3a259c37f05ca12cc65143598fb20d62368c7d90da10c161bf830493b70dfc176404185ca0dfc020408f86fe023a1a6c2e50fb20dfc1a68d8885f30dfc3ec82e505f11a36172837f0fb21a32341c37f05ca1a0a1abc37f05ca0d5a2a6c2e50fb20dfc2a6430785ca0dfc3ec83071ac5160e172837f0b0513061bf82e50981275e172837f0966327215cc37f05ca0ae208ec37f05ca047219ec37f05ca0cf206cc37f05ca03621a5c37f05ca0d2c63c46b980161ae235bc00b0d6d1bc62f886f0890b17c424246ad8be21ab22b9c5f10ae51a9e2f886a68dcf37bc37346e59bde1b921bdc53f06f50df629f8dc106f927566f78df693a737bc6fc49d18b22164c13f49cf81da18e24c9c27d05f6097418a41258ed2264a015c14f00560552090c121024a09f24e6c0ef0395272e04e809f0c5527262c5866305e5266e20e814f006600d41ef45118a1e1444206899a9387172c62c8c609373248c4938a18935b031428e84e893531d443a68284934f0dac1a1499f850a1cc43db88dc9337046c0a749938f0219843b0499191020d1a4c7c817103209fa4c6c9bd131326544c0407d865e01f4140497b9a8e0ac46a449798a5225343f8432f865e0cdc50b497593c60f824b9ca09137a18a432a45e7975e179c5d6496f96de163c5b84845941635c4195884492d7282425680ef0389259e398848a92c31cc445d48bf84fe1eac45f46b58d6a09fa4afc12712bb08540fd495b899a38ca154c7ad05090a9e15382a9142d2566503821512af03bc0bd4955806610740ac4311880a1aac22e831085931dfc16449518e7e159432946b5932a1eac45a400b86fe1ad40058c1d107d002e182800a86ff2f3c30b8bd085cb0dfc01a82e486233a44188408b8116087440f494f823625162198402928718b4605413992e2235a09bc139026e174a38fc1810e3d131e04584c6927301dc2b78318926f26f44c3486d90da237a499c26106d60c7a1dcc27f0c4e0ee2496c9bf130124ae3088707041222da492c5e1025616ba48cca8b0b55194650485650ca124362f185e51431242e2ef85650bb91ebe50587af0abe135a254ca8d095123f649f89bd0f6e238412287fa91f7090411c863e91f3226c545874691eb0a1428f84e891e7281c4a48529059e1d8a477c5df0aca176246cc4350805215e50489bd127e188442b88de913f15a433b482b937220aa44ec36b12921ffa3a3c73d0e8d226e39e86110e1522662f1876f0b611fe613f861b11ae242c3fc4897929214a43f8489584fe0b3c30c87f891071dd40fb810c83bf1c140ef870884b7096c31e436586ca220c50548938a3e21d2448c02d0bf92216097812b0b4d21d62b783f090e306bc2fa486d8466235a24ac495029711ec23c413b8276052a435c203023607da2e1c36b0b8521a66b387cf9afe36443e74867941226f43c7485b894611e23ebc2150fad215e10486548d671acc32c47a780ee070a2eace331c6a0f8c7098e1a828b1e9c323413b828a04ec2ea48558ad20b3a423c62d183e15fa422cd791b1a368a17ac70715321c22164c5690b89036616480d905e9210e6938d3a8c1b18343b883029083244c4bf483f98620624619483d9b320cec6cd4321895a098418a8a770641081e503861f11be081c324483b9c0e386a2aeca0b028e1574280483986920d42080ca07061218a4080483798621b1c61948358c8a2862265cd990996366a418c143027618ea0a3c169028e18ea415c945001111162228a06904f06940d3827c842308440fb481f840604340fb43dd98621afc61943db87ba0f6a40dcc830e9a3212080c1010c912056447851f076d1f3e370869d0dc636ec372837b0f9d201603b83148fcf1cec3f347ff911e14a43fa414b829618ea3c7ca090e7a1e3a3fec4d304fd1fe613f860309a51fbe14283ab0f6a21723f3c74114311f8e6c88da68fb3339c1248ce88faf049c0f947d5842e0faa3e9c27f0a4e19623e8c925125628623e7c6e91bf21f243e6ce0b0f97387c71947c98de21a9c20286ab069211741a843db87b6285a263c203098d19b639f828486c70d8c33647c78e7e19023e2cc6118ed1ee629089490fed194639f86508f63154c17741f983e629540fc47a9841206d432a47a58bba2a4c2eb47a38bbe159c2ec47a1881a0c9a213c42708051e7e38487050f3b17841f2479b8abe1dc42d44799941218a42b789c50b891e5e07888d68bf3282425680ef0bf11e5638281470e151e4e405880714311d4e2ef85590b59117e22f8a08897b0d742ef84bc84931ebc1248a0a8a6b14d43a687510f25) (ReplayFast.packedGroup 6 0xa0a594c5af0b5a292c01a8775029d2a6e1a98a9a93cb0cd443b89e489eb351c27a8d48964f35542b08d471a922bb4693880314522c961858c8d19412c8e6a38b2191f6352258fc06305012c7602a81c296371dd43838617029d2c6614a828294bf160452f4b138f7a2c4a55ec5f315792c5e505855f16212c5607683868617274c185436993a60da21a2c9d306891b3e4e986ce85e3274c17842f993a60be2346c9d30d190c1e4e98306962726f45534b119416266426b4b0f85860c5418c836d016d2c3630884e687db0fb40d28a0893cb27941404b0b961626a439e81cc96170a144d4873f03992c26128863c960f25241678920960b24fc48f405b8c56102c201405980b601640aa4b0393b227744864b019c260d8470f86ef13be13347194aff8abe181a57ec21503e500fe04c803f0bf92bee50487850c5215942e24af98f8609644bc4a3f929228fa01cc03700720c5201dc31f00760c52257c4a1095e260a57bc2fb0e4209f257ac9bd0c4e21b23e6c9991022260236bcd271a8215843698d690dae35f436d8d910dca369c3748a730f9a277a579c58d0ed21d82578c5ef192127de0fb847d13ed2bbe50385290f0206aa576cd47101a3522575cc8f18b218c2574c9d31c2617a46468ca10616349c69d8d511ace35e46c68da308ca0d8470f86ef0c621a241b4868b0d1e1a443498e091c3638d43538485080a20e422e85ff0d4a2b9e71784cc93eb26544fa45578aae1c121d9c3b31415287e10d81fa8767287c1d94ae58eea1c12550ca0b10c22a82571c12908e52b864cc898695bf189c2694add927e0fec48e4adb85ae25f256cca07042a049c1e04a85951e2a143ab49b380ea0dbc18a4653941226cc3a0865293a732bc3ba8cac811f274c0478a5b184d023e0478c3e94b730c46198c1f14b6307256bcd5f05ae357256ac9970e092b4e4cc855f0c2e1da4382493b8a4a09fa129c2530c79165e49d88090fe516562ca859704fd2b460c38183142d2b3e2aa82ee959b266417a460793321dc43034acb9816174461d8c3d107e30742bf4ac991a6384a563c093040611f2562ca07043614a432c447d88fa07da55fc35f0c7517de2fb8abd83be0a12204c409084d2ade50489bd0f1e19b432a4ab5940e0b3c2644ab3940e14a454a4ab193c60bdc3bf8aaf8b1a1d82556cda31b4a17ac6c2869087cf25241f34aa78c52250446b4aa5806a0bca550c7ad0c7d0c8e05983228c9b137c3264a9b86b6285a54cc98f14912a56503878506112a3e2ad85df0b5d0aa64ca873112c2283c30782a890eb0e541cb895289a3222443a43238646134252fcd51055a27ba4cec99512fd1b364ce86428d931b343648c83190a31ec6378a5f18d92a364cb88b48f2b265c3ca4a6b801e005417d825906d60c523c6cb9912de0362373c2d1134d1b8e30986170c221e340a9437d8dc61b9a1a7c37d0dcd0c2e185834e860b0c1461f49d3811e3102373c9d30dcd0d864e98e0c86b30d643ec83611a61299e1ac8d2c94cb0d64695437b9b7a0dea4a9c09d14cd1b061958a0b09961b1436085c8889325042248a06888b254c22248bf932a22fa51ac0c314c9286e0098a6a824b163409249479022286a029c9471469012e029804a92a3254450449ad818626b2441c76911052a2e3b48775023207da3ffc36b0ffd20561b58814950716343bc85e30bad207640e869e9503155c35143b9817e0ee2270c52309c123ee40184f5101a2792164c2c9141112a611c8a0b048212a447d4385870a0b4412e85388ba31ac42e84a7f84361dfc0fb4a7d858624ca267c45b099e1dbc2d64a7b8112285a53cc395072e09f2303c6070e0929de2af87710aed29ce6dd837a94e314a42644a6f940e25040d54a6d84fe0b3c3118a6294d71bec12d492d902226644964a699022286a533c09f04f929963988611116d298e30584d29393148c4e44a61901e1efc52449a3940e268c44b46778aaa19da4d1c7bb11e50d1e4d1834690b706a442d4a1b9332286a52bc3b904fd0e3e1c7839104f9294e28682f2949f09fc10d8217042a281c29182cf035614221dcc0b901620ee2372c6e30dc9293608e82b9097620fc60e49d59b4611964ea8db708c9071e0e38a08949716b454285ae934326841a34a498f56191a523cd4714de3522349c69306f1291629487f49443281c0938a209463199c48b415782ae28c40aa47b18cba250448e456d8ada1ec2180c93f0601290e08a811904f929064a08a3f859e245a51eca0918da17bc51ccc77191928de3298a910ca91f364e987cc8aeb15d45034a358f160022517c4c5078e285a2e5c99712c1135664985cb18da31da163c2c7094a1352516c73111bd28ae4dd84e48c9b149c326850f05e5138632684d087db282425684e087d3389c71483e907d928a664189a91909289e101815083370ce41e14197832e066c50b4a259b4e38cc6dd8e1f06f6288e4e98e0a944310ec0ba4a1f8ab60a1250ec4e70bb5286e4df8986942b0c6c534831881a7034406988b6942703a40e14a118f86098446dc8e11542236a507c9951405154650588310aa128363b4855f0b5128164cc8986940722dc54d88bc940326f44c349ff90fa1cc44fec003066a0a024fdc9990e0927e60d7864a8e531efc32340cb932e261a025c04b01961ca24fbc21b0ca927d64dd898693e7)) (q (ReplayFast.packedGroup 6 0x12540fa877503f2019c05682111536282421489bd0e0a281c454862911bd08460fa82050eea07e403380ad062608443e7803506ca0f7a163c3ff092a021449f8999086616dc042855f13320d6c49f840107f60ffc2c78211041a11c450382c71032205c4bb8971059e19c426f827f160e274c3e780ad03f61dd438288b0858f10041fd83ff0b6e163c049835b0abe0844163820d13322dac33c820d0abe266424b84928cf3261c24b855f13320fec20087cf153600d4159851509c62c0c30b84e70e961c1a219ca09137a10cc50384910c521e144368ab70a3a040455a8913102e24da219c5b708022ba421946718516189433c8952892f02b40fd83650eea2ddc3cf8b288927157c3e78a9b0fb200d41598b4309c61dcc25c4471841a10a421c8a9a886710a421c8a9a8813102421b8a9a8423125c0a540858b6e124c2af8477036206a45048b0108da06cc2388435140e10cc21883ff07f6100449f835d06b62bdc143802d112214ac1aa85f5010a206440b898f059e074a042c3650abe26645038b17010a0804108867103ee162410d867b112e04ec11288f28beb281c200893f122a0d0c5b2845103a610642b484de892710c421285b707fe10042fa81f903ea019c1698a9b0926052a2fac2d3086a281c294809f013a10c421283ff07f6100449f84a115ee052c0688387139e03c4504878514ee17d454d820103320552106c201041a07ea2eace1f0ba916fe2df84e70b8229ba5c5cb8b04fd2e8e30b815497231fdc54487fa960310d4219809b12c6254a574c201041e07ea33cc8d70f8618f2042c283010a19e43e74ae790060a1256bc2930a8e0c3a553c201041e07da33cc3db077e269426c861703361d0c383421184020842338c20103ee086c03481510f3619e43388b5a852700b42fe8293050529ee34982e5149b0cac6b7496f8f86237455182e68d571cfc39e87e710020a122eace0912de17542b986ad0d56277e202845d1071258e1ff863d0f86163c49f8a070f0a14a44858721156618a448a85f50fee2a9c46e824512c604c24e9c527154925be7098e1b15cd2556078848a90d31aac22e47d981122a6a3e7c283010a29ea28ac55f011a02245a183650eea05664aa815502b214543cd447b88f611fc50b45b78b1a157c3b4899913c60fec49f85b716860d745c782cd03be1c143e782d71032205c17b876103ca0d0c1b2828f058214b45c847cf8ed2157c4cc83650daf0d741f283548b6f157c3b4899913c60fec49f81df16860d745c786d70c0e1cdc3c085b7140e14bc21d84df17211b5e56983fb0802053c13b40398c7a00e413e468d989225bc5c28b990bce1a32261cad709861b5a2bcc4c316010dfe2618ad715d10de6624896f14990b9656b896f1892274c1bc87d905ca0dfc2bc8db28f93130c3e445f195ae130c434457d89861f3a2a5c4c313bd14fe56b8c4912de274c2f8837f1bde14fc3ec82e50afa152a2bdcad7189225bc4e9857a8d1f2b5c3474007989225bc4e98006896725bc62484b28db32b5c36c446795ae119a020c96f00810d3656b896f1892274c1a642f992de312417c468392de3124341435792de31241ab454d95ae31244b789d30a990c1e4b78ad718920c1a2c1c96f0b0513064b78c490981275e4b78c4913ad0ae64b78c49057104764b7811c81b325bc06c44bb989212ea1a5cc4912de0d2a35ccc490d71002e624800b18aa31aa202c4c308091176261845c97432b5c6b34b9f9892314a5cecc4918a12e6e56b8d68972f00d4342814e972b22bc26b4b4386ca0d745a1828297272454488876097232dcc2de85c1171a08bc1db4b8f8c6a0d925c6c5bd0b821fc25c5c62711ad2e2644485250fe12e1e29887b71512221c3fb88010fcd2e0e4e28b818f8223825bfc8850f712df611f8b5096f7148c55a4b7986ca2d0a1f2c23f07c90dce1b9809b06852dde30b89990e092dd630f88eb0f3119b639e866c805300b40144b738b1a139c31a836496e3034431c4099805a02640144b6f805a00fa5b6c1af0e0607f40c7879896d708fc1b24b699112225a5b3c61f035e23740fe870296cb0dbc23047a38b1a22243d188f4835f06bc10488dc96c71dd423e4b6198922b5c4b782f90d1e2d54183431189861ab41884b5f8c2e22da546c60b15192d762948763827e1d8a5adca070a52252432c46878d0e0c2a5acc99712fd2d5e068841d029d0196040806505010dd61ba82ba81c7282407781cc819b038c066863896ab291c69944c3898639e44e38e7a8987130c50446b79892314c35b44d598fa13525a9c9e31305196e32d87810ec11bfe3a181d914110f9637f86350b5204141f241138cca044c5034b518e0a0f943844b4f81a21c324e1ca0918de31ec4e14b4d910221fc25f4b418f6e2d025a4c4231691236e29488da9697288c70f4b49883a2d1e47488bc822f047c08b4b458d120da25a1c0350b512d0629387f6947723a4501431d863a28ec18f475f894a1d7a59fcc8303aa321251cc1d918b232146308a38967b085c04d81f891b7223c1b5894d0f6e236c12287f29677185c45b4b3985c20d0a59bc96f1732179c08e433d92de0cf259acc6318ee2baa599ca651a7d2cc613e8b2f80e60c5219ec5e706792cb64a0891a96571bec1f94abb8cce134a3ccc8dd1576237a013ca090f0a1e62011c0270046) (ReplayFast.packedGroup 6 0x157c04f80930b1e0ffc1fd8401127e099440b8819051618e44c7812302b61494552815284cb254c31e87c305ce235c5c88245036a139c594836484bf281c338898f092627243ba850d097a077c0de8b410509095e01a85ae83cf0a4429d4139810a204440b881905ae027c04e858f07fe0fec200843508622bdc503828b01a20b3c4c784df0926274c102820103c21f3c19f835307b60e1c24c83bf07a2024418f404b810a0b5c2af8999013e024c2c7806707fe0fec49f804b03ce078427789bd135626d450488270a8e1c8431e87c302722e4412b86170e0a1c1c3b9876f035e1e4c1418365006a24942d78a8f04ca0a1212bc09f0abe021440c88170096019c27789bd14120b5c1ff88270a8e08442c78093135626d449f863d0f86079c0f081391722094425883fb080214540a782570872282401581550e3e0a040c1815b00e207141db4257806a281c44c8b0715f2095c079825e84cb2004486425f910e2862108c607024504e62db8c9901361e34358808f0d6e2e7c62c8c650d920bc4042881105ae0ffc31e82510f861c8470985471a6626f450484b118de36146d788190abe26642f38b9901262e140338e67127e245426f8aff1a3e302c56586d106f22e7459a89c319423294185834514ce349c69f85611a761b4c5cd86d90422185c06b87070752134c0d78a07183e23144bd8429087220fc7148d5113ae2e841b48d7f0d16364434786e10d3a35ec5398d8d069e1ba41aa835306b635bc51782e50a9a369409c4211810a206426f891507f610041088aff02aa28242af899902b61bdc03881c50dfe1c1c3054211940e18942a1413988ca0d842ea404b810a205c40c855f1332024c2c7806707fe0fec200893f01c2012c070840107fe16dc042881710320b5c2af89990126163c03383fb127e18f43e184ef137a26ac4da8a090962084403385b70abe021440c840107fe027404f813901c213bc4de8a0905ae18f43e1899907f624fc48a890709be097c4af87750581097e5038625136a26ac50385290b1e132432588dd04361df413281fb0eea2d0c4c884570f26221c3f9421197220a3450382cf160e225c12b888706ca097c30b82110e09097e1fd8401165216fc48688030ee62d0a025c9530516034431c898f09be03c429284ef0096281c55a82cf1392124c3258365020e0d543ba8b2916a208b45c642118ee606fe3b78a1881c3021440882d70abe16dc2c783ff07f610041938547140e254c06886390422086c3c281fb14121dd410080e10812126c29e40859332019c042855f013e0274049858f07fe24fc288897f1412244441381a505f606fc57b863d0f862e4412f86170e0e06bc1b28355124a051a12fc58f0126266404280671302144450481a5037e24fc4bf8911013e209c1ff82fb0c7a1f0c5c88251000212c442081e103ce0fec200825f0926125a0a3c23f028e0a1224bc4390852282424b8439085228242af89990a061a0403b81bd0ee21c7c01581550502060c0ad8a9b03ae071224bc27f15fe1c7c01581550502060c0ad8071038a0ede0eb8a9a837b077c5a182b1003a23ea042c9990b6e027c03383ff07f6100449f8511010a06f430b80d112a60edc48889d912260bec31e89810f862e44504855f133212c41468705140e1dd43b78af903f6221c562826708ad0ede033899912fd06f6033899913020d0404285b7127e10041fd83ff1332157c0338511141212c40de8911051a281c29489130126163c12f89530c7203c407084c9043607ec3ba81df140e14a41fd840116860ac41db849684bf281c29489131222157c4cc858f07fe0fec200893f04be125e1b2835516522dac2df428d9412083404f858f085210e410a895f169e1dd44a982fb059a077c31e87c317222a6c5a181db056203940e541bd80ce26644bf408580ce26642888a09037e034420085b7041a0ffc1fd855f013e163c0338497010a07ec3ba828d05f618e407081bc851b16dc200808503f61dd403383ff07f6251410684970abe024c2c7893f0a8e254c1b2863902f21d5c07880e10bc228b4258828c8a2326f44c041bf813e0ffc4a982fb0a8d06f6146849b08110216288891313b2019c1ff840107f6125c2af893f0682086c1b58945064e024c2c78547010a254c31c80f1037a06fc32483150f86235c46e826509710a361b58b4308120a94146833700e20c5a29ec36b16860a94146803a8a232664033897e892f26644dd89808927149428882f28423205c40c82d707fe0fec200893f064e151c5038953051618e44c780f116f504e61ea838715ed0216594836480cf10041fd83ff00ce084423b8ad70abe26640d48a09010a24fc33d84931032205c17f843311fa110c0d48a09137a11dc09c88df12a21f0c31e830f11f21cc4016853d101a0a0a249c55f133224fc49b891113ba27641aa853106ca140458b88b288e30b343ba89f70887189c0ee850704fe139c29289ea8867245426f832902fe150a108c08500ce06a450489bd0abe266423b81b107fe0fec200893f0b1e078404d809f12a6000431e85470f860b9c4b1844311ae189c108881909be048c5c8871f048a0ac42738283058d08461fd8401127e24dc44f8911122609fc0918b910a4a2a9438f8210858f00d4271421185620a0a033c2d3010a16dc1ff83fb080224fc16389990abe)))) (q (q (ReplayFast.packedGroup 6 0x38430b85e10bbe139c39885b71206249c49187d90972238446f84ef11b61f0c07884a50c7200e20ffca07134a157c200893f0c3e171c30881df121214043b484eb03fe2a1c32445b5940e00ac4d283ff080224fc1ea83d3079e18f413e81bd104e28244de88ef156506f65038529134a157c31c861713e614041d187750ed207ec10d81e709d2139c4478889100a1772026ca770b1e0ffc1fd8401127e236404d809d013e23ec0de87750ede1dcc38b804d127e10041fd802b0b1e0ffc46c809b11f606f43ba876f0ee61c5c04f843b134a157c0d488270c7a1f0c4d380670bc2177c27387310b6e1ffc470404d941226f42e6827d061e0a2c026898d09de053c4c78911122616d22e6c55f134a1d1c4de86e309ce000431e87c312de235c47e89eb0d8e110c2e6868080cf1f0c1fd893f00ce13bc173891113ba239c4ef8b9080cf26941fd893f136a26ac4ef8b91122a241c3ee8067131e182c2a188c509f1277e3c982c7858e0a0a4d3c8eb03ba237238bca77134a157c4af81fb1412086c0b089bd0e8e117c0aa86e3076e185c27386c70a3e14042ee88fd0e2d06f61fd8093087600ac4d2855f0b1e24fc0ef80e10bbe139c0de85b70f6e241c5c848fb87f6024c21d89a50abe163c49f876903be03842ef84e711f606f43db8b931721258e4d2855f024a1da448180e10b6e139a47ec88d110e116a47dc1df08760fec49f85df09ce17042de87b7037a1fca38bc71711bd23be48986630cba263c4c348a9890a17fc4ef4871907a1fe4140481d924e1ffe49184b88ff3366419a8d9a8fb320444fa479f8976250c1bc430d91160c32371c0c501920eda363c8ef11e91afe06288f48cf336646cd883d13fa132a32cc0c3018e0eda323c555113d13ae50386110c3e29bc325821b03fe13ac0fd46078eea07ea2eac21b04fe293c29183d08b8f030c063861112c116de3d68b468b6b1494552453d8f561ef432343b395420eca272c4b1094a1392299c7ab09ad145628e82848a13185c4ca87ad0a662d7c119c233172113ae3ba870289331afc3638284892f07fc4fc44938f562072204c0c9018e139c2ee8a8911dd0f6e3de82ce87a32a4c2ee43bf8a360bdc529827e876f1cc4470848b0f6e1884142430999063232146c4e70b59099e4e2830084cb098c2d780fd020e1962131c0ff025a196212fc4df13a50216594823f09cd019e488897e8057021401582d70686223c1b282ff102e206412f855f0b6e100449f835500ce281c29482cf04c61dd423e81f71412086c0e981ab0a12137c125426380ce281c042802b05ae0d741a18365102e20642af899907f624fc16084df0a0e1ffc3ab81bc849708b43f84067810a00ac16b835d0686223c1b2825f0abe266403385b707f6100449f82130eea1dcc3b8888308fa086c0b08a0902aa26f4415861709de1c1c4888530842720644cc893f0e0a0f7c01a828305821b8c4c784df0a4a1fd2098cb9104622122042c25f010a281c294899900ce2604420855f005616dc200893f0a2226d44d5897f141224444ec847d06aa1dd41668131005610042db806713321444504847d0eea0d7412f855f07f6098a098c24b0b16084c3be85c7112e1fd446787b70c96099c14681308427281c2948b5b09920eec10988cf110e09945c8424b805610042db806713321444504847d0eea25fc4ec8981135626d41ae825f0abe0fec125428d8c2a2afa132c267143102164cc808500ce157c015897f122214445048a5d11061c14132802b010a019c4cc83fb0a22282452e888306ba097c2af826284cb09942c582c1116609fc112864684cb00ac042806713320fec2888a0914ba220c4c089ab12fe27644ee835d04be157c125c93f168603842f185e116a21e4c1254263927e162428181bd01c2092c3cf425f93320214015806707f610041088a090dce0a4c413421180961442042c5b7005607e410d8067010a16242c5840103ea1dd44cc855f0e0a08444c782c08423157c4cc893f108208444bf8a07122214a4264817f04fe2924112c22506aa2c441b2425789d6079c3814085805610042db81f50eea26642af83fb010a0c4c033893f01c217842ef8b51037a095c40c835506ca08b4160825084af266449f824a84a3137c5c8424b8f6e25fc4888b9084231f5c2888a0883cf07fc43841e1911e1e2209cc2fb068503861b285ac810b16dc015840103ea2664025855f0eea1c141b5846906ca135c459404b85ae269a015c3ff07f624fc2c780931332157c04282d70272012c48889dd13b2244c4b480e10056027c049858f07fe0fec200893f064e151c5038953104e0d940688a0901aa2ca43c285b5061100ae015861701a2254c38287070c7a1dbc3e182e7172206bc131824504da139c50c879310fe095c141402b83c225a448989d913ba244440b881905ae157c4cc809f0b1e0ffc1fd8401127e124c4c7828b0ce2254c503863d0f86094417388d717221fe4131817f04221c14383871f00561dbc136828103ce2862070c0850272012c4b489d913ba244416b855f133216dc04d858f07fe100449f80e104be185c06889530e0a1c1c31e87750ede1f0c17381fb172206bc131826d0436286429d824b0eb1097e07080850272012c4b4891312220b5c2af89990b1e0ffc1fd893f04be03840428139009625a4489891105ae) (q (ReplayFast.packedGroup 6 0x2ebe08a8b1496630bec5984bad8cf21a4a5d5c09f05252cbe2448c3285b70b6c5974a1b8742286c13e4ba99aa22e825d3c99912fd2e962bf84ba97470b4c2e14b979b32366c43883390662065a5cac30b1a4d2aae48d8aab123d2e4e5b782fa95f334cc68f8d850d120da44f78ba11af21a746c68a731446387c71986a7090a101441c845d0bfe1a947178e1b1c0e11946d18af9112d22a65118e2f1c3e1a9471986a711512c862c085f0898734fc36984671a3e361469384c31a7636646cd85f110fa2c846a347cb8dca29cc3e54b219a7e1b4c2338d1f1b0a349c2618d3b107a2c842f8454b9b0a25ec33c8d550db62e6c3728d7d0dd236442a54b8d8976318a5bdc071038d2d8e5cc85e706952d6e45788ab09ad2d1e25d8630864b0b0c19284f2968736646cd883d13c92d061b7809b068510262b2840896730ce454d4b138d4a2c062ff845c95f3302c6cc8d9b107a1fe443e89ed0d061a241b484338d162c8c34742658a0a29bc418855504ca10ca57bc9b912392b5e4ca8b94955b34a469d49e590fa2792282ca07059e1412549c7db140e137c3128ab4951f18c45a24a879aa22e846bc4a5394d6254a526c457130d20c62ef88310bb928de0348156944b2c4c1674069815a02340348a9a852330c461989ed052212624fecc631479152e512854a93f3381c4facd8d13a913ce18f831b04aa13ca4f4cca10615278625d8c6318ed269e18f803b13d125be12c8314855700c415582828d072e145cc85e70d050c4653986e91446387c71986a7062124de6c884650dc21a74539834f0af1245612c863c920f01dc29748fb80760a92260cc0b1b462ab441e87f90d1e27b434584c106d1120624088de8f971ba451187cb0a95225e6bd8d8d155a29346d147b38c4e298a2cac59504fe149417947498e121c1c3ba8ba28c07180c30d8aba835b06b45a746ff933224da36bc9e31376281234fc68b0d1d19364018b908bef26644bf446988d22afa2f5c4df1711169e64186ff190904b609685a68a9b0b942a68d850bd61a4a2fac9ab130911c64de8b8a8887144c2f08672828b1ecc0a24433847e0a1220ac09b16c91006057864c847308e427b43fb8e922862117c4e70ce5084e55186e2820b157c07085a9020a17da108c0350f9d013660e869f140d00ae1ff83fb080224fc02689950056084416b8819102e0bfc0258343111e1054238804d00561004108804b082a0b5c1a1888f05fe0d9440b8819132a0ffc1fd893f12e2157c11788d90dc6110c1ae82130eea1dcc0fa8a7f13ee10cc4158530845f281c3cf85290f0a141c485822e88e3074c46c89bd09de1b8c48889dd13b2157c298847083a7223c50382cf0a521e1420c81d30aca137c4794415902e20644f1877f05ee2bca117ca0711e614a42fa4211805626340268b650421089608285ac84231004026802b132a08bc10882250abe11f43ba82cd0e2a1c7438d898108e619ec20a8a06844b26342af889f127e19ec36b8435140e1e14294879f07e2137c2b28897044a23ca36bc55f113e265449b89bd122227744ec86e30a7a14c42218a36842310041ff83fb127e0c9c4a28211140e11443148937137a21b4489855f02022adc5b18abc845f26544f18a00805701342008a09045e11f43ba88ef00561b5c40b85068daf00ac117804d0802282423e855f0eea23bc2c485070b16137c1128a9884970d942348b16805708bc0268401141211f42af8775059a00ac56a88ef158e24fc07088fb0dae0b5c40c898f06ca0d0c26f852506aa223c125879c8daf00ac0268a09045e100423e855f0eea2b541668ac70dae038247dc04b0daf26543ce87ad168e240c49389230972261a117c58d045e278c379893f1032205c17b835d06ca13bc36b802b06ba265448385b711f51b5e4908927124612e431a422f8b1a24544ca804d127e0d942af876905822b5416681df0dae012c59c898f111e14943f887f506ba08bc5b946d78ed2157c4ca86d692c7225c11784e8922b00ac483835d132a16dc47dc9950b8e2dca477c55f0581236e2af82bf934a0afa3ffc3ab13c11f5623987d507d611f4503821b0eea19ec29481df09d11e7e32e862314c51d1e016889102c6054a38bc88f06de1b1a34fc5830f3d149e29382f28c931eac34f45b58f561a7a275c57306210136026834083ff1dd44f9419f8aaa15ac35140678dfe0a02026c04d005626942af858f07fe24fc04d809d013e16d40ff819f104e18f43e189a700ce17842ef84e70e6216dc40e82e680cf0ffc49f802b134a01342c7809b013a027c2da81ff033e209c0d485470c7a024c2af80e10ede1dcc03341ff940e282406a89bd0f0a18a42b288ef020228b20cfc02b009a07fc2c7809b013a027c2da8093140e26942af83fb080213ac3ba876f0ee6067c3d685b7074623a45af89071206248c3058b971392263c4c384b908ae21fc594419f8056163c0268a07012607fc4b18401013e026c04e85b509d61dd40fd80ad04361dcc3b7820d14ee26942af893f09ce19244778529158a13a42ee888f111223f403b88e106ca1f0c2d78315006a126c0cf8a9a8c9300ac02681ff09ce163c503809312c6100404f809b013a16d4275877503f6086c3b9876f0abe0fec4da89ab0a5213a444388fd13720d9427c8617165113ae4d2855f0b1e0ffc200893f15aa) (ReplayFast.packedGroup 6 0x3740d181d50dfa000c08380db034205322bec5cb0fa9092e733835d0133282464c8d1f1816276c04786b7173e319436482f10da231bc5c2833d15962e746308c77138632941a28a651b5e266404c8d331a7e1b4c2be8a4706260dbc59e809b1682069c0d2835504960b445218b931ade1eb460e84c30afe0c2c1088ca086272e146058b990bce0de204cca091932347c60589db011e1adc5cf8c650d920bc43688b85067a2b2c5ce89c3194a0d14532855f055a0d5436a835f047e0c4c59e809b1682069c0d286e71486026417d43139412347c60589db011e2e7c6328c6f170a0cf45658b9d18c231dc4e18ca5068a29945cc85e703b20de4650863106160c4c6938d408fd723a43db88e08f63030c06381dd12cd09d668f8c9918de282459e878d15962e746308c7718162e642f3837915d632841858d271a76276c04786b7173e319436482f10da2270c652834514ca3504369856117361b643188daf099a37f44cc8e131c76108c2e382748e9f157c1698999127e0dac14c835508c20c7c55f858f10fa21cc43d88770e9e2efc4dc474f86be157c4cc85c709ce0a1427185ad124a041c3b78a1908b61912272c99912fe0d7462c8069141231bc0d48b3d17322e1468f8c990f1a2b2c5ce8c6118ee302c2f3837915d632841858d2713b6023c5cf8c65138632941a28a650ac22e6c35b86c905e21b446a086d30db21d3c69987eb127e157c0d48daf05a613946fe8c99133236141af8355047e2c4426c8d6f0f5635f46c886e10dca1ec44938923115a206c49189271a66157c4cc8c591b0a38ec3ee8905130e2b544d589b50ede28642e48807110e09344398da714e60dfc514851f0fe61f0c467831914c61ff403b85070a5d206e48b811315aa1dd43b781f50b1e157c16981a909ca26644c38ad50faa12e422b8775067e221c43981fb063601dc4f347b186aa157c1af8b110f56266411f81a9167a14dc08985cb15c61f5450387b10a0d172e2af899906aa0d7c11f85c709ce163c0bc8bbf16521dd43b9861703f615742e584f90436147c47e84e88fd734ec60585e706f218c46d784cd1bfa32644cc8d1f1c2638ec21185c704eb36141aa82751ade351c6be8d511b222e843708d790d3a1b946c68a730dd2288c70f8e330d4e1214202883908ba17fc3528e2f1c36381c23288971b461a3c33c868b06d22cfc344474f8abe0b4c272899906d60a6414a835508c20c5401d831d157e163c03b88770e9e108c15585cd058d1d3e58285c70fd61fb450e45cd8bc227920d6c10b035915f63188aeb0625152e3a784f88627347c6508b2706162e6c69386d9062512de08a8119178a290a062c0cf018a03244cf43139b0a36bc2be8ba114be0da43448c83190a206c0ea854b1ade0d52108cc6f191a2bac5e18a2883b331bc6058c8d15d6206c2b883788317320c64281d903aa0a92034c06913c61bfa0acc3611c3d0416447853081a31f9c443853080d3266428882d31682361449f855f0316227c034836506aa034426f891b16b503463138a6280d3266428886ff00d210742af82d31682227c4ec89dd127e044c4878a25140e034423a81b106ba056433d8531059a1d240b0888281a3157c37f89990a220b4c44f8069144a281c4878113127e034404e809f0b1e0e3c24a810482b3163c4a98bbf0b9904165748313083a0b4c5a0855f13320d7c1ad8355047e04143ba81fb043602b410a88670d8e0a4c10884b681a327644ee897506861dd444785310e1101a620e855f05a60dac5d1835506860d7c04e809f0b1e08fc1c78bd3020a125448a877512a6290c0fd80d100d205620c5c99911f226f428886ff1bfa1b8c2b8855f17321e3444f84e71636347c64c8c0b13b6023c5cf8c5918ca2b2c5ce8c6109aa32941a28a650abe227c2668daf0d6e1b2417886d10bde384c71d890f0a7a0b3c5038c1f148e20fc2f48c8d19420c2c69385611a822e6c36986d9031606a41ae8c6d170a0be45b080071aa622a20c5c2cf140e20fc60f81130abe32642f78d1f18b2302c71d8313170a0d5c344836914be2e846bf8d910dc21a743728a730dd2288c70f8e330d4e1214202883908ba17fc3528e2f1c36381c232889716c231b40c5821504fe141c0fd80df144d2c6e3d98ab309be043448d853d084609fc2838525154a0bcc286866d16362af2454cba11afe225c6c884650dc21a7470386e514e6386c37488a8944f1dd42d8481f812600cc40f8161144d201e6a388071a912f4e0d981b1061e0e3c5e24bd18eea1c125e7c38f0a712f361ee897a9797302c52f83690d1218c42f3837895cf351c6a48aed15cd2f261678bc78f7a25e25e2c3a112292f0e41b84ba94bf347c52f4bc18a3e27aa478c8f11219089611285a8977f157c2f1876f01c1062e0c5865d140e1c1410a8ba58eea07ea263c78d067a131c5c24a479816281c60f883f174927be5d08a4713dd0c4e0498312977b34ec5d44bbb9b32366c122c3310672285a05bc2c3016e0c7a0b8cc1f02e23072119c24504652ee608c811505f61c845214bb7994a0d125dacb1512a51cae395898097670dbc04d82fb068512d604f82fb1761116608c81151661113619d89e485271b1c27384b4809f30ec5ce404788462472011c93f013e0a4c01685fd0506008c0238089009e116422641d386d6074a5d8c72112a5))) (q (q (ReplayFast.packedGroup 6 0x15942ef8587037d09be1aa8d6f0a9a15ec34b883d0ff219e46fe86f7021210743a1874884d7132c34942658c4e150a128ca0715661e1429482cf152614f2119cd850cf225ec6d38d5114e62e845118d7913f21f22103c15113e22f4204bce090f9100a604b8028832f065c14041ed9a3e179c18341dd82162d3a0ecc5691501068e33687130e2221b20bfc9e30bed053622f878f050903d64cc81dd11be07f4104850081b72a4415e40ab93321442044c9f70eea1c22042c5ef18dd00be1ae802f13321da42af87090e0a16341af855f0ed20d541f2402f86ba00ba034c7b704662382017c02f06bd017606f891a80731edc326402f8abe26641aa8b1700d2282406d802f05aa0b441a08a4308fa1dd438288b2805f00e44cc898100ba157c1aa806901b6068c4ec89dd1cce24fc71d802f0226246c56b402f9412266420e855f029a34cc68f8c9918de31645c2833d15962e746308c7706aa08fc5a08b9903b232841858d271a76302c4ed808f0d6e2e7c63286c905e21b444e18ca5068a299469f86d3164e2e6c36c8d6f1afa36146c886e1162e36bc0428c6f18b22d045c2833d15962e746308c771732076468f8c0b13b6023c5cf8c651932270c652834514ca282413b802f0a7902166a382831aa200c401a8ba107be35e434e87751b1a29cc23e834f0af2163c23282c71b46139c14d887080bb157c4cc8355047e068c06d841d00d2282449f87db121e017416a82d10682290c23e87750e121c140ef873507be185c3ce8285010a022438285ad02fe13fa044c51f020e141c325828b0e8e0bea02ecd1f1816276c04786b7173e316463286c919320bc43688069170a0cf45658b9d138632941a28a651412266406d841d0abe05346998d3f0da631bc6308c77164e2e6c36c83551ade35f46c28d910dc208fc55f81a313b227742f380391cce36bc71d8b4117320764650830b1a4e34ec13580691412266406d841d0abe05346998d1f193231bc62c8b85067a2b2c5ce8c6118ee0d5411f8b4117320764650830b1a4e302c01c87db130226ac02e80691412266401c84b1130101764ed808f0d6e2e7c63286c905e21b444e18ca5068a299469f86d3164e2e6c36c8d6f1afa36146c886e1162e0d6c1a981a313b227742f38e671b5e38ec044827700ba00bc08681ed183a0d0c0558a2f17962e846bc869d116636345398ad5069e15e43b784650f263524260405d96821f743ed890f0abe26641aa8a09083a053449f8207021a0454503844f0a52115407a825114121a042c4807704ca086c28b805c84a3137c3128a62840f2d044878355162e24fc128855f13320d5458b80b90b1209bc10a81fb1166081a137ca070a521f743ed890f04ca086c5d2852c84a3137c45988ef07521dd4128426b9a8e0a0c6a88031006a2e841ef8d790d3a1dbc6c68a73069e15e423288971b461a3c6cc883d0ff221c42e4868b13ca27b414d880906d2147c2f0854113ae1b0460f402f993200bc2c7850708fa1dd4477402f9a66347c650830b1a4e34ec4d58c0b13b6023c35b8b9f18b2319436482f10da234fc3698b2717361b646be8d851b221b842af8daf083a2efc3c98d491aa222cc5d08ad51af21a743ba8d8d14e6017c32f834f0af200bc23288711b4509464ae8a06840f1dd456a414d86d60a6458c8355055600d4016835f157e0f7c3ba81e906860c742c7833b029907a616a82d10682209c52181f4834700e44cc897e8343320c29a8c8480730d741af8039111e01a41698b411412036c25281a906aa068c4b68999083a157c0d0893f047e0cfc0fc821b042a281c12585290faa13a40898206807301a41698a0901b612940d48355034625b44ec89dd133210742af81a1127e0d0c2c7809d013e0d7c55f8bbf071e08fc137810d022a07a45218a07007219c43e182e711ae09ac0da851709ce1a044ef825084df0b4c0d484a5013e02741c784790b1e157c4cc841d0f620ebc04241a386be036c0348a09094a06a41aa8999083a0b4c5a0855f034224fc0d1888f047e0cfc0fc821b042a281c294813b049623d45378257022609ba0d1c06914120b4c06d84a50abe06a41a1809d013e0d541c78b17029611e40d1426f8eea07d2125ca070a5216242c581d595262f241dd406783aa019a0d1c35515ae22cc1d7853715aa044c3ba8a3703f506861b5829916320d541a182ab063e00ec01a858f157e05362e684e281bb0d3c1bf40db80d2384c62c8e3b1bfa1334125835d09ca27744ec8069141212944cc874f0abe25b449f835f06aa08fc58884d901b6248c47f88a1115a122c2808ad50aba0774137876f050a286428f8887049a1fd206dc3550abe0d7c58887ab00d2266450481a9127e036c2c7858b0b12141c0fc860b043608542ae89610a3e141206dc069141213940d48b3d0abe26641aa835f047e171c27384cd1c2637f46d78d1f1816276c04786b7173e316463286c919320bc4368878d15962e744e18ca5068a29946378c6118ee2e145cc85e706f22bac650830b1a4e3504369856117361b646b78d7d1b0a364437086e50dd212944ee89d90e9e34cc13a82c701c2138c04482770afa1dd468f8c9918b21e345658b9d18c231dc5c28c0b1732179c1bc8aeb19420c2c6938d331a7618c42668dfd1c2624fc71d810d022a30742278af908a6320c64283c71452) (ReplayFast.packedGroup 6 0x281a0e8c4df03a1089e504862904cd07860d48b3c83a31f045b44171927e008c5ba89a50abe0d7c1aa8abf076605c4429884b109e21442f088d70896189428341bd941227142b787850c5217120b8ca61044e135c1af413b85da2e72099c36b0641038e5658b9c805f354c5d040238046278c011817f005d02de30b87068157085416681c503b6074450b402f805e008c05b84a10156038a098c8b11555038e2c687690abe2694250893f035202b4098858d0ed2157c4d286610cce1d6c50382cd03be294410a81c301c601dc3a88a8105ee137c3b284e7050a147c2ee4131922e1c1409287610c16281c10d84df14a21e9c33b40ab8ed2157c4d2889b0e0a182c05540b78ed2157c4d284a11412226c382860b015502b61698b4081570b4c3bf81d90b1a2bcc17b84df168229243b287c30e2e201414940999a4e2ef2043c1a7132500e60428c8c804700bc0558039070a008c2af8a5d034a209c4a98a8b03d222cc56a4023810e281c1ae802f015600e41c28087015600bc59e852900720e140de893f0046044c08a811912a60bec0fc83430436223c0d5855f13320d941aa823f049613a2011c0ab005e2cf42948039070a10742af8999127e2c544a981f908fa086c056877504ae008c13e82fb05120d0c447821b0a52157c4cc836506aa07a41ef823f02761eac14282cf020e2b12043c10d176a2bf201cc35d1bfa38ec62c802f0072399c05581310792302c4ed808f0d6e2e7c63286c919320bc468f86d1170a0cf45658b9d138632941a28a65037a34cc69f86d318de318463b8b2717361b646d7855f133236144c086f304e627640438a5d034e06945dc84b506ca11f41aa835b06a62afc0f4877504021cd411f8ad5059a077c14288a50ae2221471480991592234405b89d9127e14843dc87f3121e223c123834305f622440b984c90c96082c3628456816f281c60f8a47085a20fc21f8b35142e32840ed830b12d6349c03a8b9904ed021e60589db011e1adc5cf8c5918ca1b2464c82f11a3e1b445c2833d15962e744e18ca5068a29946998d3f0da631bc6308c77164e2e6c36c8daf1b0a2cf40f08c0b13b6023c35b8b9f18b231943648c9905e2347c3688b85067a2b2c5ce89c3194a0d145328d331a7e1b4c6378c6118ee2c9c5cd86d91b5e157c4cc8d85167a2e6418985e7166a32841858d271a7604cc68f8c9918de2e1419e8acb173a2cf41898b3519420c2c6938d3b0bce2e6460589db011e1adc5cf8c5918ca1b2417886d1138632941a28a651a7e1b4c6308c77164e2e6c36c8daf0abe361404380b704ee30740b8843f021a038c57481fb0eea0b340ed8a9a826704cc13b8c1d02e210fc08680e315d2059c0fc81fb0e92163c3ba820503b61f3c5bc41e197320c4c5038c1f0bce2cd441f8ca1172a09da099cdaf1b0a30c461983dd0d82065436d897b0dca35445d08d7f1b2208cc6b78354816f108404385291b5e12b46c28c3118660f7409e81330d8206640ca847d03f61b6c4bd858f043602b43728d51174235fc6c882331ade0f4c58781e1016d09de68f89d706d21a2c52f8ba11afe3644370869d0dca29cc51187c91c0e119444b868f16c2351c6a48c83190a200c29a426f940e307c41f8b6083d30d7c1aa8b16837b00bc055893f05420a7422082610abe0f241ea826f013a12d40f484ad013602742c78341096a2ee40d281bc84df0984256827706861b9c3ba8a5505aa2b54448861705d209f2128c4bd050907a65dc81a5162904c601c802f0156157c4cc893f0e5625fc4c088f9135e1c9c38e8501059a182c3ba8131095a098413b809b013e07a4137413184a2026c2c782930a5e1eb426f876504fe14942ee8b030b462004098425188fa043408a8119140e0bec5d9825106850c1e1188b9085d3209c4e7427786d611f43738458815700e40558a0884eb139c28385ae84df0984220836b06aa0c54503834300ee1e142c78b6b052509ae13088fa81171e3419e808b17090996189863115f109463c2841883ff19d418f8939111e0fc2082c4bb000a28e44f640918bce0c1a01cc02f007202441e984a105a626cc0d483d5079224fc0828113021a2ee45598a0705120e9416d85290436223c1258a930ec5041604881a907920b4c1e984a11366157c42d83d5127e0ba40df8105096a2c540ff41058abe06fc50382d313320d0c1b2823f111e0cfc2288473020907fe25a858f037906fe0d48473042a12d40fd81ff0c71041612587d481230f4c25082d3079206a442d842b087a0dac49982db096e02441068a9a81ab185c45d403986ba0b4c5a08d1f193231645c2833d15962e746308a3d19420c2c6938a090bde31b418986310d120da452f8ba11b0a302c4ed808f173e319463d8c91194a0d145328561173635fc6c8869d0d6e1b2417883591a821b4c36c86e10abe227c2f38b99005e0f14713893f1c76269401c82d314120f4c250844106d6281c18a86290f0a01dc4de85c4807334cc6d78a73069e094441f810d007224fc50482d307a612843c286ff13ba27644b980d50f3e01dc26f8105062900e660f81ed112e11941b086eb0dfe27744ec88f90072137c4878264807300e468f8c99181638241aa8d6f0a9a1a44576826a8073388471986a7090a101441c845d0bfe1a94717826f0abe351c6a48aed100e2b9c01c880b157a)) (q (ReplayFast.packedGroup 6 0x15f62be8a0880bb00ac02e457d925a2664420802285b723e416d44c39a6634ec2b08d410da614d46c28d1f09860cc46b785210656364436d869d0f951466086881e888b037c4c743f78cbe27c457242ed8eea157c3824101940e282431481010b8a111432a41d385da074c49f83f6845328243c28629045221542e24445828214621fbca09137a281c314878502020fdc55b42ed85da205c40c82cf140d0fd606084ca83a70bb4408881705ae20642228a0714122d043c281d307e915c63db88e28acf254c02544fd8f762da2176c4fd140e159c50480ad05d9159e27e892d1411146646f886d0f520a1227ec02b00450ba663682e914110fd61e983f5079e2012269c743096d13463e0888912f1021634380850319009e0158026866b1da41664197866a065a24ccda306f5124e4a9847281bb29cc06e447782362b1a230ca671a7d11266d2837a87e3157c3b481de87af15c400343d584fe182c45a43bb8a42019449b43b58bd200e21d2c7ab0e510e66336870e84cb1ba413243698c0a134a1a4c9bd04261dfc32c86c6864326ec5c0430b86920d42184c9f10e09084e10980c485b725ec0c084b684ef254c33d4263894a0b6a082c1050611089e131828483571aec35e8a1882df1da446d41139aaa13fa013c02700ba008c0d481b3036228242af811305da0c84503810d044e0e6437d8953050e22440b788830355089e01180270352282402e811305da281c0868321036211dc1b484b5037f1c841878287112209fc0b7888311dd06ae15f84df0c9209fa089c09b16c9009e08989e30abe269402e82271412008c01380ad1112044c49f81bf07320e0c1cd895303f2086c10a8a070a520fc42b58567134623fc487835509be14640d5860b04ee13f438287f30b3e213426c41bf844e157c02e8a090616294408681be8617008c02e8027015a089c504893f06aa10445038369059e157c444830b05a60e941da84b4874b281c294888903f20d0c10d84190ace21641d243b5851604544e78a4f0c0e27ca1d2c4fd0fe5089e01180ad0226278c4d2856f111225b447c82270f6a218442e42278abe15bc27387ff1112224c28f821b044e27aa013c11313c6009a0cfc10d12b9044e1ae893f0046044c1b487690abe281456a88ef059a27441d2819f05ed0e964db8995123a1d844938923115a082c1dd83d68227008c1b48947141206a4208855f127e0ed408982cf140e11cc10a858f03f61dd41d28791123e249c2af80e1177e17941eb8ae0876b157c48b891d074a249c4918ae10ede26dc1eb850b10fe13641aa43698fb6124a198cba9005e2bb43458a2916890bb6294878509a10ba662c85ef151d065e19d8331032d08466c98da6820b31bc5048211020a2baa16ecb2f18610a3e71388ed1c51096e6188499186507a61b5846081a7184430040278046009c4dd8988804f01742208a0700460ba401383c904b60b742208a0708922664069835503f206f42af81e90232045452183b505120d0c1b2888f09ae08fc3d582a1149d07a606983c907aa0d742af81f50eea0a3c1aa8441140e06f40f081f913320b74224841d08460c2c2e384e705da07a2147c36906ca0f7c01a8283051e0d0c1da863916ed0ba601189991376261a069c3c91332096c16e83d50882281c224809b012602744a98a43051618e41c381bd0abe163c30b83a306aa2efc4ee89d9082227cc174877501a607ec3d582ed0b7e293a16ec57d121e11042c38a06804f06a4013425b85ba096a2c3ca6108220b3a2bec9bb15c10f9650586fd07c9043e0878746877f164c05783be8af306c40088b2a8adb02cc05f8a9886b31b3c1ac42f185e20d622aec6cf0da10d2620283488a6b2e6c36c4521973635fa27fcb9b1af90c161828b9e811f023c5cf4345994e0d12278cc3d173913964e384b1141113064f18986896f0bd43a444b3901e16d2200c0b10801117e3af8a08864702bc191445d818e28d222cc215158911561c08111081a23621a3c773068d06b61c881ac88a7154c44f444f88462b72032c89710890126024806486d304645d54029823200a206acb1501aa273a119c23306d1099e3138266885722044d0442193ae0da21fdc10f16dd0f46286867286231b946d38310868f22041a343c78c221c121ddc50b10fe212216fc2df076a0e3c0d6405d80ba1b5c01143af96f20a0a01cc03916690ea645788ab0c7d0d8e43f89b886172694550418d89660c2a02ec05d004626ec3e6405d80ba0d720b8c7c10bd5017601189bb127e05c408683a9042a008c0d481fb0eea26942af84730b1e01743e08b6d06021fac47084e70b620ebc08680df031a1a6c33583630c5d0ebe1d28ad51146246a1d2c4110582137a02ec9c50ada0e94382879910da235c308860b11461efc273827f0b6203dc02e43a982e2008c1d7855f141224fc4d283a9043a220c382836506aa135c4528b828753157c50489c5127e227c1d4858b0f822e2c3ed8a60875f2824011893f0136163c1d4c56f138a1f0444486e30cb221742738bc107550e9638c82cc86ff159c32043218ad619da176c41105421eac28385d485d3239422d850b10fe1362150c6250a8509de27383d109d109ce6418c8509e20fea125c4bb0bd108ce62c89d6844f163c0fc4171804605c44dd87cc82e3008c503822703522cf40b84227844e) (ReplayFast.packedGroup 6 0x282407783f886e30dc424f861c887f1eb451d442d85a224521f0c92907c110ae23386da881f24c421543e18c1e23ac27c422f84460ba2110c823104a280a05ec731117616dc20740958eda08ba022c36b008a01d4110809501790f5e4cc897e80f301e414043d58eda2aba1dac12708050c4669385611a8213fc3698d910a6a1b841884399902228aa1bdc281054a00f415143758c86286217cc9a50f5d0b8640282e085d312741ba42e18a5601142e942db9412128c07781c2858f282425189cc853b104c19342958ba2013c42384f084cb316463083b484572694305855f0ed21c120f6cc8d0689074e3138adf1146238a0dfc4231555058e390827c81f7238455188dc81f3030c3088398804f009c49f80090ed203e4504822b10322ac2013c93f0012009c01580f91032205c17b80fa81f300ac49f80091412008c4f18a6881bb12344c740978efe1b1a02ec4ff1b22369c06e40279412266449f8009137a2d4a004c09703a6009c504805d086a002440c80fb09be1eca04bc0271b5e074c02e84411a6610d400482d71682326450485ef18da302c4ed808f18b2319463d8c91176e20fc04585d1009e318451e89e914ce002c36583591a7e1b4c63b8d1f164e14d46938d3b173224b46c28817103226647338e3b021a26f43d9854909be263c4ee89d9123614942118519170a0c4c2af85e711f2141c1eb82e905e62a945d4868b0a1a081c290868f0996059c36e8d9100ca307c6d3846506f60d341b0834f012d009e02e8a0903a610d4011892d004d017601580f900ba282400480fb0fba263c3d940fb92ee245a07cca090bde31b460589db011e31646328c7b1922002c3658c99176e0d6402e88111b0a206456082d71b5e26f47338e130012074c086883f011617440278c61147a27a453380f9193228242f78c6d1816276c0478c5918ca31ec6488bb703a620fc04585d1009e318451e89e914ce002c365835900ba20446c2881715820b5c6d789bd1cce0024086802b1c761ecc68f841d1682349c28c8b99062615846a08b850bce141c17486d30abe23e42c0853505f2307c0b3862907ee21b401a84e709c503e66fe84cd0a921ecc4ee89d9005638ec68f8b411a4e137c2b08d4112361b4c21185350a320c4c2af83d705d22c82048cd550a6900260f680fb03a6058c504809105c22d041ae8441086a206440b897112ee00244d288f90abe027c04e858f0df62ec4145857909be09fc30b89f30a12247c06f80f90a021dbc27382750e8227ac43f888d137100261a1888f001211d408681be8013157c0fc83e104361dd400488ef059a137c13f85070e821cec48f80f913d617944dc4163812207b407d81d3094226941c182e1087e10b4528810d083a0e142af8265154e0d0c1b3847b08f20c3c016889102c60fda132c09f12a60c3c1c340fb83da009a048c1d303da282402e82e1012210ec14e82950686163c2af8213137a206440b897701ea139c27182c701be108c5c587e91609024602e8a090afa361464c81d3107e302c0f684c70ba2013c5048c6d13b6023c6338c7b15e22edc62c8c61147a27a4533800b0d920d646998d3f0da60b6c10989a50bde13346fe805d1c2636bc1ae80ad170a0c4c5cc802b0bce157c17486311c7634a42b08d3b0a6a26f440c881712ee02441148d1f0846307c5b08331160a35ec29080fb1b260f54370882f0dca35bc13242db83da017417081d3021a00ac2c3842f088e0a741a1809f013a0b6a2c3c35d0abe2e1420e8c591b5e32646368a091a6615f46c280ad134a2e6418982e90c62024216dcbd3071e2ba424a8a9a8123326441f8c0b098e17440278a0918da276c0478c6718f62bc45db8c5918c228f44f48a6700161b241ac8d3f0da634a42b085351a76179c10984cd1c7617bc709810d137a08a468f8c1f01220cc46bd80650a42364c23286e10d3a29cc1a783610dd2387c71986a7090a0c2c58086a51c5e386c704834d15da19b416d457d901e204c4e287c1171603ec5c444c38d060eee2f78b4483db28242618c9903a620fc60589db0afa205c40c82cf183e309c0278c5918c228f44f4808b148e0ba469483bb088234cc69d84351c762824636808f18ce31ec5788bb714ce158400586c906b2350436985350bde20446c282d71cce36bc0f689d913ba15f464c81d3107e302c4ed881710320b3c60f8c27009e31646308a3d13d2022c52382e91a520eec2208d331a7610d471d8a0918da023c6338c7b15e22edc533856100161b241ac8d410da614d42f788111b0a0b5c5608e671b5e04345a0841d173214645c2868d0abe179c01785211b221b8434e8a73069e0f5c347806508ca0d843e48e091a3e0d320f6cdfd16822e641ae8b850d1a00bc2908d910dc21a743728a7314461f24703846503da0192261c9bd0a910f5e6a48aed100e1aac16d434d869a29ea1ddcc99107e302c4ed881710320b3c60f8c27009e2824636808f18ce31ec5788bb718b2318451e89e914ce022c52382e91a52158400586c906b2350436985350c6217bc4088d8505ae2b047338daf1c2626f426685491226240471d8b41077617bc62c8c99107e302c20e8b410a322e645c285e7000e302c41f8c991b5e2d045cc841d0a322e142f38d1f05f10eee5cc8dfd0b6e171c26185c3055a2e141eb85f085f32d8417c802f0775))))) (q (q (q (ReplayFast.packedGroup 6 0x16643bf82270ad6188436380050c52278c4de8699069203140f881eb0fe214ac24781750dee0f4c1e7803b067d0316078809b012607c42cc81e513c624fc344856b141203bc07488dd018a23ac47384e70bf61d6c3aa8779008e16ac30b8abb0c0a24fc0238673006a05440ad83b50d1e24741b1852c8c0b282c1aa45ab8df200d42d583648bf7254c000809b09ce278c2cc88f50bb2158c17b8af28ad726f43bf856b11c515e630b86f88ad723a42b542a98eae0aa22b5c8eb0d8d113e2278155050200c40c2815082ab01840318154844f0d5404d8a0b044e15ac505899514162044550456b8f461d743ec432196be280c45e84230df10b1e1638a06861b040c3fd42c7888205d2113c321058e0c340f8859901362224294878107de1e942b58661044e278c2c285fa844f19843c080cf018e252411388d908250c8649f8b75058f0c843088a0703de07ac4f18769132e15e40bb870b0e9a0b1a190c8eb127e0c822fdc6050c322aea1b4c61b06d117b629580f10d422882165c55b059516e645e8a9d1171153e62c8084861b027404f823513c615e437d830d05b6153a2cec0930b3203822a7ca0b06a90c3618685df0bc2178c2f2854f0e62269429c8927124626e428589b10c861d2c35e84e6861b27043c1893d0619153e50583548a7326942db8b0d09f10b6e0498599171d00de37d803705b50f9626f868e871f01b418e4235813e08d404e838f07ca19a4333859d13c6153a1f2c093013e08d404e862b03e216640f283e50a72278c20e85b915a6053c01a8769141a157c33b8881097217ec49145b994160d5229cc235013a027c1c789e309de282c1aa432586d60c921f2c235013a027c31589e30b410dfe49a88e085cf29c45034235846a282c1aa42c986ca0b2216fc0350cfa053a164c283006a16e42d5403d940e061401e4265881600ac20142358cd6024c0f881ef03ca027c11a82c90ed2157c0928999140e07744a989fb07e200040928a0705be157c3b48ad313c6281440c82f715e61e0c3bc853904ca0b9c5a68b728597177c432837e859319ac4b8809303de139416585990ed2157c35d89fb07ca0d9211aca09137a28240f881ef046a2dc407882c9052908d6504877f012619ac3b4855f0bda08d44a942958ed2278c55888170dfd09961ef867f133508d6169823516e624fc109418d86f23164318833d052a0994343818d0b4e28a400289ec8c3b263c13f861d159d19ae0498ad313c6027c0f881ef0b32079420e866b13320494503870112a60bec388823d0a721f0c49f87dd12fe1c3c4c78aff07e21da45798483171e1c7c15885c10b7a1fca335c09d013e07c40f7870f15a6278c371827d0dce19ac5044711813e0bec36b89528e1f278c3348667131e26644bf470193c61c3431b8a088dcf1c340928a068dc708f4347802b00b505e62af817889130e4c355422795de089a198cc331862320c64285a70ea21222195cd3b17520cc46a440038b4e000a188ca0b1ae20cac18846d9871e09f41d086d7847a2452241c55f075d047e08f889080e701cc1fc42cb8596120a17fc09b05fd000e2f78a291412000c59f828086e3086421b837082f7281c0bd8a3302f91b4618784788d9f193c4a0891c8d9724fc26f891a8d7b24fc3f546bb9332157c38446b783622dc2355c413128915e64cb85788d3709f43158b708d330b4c56d451b85ae0b0c4c68a0a85e7146c1794695803a25ea347c93f122d0cc65d483311006351a259c7db09651a362568b308d13252c446841e8d07281c21a89568cef00d42d8467586da0aea2fbc4a509e5153e4c785f685df153c2b182ee8ce3044446c464d84c219322dfc4f706bd15f63ba876903e902ae0558a08860b0c14618808f13b6302c52c8c3284bf02bc12f43e58e020f92114caa90451058e17d8162831b0ae40c6434b85ee15f215cc2b906950efe15c85be81f3033c07c40b381660efa0b8c0af02e1167e2cf8a06837f104c0df466b8efe2bca023c413008d15e64c18ac312fd151e16c8546881f1ddc2074009927e0022006c00d0af10a5614a80e2803706a410640178036005c4f6401d804200744f6464d895a0c5a324c21b0efe070a320c8270fad18e6255849b15a1166e2cd8a4c8477092411d8a0b134a135a26dc2490476136c505462f8c3e139a258c89f05de282403b82150962070a02bc05716391896497890c8c3b01dc1fc46078c261dc456a45ff82f6097458f45f3941208545094237846e2c22092c9e3024913ae7178e6709d517c631587a08bd7265c4c145d5824e21d446c4177932e23e201ec03d02ed17362ac85f28b97085c41381f282e324fc0b8425d82f600940ba423584ba08d2120c6130ece1e52118c23104821fca00ac015001e0e8425283148b8b1f0c3e0831884a708dc12945c38d2a1a622dfc34b13d116d66d28464875f16e41d745a384821fda1bac7e706e9065e19c81968b3f0604072817a8aef1d9c2bb459581e2192a2a3c39d0a8d080e3ba82030b51164e63089c318fa2bc22c3c58f068515f626f85948a930dac130803a86970cf43588c27009e318c1a580388a33231c709450991de263a171ca7d05c502161ab8084884331bc210431b8636223c3f844c792a6209c57e449f937a159439c449d932e1c1a246c217104e07e21bac59b06e911ee209894e87f3) (q (ReplayFast.packedGroup 6 0x248c6998d491a762ea42908d910dc21a743728a730dd2288c70f8e330d4e12141858b010d4a38bc70d8e0708ca2114115898f0a5a21fc2cd40578ed2278c3de87b715e60bdc02b8553132e25c417783c711e9015e065881902f901567338b5316b223442a78e13062208ac40c82f707c900c601880370f6e027404f84dd06aa282c3b4855f00aa139c2ce4055846a26544f185c705b620742f5403193c600dc55c8a070b32015c20983b50baa0d240f281eb03de07c402a8037140e00c4386876913e6157c0be4031813e08d43e181f103de07ac0f2895305f608dc391863d141609244ca898711860c845af803102ae0a040ad82c480b3030402c4057806e2ae450385990826015c2ea834880af00dc50381f103de015c4cb837b02f9015e20983b505ae08d43e181f103de07ac0f28953046e18f439182491416265440c806302b6015a031c7bd09da055c01a861716be0d2c4648aba80c31db450183e1087e110c04a82850a1e156c542827f1052158c351405981861afa02ac15500b20732023c9b90a7100ee03886f6806f024c031803709ca23a4475803b017a011c27387ed00a9015e16286f680ab026c11381ef0b320a542ed805501f5011e01d81e50b3207ac0f781f1044e049403180371182026c47588e909ce015c4a9806d013e0bec2728103007607942cc81eb03de07c40928063006e230404d88eb11d2139c02b895300d6278c3ad875500c21cc428f80470fe6203416441038bb201dc18a833e80c31d542cc84bc80af26f427289e300aa015c14a80770a5617640ba875b07fe018205ec063137a282401b88c109ca23a4475812513c600ec0f881eb0b32040c04d8a0911d223ac4f1822703de07ac2cc84e7017a015409b83ff02a214ac2ed807714a505460f581f1140e0904203818f00e21bdc152825502a1063e1138a52826f278c1138599122e1d6c09b40bd83860a5403b852b0bb2288405e41038fe21fec29581030c661cc404d84e7031e015402b817500ee0ffc05e85d8831f026c2cc895300d606fc1588283059200d43aa8365090e16ba0a8c36b054504de2ec80fb80ee294a05ec75b122d02be494841a80c700ec092803700c624fc47488eb03e207bc0f585990136139c05788d711d21664475809b012e282427381ef03d603c428b82950bb2147c3aa87310b3a156c0be40af87920f340ba852b0529018e4f1803b08de17aa01bc037015e24fc03189bd141226d44d584e5013600dc0928a0713c600ec0f881ef03d6166446e8875079a0b1c1fc852b052a2a0c3c485e50eb62bda057c93f11c5018e4de809b006e049450389e3007607c40f781eb0b32079449f88dd10ea0f241e683f902ea01dc29585d30eb60186030891c806f00dc01d812502a224fc0788227046a07c40f781eb0b32026c05780f1140e278c0bd80bd14120b140e681c300c603ec48e83ff0bda09742ff8295064a00142f085df14160a140c784f8815f02bc31382ae815f03c450381370cce02ba09bc0f1039a278c1628a07123a0ffc0ba85ff0a56001414a84e706d202ba07dc75b0f1217b43f68aaa806f00ec0928151127e03c4503822703e207bc0f58599124e248c01b875b0cce19a404d82af02f602f40c0818514120c9428b8a0b0bb226544c784b9098100de01d8125127e03c44f181f103d6027c04e809b006e26f407d81d30efe21d41e486fb12fa0f9409b8174806f0b8404d809f007604940a8893f01e2281c4f181f103de07ac2cc81e51412145c03088e1006e13bc0be42af940e02ba09bc52b026d018649489e3058a281c0308005083e248c49389ab0972176c2ec852b0a3e1de40ba80af02fa26e41ff8369146221fc14287e1055d0b8604d809f1246249c01d812502a224fc0788a0713c6089c0f881ef03d616640bd8181030a02f45048517064a282c4ca82e1140e07bc0f588d3006e2d4a170c8e10972176c2f687ed122d02f61b58a07017a03ec3bf83cb05c20b1a14ac5d70bb601dc3244151807611bc4f184e50bd500ee01d8125140d0316475861f11b902f616182d305ae0fbc505403b87aa00ec16982d707dd00ee06283d503de089c4ca80bd06d607c40f2835306b600ec1ea89e3132a280440c8294807728241bd8953046e10b412c827904f60c740a886f7066e00ec2558ad087df278c4ce437b94121c3430b87690abe1c12040c08106f50f565058354879f13942528982848303940c0817a817b024c11a8599017a282c1aa40bd8eda24a44ca8443048202f2062c2350b32024c4f180c50cae1db449f872d0d120f543bc83cf14160d521e7c929132a103c22182a9017a21fc281845b09be182445d40c5927e07ac0f785990136278c06283cf058a07c40f28061046e0a2c057c3ef13c602e4057817d132a263c2aa84b1130d0fbe1f7817c846f027c4a982fb046d0fbe26f87f10ada24ea0beca0b06a901860e689e30dee055c0308281006205440df80470fb605f417b42c5941201c40e184e5094a17aa0bec1cd1412278c37b815700c20a040188151008e1d6c330817d0a5604dc3c487330385094e3ed87dd03d607bc0e689e3013607c42cc81e507f216cc03b83ef07e60b441628253141617fc30e8667089d0fce0f7895305160fcc26f86170ed2265c2a98704879f166404d856b0c4e0f3c26f85690d02282c1aa43cf8136) (ReplayFast.packedGroup 6 0xe744a9811b08ea15f4477407980c2206440b8a07059e281c15040619032137c0308079014a0d740568a090abe205c283898f12e225dc40c852507ca24fc58286590d7a1e4406f892709ce09d444c89eb10fe208444688fd06e9039e4388692814b0b5c40b8ac112ee048c4c780791032137c51f8a07021a1284143835d014a0e0c20e8385061e1b442af849508fe02344a9834306ca15f41b3836d0e0a0f7c568803513e1029616b8811102e2b044bb8123131e018403c881909be28fc2f382871a3e019650488f90abe37f46d78c990276302c503808b183e15fc41f84bb13fa27a45048c6d13b6023c6338c7b15e20d14533841506ba130c69485610b020904290800b0d920d6409a85351b0a364437086e50d3a29cc5118b85173231642f78b6100ca11947038e210dde04342508e3b099a2c1471984230d4e12141858b010d4a38bc34b80a5030212dc103873f04f62b9c004834d01ce040404e86fb0e4212d418780cc82030a7c69940a596c236bc6c2897b0cf20d343498d330d220b8c6b7408d81d60e1a03cc061131e048c4bb8819102e01e408d8a09011a0e4c08d8785140e104c46c408d891210542928a090a0e242c046407980c2263c4b88ac11032205c0528061131e0a1c4b881e9013a13742098078814b104c08d8a09127e029410d8a9110d6141c2af82bd09be01a4273836503a62ca4286861703461c1a052c93f0a4a282420a84df10ae01a41ae85071216139c142850d06ca074a046c5070a4a0e4c08d8413080619c426f88f3127e281c55a888d110e0b3c12f8b07037e0d4c1ad82bb1246249c361819914320ad4049407994120c9c503893f04521e140804061931e048c4b8897710222b0440c881705ae0294283811b00360abc3378061011a103403c408d8352129411b83930a4a11dc283811b08261aac201894909be0b3c583802b03d6248c493824905d6157c495807d06bd018628382af129a046c0f08061073a0e7c13b895308a204fa030c507055e2534209806108ee046c0d48287042a067c3eb8775013a1aec26e855f0e0a077c193813c80c3149408d801b0352129423c840309be0b3c12f802b160e07ac08182bb011a157c07a806103f61dd4382814b06e201a4128414b9536028c0e588a312a902960d4898f12ee206440b850709be28fc503819f0abe0f9406f820306bd01f62af84fb00fa139c14285ad0ede185203ec22d0b4501e60d484a50726046c0a584030862109454d40618352129410d821908b20b9c0ca819d01e2029454d807d0146018422f8078857713b44f887750563157c4fd42af88ee046c0d48287140e08540cf87d70eea027435d84dd0abe1c140ef893f0562281c15788d88563104c193813d827a0c2426f867700d21e7209ec775027a100c26f815b00d2139c1e88b0a855f04f4341412395fe206440b898f050e048a154c35705510176532813508ce1b6c69f8d5500b90aa61dd8420822f045c34d42a38b862c0214ac103140d096627b836484ab0c343f84253907e281a120c9ef175108de1c98478805f2ea40178b550d15089e21e82ba844309e413d86f883ff282c408895a83e3074c07e85da83df239432241eb8a1a0bca0f2c827162a09f209fc9ad0a5204fc398848b0fd6187c47a41d3923216ba0bcc5e30ede05e20dfc623153e1f4a0c7c0cf135105f66cc88731b3505565058155005505d631486ae82af137c27e41558492135a0a8c36f05a20d0a0a7ca07183a18b404a41498b262eda0a0c05f029e27fc59d4137940e043412040cb8bca221c2ed4093884a10c450b403186aa024c0f882350062282c4ca81e506ca166409b8927124605042e085df0bc212e439880cb08461eb41d18b5f05be2832065c28513c61da450680cb0c0611143b041418126282c1b285990c6904de0498235141626541b285990b6e18d42e384e6809b0134318406f84b201bc18e41358da61b545aa8d3e820b09f41d0896e8207253455940fb867a15fa07cc7690abe269407c40bd83121aba057c10513d10256613804e80db06a40cf4063942e23b41e14061863e0c640ff888f0f12282202cc1410292112a02bc9bb1022261a02ac61104121d2c3a289b9117500e63be878b143100de3b485530c221c12018c125006e1edc0188a090b32026c0bb80968063278c11a8031006e166404d8093007207ac0f880550d121db404f87bd0f6e07bc2078057103201641bb812280b3110c4ca80f11192233c0e68a0f044226a4414882d0c860aa43128a4a80af1ef44ca8987119e230c1bb806080ab2ae405787b7140e0d243bf8097119623541e086830c1e0624300852b0e36174a01cca0b06a900c604d8c1f060a281c41f8c0b13b6309c0278c67173203645238c6309aa002c3648235099a00dc1138d851bfa1ef40498b8516c6179c01c834506b236bc0188e3b13c6347c532899700aa089c11a803113c6024c3b48c1f060a281c41f8c0b13b6309c0278c67173203645238c6309aa2e145b18039068a347c5328e3b1b5e002c36483590bce00dc55c8689099a36146fe859900ae00c44f1809d013e00dc3de87b7140e07bc0f5859911a203bc37d80cb00b2278c01b8ab9140e1d6c3bf8253122d0166579805905ee2c2c09a833480af384c2a78d270ac23504369853500ae1d6c3bc89170a6e1fa43ef87dd124e))) (q (q (ReplayFast.packedGroup 6 0xd744cc83cf05a601ec2af8769127e0a040b78907004101fe1eb828b05ae0bdc03d853701e2085456986f50ed2039438f81e300fe1aea078c28100e2278c17b8af30ed20b0c07882c880ff019c0e6407b8b1a10743b4800504862dcc241860300f601fc26f87250a5d04c63b48a0b127e04c41584021804203940e280670e110b2e2e2831a8593108c32481e3056223bc079834a83b31da40ec8ab0858f278c50482b514160d520ecc81903b109066948d3b048106762fb832f0339029664280a51905007e010801f09e90b1606080c315cd033e06480cf15cd0b0e40b8819131e0bdc53142bd9a3e06520f7c935124607ba15dcb570db10a9e21a8393053f04440eb424b93761f320d7c24b044104a60178d78806f0d54505829f05760d5450582a713c61da40d7829f0b2202b4544893f0a3e14a41aa8a0b141206a410a855f0a561d8439b81290c66269416680370e0a1d641428617133e00143d68b490dea03c4140806708bd0aee4f18999051625fc40b82f715e5093e637824e835f0d5450582a70b1a0d54505829f1512147c49f8a09094a1da40d489e300121d8433382f709be1ef40d741b58f8224fc47081b5060106be35d8145135206bc0e3828500ea1d6213ccb8d04f10ae65d4819284f331bc63b827902c506566938194849f2e3412740ff971a092a07ec0ff01f900ce18480330ced0ad61538636853f16f454b829e855f0d942d642a793c6002437f416f82de1c1426f8130832b063c0ca429f853e0d54505429f86ba0d9431a428b90320f5a13ccc59168d03f607e85b08397269416682f503961c1a136c13d168a347c34f869516c1097e11f88310509094e2778009130d094634f8b3f0b4e13d2127cc77044105ae693816a824328241528121054d08de1b2835509ad07de3ed81f714160d52117cd290b0108ae2e683b6845326f41fe421d8c2a0a120fbc0090a7907ce2f3813c83af104c201414f8246053c6054195822606545aa8d3a824301c424d81d7039102d614b895b0505029e3ba80b50a260f7a022c21b0f0207ca012ca07024e25640128ad8807f087416a82d10242026c16982c314160b5c0bf82d30586282c16b82d1045207dc3ba89990a22282441381a5008a00fc05383650abe00d41ef41238246013c2788a5b01f508a604d821d03e5088662c8b2502c217bc6378b4683eb1dac18441e5883a0fda0e5c7750af106fe5cc85e70b05068e5a3883e833b1bdc196833315a106660a589c2814304ec5c68c0b0c5a094a045c6b9011502260a4814b0d92270c0504041811201020cacd5709fd064e6ab85208323355c29a413594ce04d20c7ca671a8105c6532813482d729946a04163991e0d120b0cc8f13d1057e1828c6480170c14005408f811e31920a5c08f18cd0526047800a827f0de42f4413d86f218c209dc37918c5048e19e85d0817f0cf435840b9940e02c405f80b912821412085c2b90a9d0176009805c8207290c0f2408585720212080c447045d03ce30b82de81c70b4c28d40df87221ada046c10b0119037640c864681b302c40b840b3901e0e92052c0c3031d022e364808a81432edc178408b82920bc203cc7dd00f1022606c86b080fb278c2d040798a4a0c8a032c3930ce1018e39f82ca80c337f44584015972e06440c98bba801300244bb8ac1103200544c780610cd2137c49f89210d1214942c6835d01661da42af8923124e0fc44fd835506ca22b403e4061806207a202ec6fb0e4100561158009824601e416b855f021a01844b88ac1002a128400480a505ae2044030828b00f2005456081230bce25dc40c8817013a027c4a986fb070a12d4124860b11de347c54688b70eea23340368543059e2414032400988e62a9c0f4834306aa0d94504836706da0d6c31380890e8600241ad810d154e157c124827b04f213ec1038181030e065c30588ef01be1dd4236822100c60172004c00911de1d0c1b683670cf624fc250855f021a0a2c3ba87730afa220c37e8a7f036611d423683291056058c298802d112224140af816b040e197c20b84f911da018c17e83d880bb0ec45af401586ba01e4030801500ba005410d807900c2028444188ee80bb038c2af8971014a24fc07a841500f2018405889771032205c31380dd08e22bd454887870ef6017403687150115017627389510ca60a1428f85db01961f941b28b050b5a093c02e40e3941201b43ba88ee81171dd435d405d8ee6286200ac2d706ba157c4b880a5127e03d462c81231816276c04780790116038c6338811082a0c4c63184d500161b2464c8bb706b238ec0868061016225dc6d78d8515820054050858708e62a9c0f4867b06aa0db45048c6d0ca234cc1ad882b1ade17bc31380dd15ce347c044826d00ba1cec41e817d0ff22eec37b82b3082e081c50c80350ee603cc4c8401586ba157c4b8893f01ea01e40308103014a24fc2af8811082a018414580b112e225dc40c88170c4e03742388af508121f0c14288f50e2e0a4c446888704ee1f9403b8365160a0054112824f02021952081ca0900da1dd447741018ee61f9a06fc2ed03e9029603c806102460404030828b00f2029408689530826100c015823d0056092403c8061151a2424477860b0f661dd419480de8203104c0868473014a100c004827b0576058444188ee81bf067c50440a58516) (ReplayFast.packedGroup 6 0x3ca020c04109a9064e5c684d4805f00bc0c941af805e35ea050c0a1035d0c9e0d28bae80a7222c029405d801e0172050c03701410b6e0bb856f111226fc00484b300c61fbc44982db04360afa192c927056d057e1ac815e864714ec40487e685d70bac015432194162694299431f836606c418dc27d09b6286a189c39308f50a4662c8b851816048c6308290825b041c09641d78236075a188c4df07cd0c3e39e860c861b104c1ca867084a334cc119825104a90afe2af858f0a0e220c15f407d98b22e145048c6d0bde05dc03e43058086131a180c6131252138435a4073870a282410a807285fb157c3b882b10cfe0d941ef428b80f22bfc4c740998fc6038c6cc8d9b107a363443e8b2305ba35e41df809884a7143c3cd408790322e9a03aca09042e01d41f684ad06de17e41fd808680e701cc1454037806e053a113c87713da0bd208cc2c9070a11f45218119022a027409c421f84c20dac3464045808a0d0c4478252803b00745e64073904e01ca0c0c21f094e089a033c36500ce051a084c18109a6042205bc559016e2ca20ecc87903b10bde3c28565081210642c342e7940e20fc60f85e71732302c64c8b8518b20aa20ddc56505cd06e60d281a9133206e40dd851114d6159a17ac00304d10bce2068381129d04f65c28b990bce04f20d1cc1f140e068a0c6c18d106e042a09cc36b02710a465c282f2803f044c0ca801f019e0a4412742c7817e048c0a5804109aa2edc0ca8113058e0efa179c5e7035d02be6378b8502462e6459b8041015d0bc60208c7685db1974150426d858209fa064c0c904d90b9e2ac85df0f8d074e2f281d285c7027426e42e1968a0cc411942238eea1c0a0d7c1af0c5a0cc460582228457265c4de822a81b728244de80db10cd09b6314878504d902be63b80ae85bf163c2c687d684cf139450840179b32366c00b88370899051613f84df028906d627388f705bd068e0df81a280f710e403d403b836a099c26f803a85bf23c427342db8bc22f020b7c26109420f62021c10d0086027c448403f807e0dca008c16f00220a2a0b7c36b070a05ba16cc08f01bd0b2e4c585f485872e1416141f3983a281c5c28c0b01f607ca134cb85173209a20dfcb85037d0ace41e82b28593027404f828a8453281c294894901ba2a541ed822883e72d1c4a181f2858f007c067829085872e642f3804c856b01fc6194241848235e20facd851a661a4c0fa834c851f0a3c71742b38ff227b2145c38502050a065038a09052a124416741f3970a07ca11ace33046909a62f38b60827f382409f412f825e16c20b4c169092e0a1212acd1f16c1094e5ae8a0684532534114424393aa16d441e84330d21053e05f814e847338cc7038e1b046b04ec275419d933226f4129415b9c76056a0c2c287131d014e4db805282eb24fc29482cf0f0a05d20c1c1850302061c0c1819c812f01dc04b4223809e2c92109cbbb056617220fac83d1645079671d86a683c738cc2b941d98ef61e1c50c41cf90e227d204ac83f012900de41f803682b71bb40ad41c9814e0c2a0bfc6ed02760f8c709410f9c0e043a0afcd1f02e1056e0558e3306161a9c053414986c21baa09fc3611c4104ee51186ea821f288c71040f99b2636a2079cd910dbd038e6c88da881bf052436440ab9cce1bc2054ce670d59029e7338868801714fc0af89db184e03ec2788c6109aa2edc59981131b22369c5398a231c3e31dc5928d271a762ea46bc8d8d1b4611947038e1b1c6a15cc580800b0d9215740b884670db61b94376848506a210147484097942a0b2a03dc4ab0445019e1b280a680bb0b6402e404f808204fa023c11501bd0106091813a807709540348284806f0104027402188ce1b72002c35d06aa278c505855f004200dc02388750ed216344cb8435024e1cbc25782d71032205c32d834306ce0db41b281d906b618d41128a0901de25645a88187000a00ec055403786ba0d54505855f0aee00841aa8a0b133200dc2c684130abe1da40938365141a18d4112875706a60d6c01a81c503ea061403383550392282a033ca090c720ac435d8b5101e600140f186f700ce2dea01bc07b0b1a08d41aa8a0b0abe00dc3b4899906ca24fc31a822516a22df411682d70686223c041c7f3046208e203dc235008e00841c483551416012c0bf404786ba1a243b489e3132e163403d835514160d9431a86bb04a609a40234031806207a203dc35d0b1a025c4cb8021042a1da411a812706aa282c2af83650b5200d44f1840b076a09941e7825300f610a421c83b1048608f44de8a770686079437a810f0df2020c054815b104e073a04bc58d1412008411a812701c60d5450580f9127e0d0c447836f012e102c46c82128447088c33a426d8cda127a0e4c9e3056907164d285b70e62152a0b7c2610d1901fe138817d00fd04c66378d331b0a093c5a38d27065634ec0c98d910d3903c61cd80cc80ff06ac360407d9a6609b203dc2d305ae1bca010c07d021a0d544f180210b1a1a244cb835d1416094c4d580470c6a0d92023c5df0bc217942f18731008d00861aa89e3083a0d741638a0b056a266456983cf02621f6c3ee86f500fe0b1c4f18a0b02622b4c20e86f5042a26641e782b506ba1da4169807b0d76019c010807103520722010c9e314160ad4569841d02621bd4163858d042a)) (q (ReplayFast.packedGroup 6 0x38c539813b01560c2c05383331696043c28c89d5117a20cc6cd4039941616242978289141200e41688a43026614a4006858905de282c4cc898113562e9c4ec89dd01760bb4504815706c900e62c4800d05de2b9c50589991302139429784111b0a2e9c4ec89dd19322e146058123017e02240cc8bb71a3e05c46fe8daf1412179c6b78b41015e065419486e5022a14a401c41579416157c26c823f09ce0a1413a85ad020e24943ba876f03de11f450c809f048e209c50f85d68267157c10b809b0b76123454582ae822b282c2c4852f00ee10444cc855f06d60d9455f8343026605e408a4039935613346fe89411ade282c6998843150e36340718a73027602ac18580a706662d2c0878e1315922754468817d09961b0435780390b9e165a006c00d02ae282c004816905a628241dc8453035a036c22983b914160c1c1428401028906b62c5858f0686223c1b580cc82af282c00481568313282c2af81c506c6282c4d28285038a1eb44dc886f09ed054e0a980350405055e0068a0908a60b4c0ab858b0b1e0d0c447836b019a19743d9415794160034504815682d328244de8afa82af14a422987850c5225042af89a50f3e137c29e82cf02ea09fc55a86cb154a0624103400f866607941f18e1310750036019800f03c20034070ca0b1282157c004899913760d9455f823f1096214c427844b0c5e235a060ca0b0abe2a8426c83b309ce212c42981f0801f00cc007800d06be282c4cc80090ee225042af879b149608fc34284e70d9e0adc30f89dd12da06d446f400f8066003a04ccc0b170a02fc091814b00822edc6998b331ade0b1c04c8a0a806706a42c4858b0b1e0b4c1a1888f06d60302007ca0b1332002400681a91282157c169803302ae067c08681ad0eea124c00780e10f8617842ef8b67050a08fc1af415780661294006816905da0dac1698a0b133200242af81e906ca08dc55f823f06422d6c0bc88a71166045445f82cf02ad05a629480331416002400689410abe0bb40b48d3303c2302c2f38c99001a282c11480af1a3e210c2668d851ade2e1405f81230296037c5cc8041176e057c15e832918de36bc60e89990012384c1778c5903e60b84094801d1b1a1a4407184490b6a0d3c0a4815901e61a4c6cc883d0ff202140ae416989be14f452082cf04fe25b436581eb0a4e1fac4588b5b075216940b4830282bb0b7406ac00303e900ce505800d0352035410a819f021a1dd4100803281ab326400684a5141600240f08dfd0abe347c06a836b05da0b4c4cc81e906ca08dc55f823f02f20c8408a82cf02ae09fa019c2ed1332002425289410abe00cc26f853d059e09fc52086cb13a607ac4b6842303961fac184815d161500ce4cc855f08a61a0417782cd03be01dc28b81c70386267c0ed816d02ba178433a8033082e2a6a0b7c0e30d2229cc5a5828e82af250426f83e50d9607ac4ee89d912da248c450861509010456505855f0642266411f82ed128215443408077142a0c5443d88730f86031413a84e7050a04ac2d6810703de1dcc13c845713ba261a06acc1d0bce282c4cc82291b5e31bc0b74053821e0cb4154400d801a014c0ab8a0b133200240d4855f03d2027404f8365157e1bec18d817910be218c08a8279137203520abc41103a2055c15040d591ca0352006c1a9001a16242c5858f05a60d0c447836b01810336174827e818314a44a0821b03f208540ea400d801a282c53b400d801a0dac066400d8a5202b45058999001206a44a0855f001a0e1419382c904ee086c0fc8365135a08dc10a825f1166079c24e400d801a37f45058d1f05a602b400481a919321dd40cf8c1d018100366fe8a0b0abe347c16980ad001232640608ad5183a185c086800d0926017411d835e843314a44cc89410abe18a406e878514da05d41678ab513a606245968207821a108c10340c19b5e282c4cc85e702de31bc06e8177018105be6998b8518162cdc5cc8291108631646c28d6f017e00dc0a580df00822edc0af8b33058e0ca437284cd141604f417081291b1a038c539813b003a1a442da810f06660324717832d0d2636646cd883d0ff2021443e80ed800627b40fa401d9a662e14128801d0d3d033616984a31266098413182191416266400481a90abe07a404f8365157e1bec4ad831b0672008c0768115019a05bc10689a71536105c15542e989be2f1a10cc43d043104765a28c590279042e08e8037049e042c64c80051839086610c82e8851f16d441d81e5051e032213cc997143226e43b982b68437086c3c081f882af19740ab82ce83db02fc01b814b138631bc08e82f104f20cc40f643078ee2110a017cd1f005d0bde68f81ae85530ccc71780c881e70cbc0f280f306160cac2668e2e829f137c4a4852912c62912042c08514150326079832b061503063cf8a0b0abe0bdc060879f09be282c2af894901921eac11b40c9859e29b4293850d157e0a1425483068183141c1b28320810b1eb443b863e8103110449985490101001e04282a91a52001a009c0c10191003e0078013179d025605f8095029d0d161728e090af502a671a80a883cb38d40f2433d9c6a15ca19bce3301510cd67198484866738cc0f2432f9c12386a196ce070d2d063e694818e865738ec58940ab9c7602aa079ce3b0d51024604880f283230644079432988ce) (ReplayFast.packedGroup 6 0x3e5058819102e225468f8523050e02c416788111b0a187c06380c31282157c6b780c50d960f94007806112d2259c03984970a01045610b8b41167a026c16888271516077a083cd851ade2e1405f8c0b0246052c06f819919322edc0af82bd065234cc06180c708d6210c0838b171412282c4cc855f05da22bc30883210195041e70981291b1a038c0628a7301ef05641a7815a81a731bc6058c990239032e02a82cf0d95015614485570eea0152062cd33048500e601c89dd136a19ba05dca73025204ec6c680ab13aa0c2c08780ca81071edc041400f821e05fc055830b001e029a03bc23f051901561648385148611f201cca0b05da00e42c4858b0a0e263c0e34039941601541768021141226642af8039131e205c16b88190cc6148c5a0807700960d94164817900e2137c36581eb0d7a248c45784e7050a03142df407794160bb44c785230cc6206416b8a0909be1614365852703d625a449188af116201dc2d282b080ef0bb426f8b41141601544a0855f09f601dc164817900d2087203bc343111e053c118877d043901564ec8927068d00e602a800d05da28245058999051202ec40c8ba708222764297898105de01dc27289ab007229ac521813306ca282c2af823f0a2a055a01cc00d05da282c40c82ef13322604297807708222e9c4ec80bb128214a401c835e80ab008400682ed1416157c0e382cf0d962d6c43f80551311032e19980a6818b18540a1877d0bb901564d588b113721dbc158403989ca282c4cc855f09b208fc273828504ea16b449281070ede07bc22b888710e61fcc3e185c514ea0c5a010cc99170a302c09180bf011206645db800d14160bb4010898f1a3e05c429186630b1620446c2881905ae13346fe8daf141226642f38d6f168202bc0ca83290dca00e414d861f0b8e11744758423124e09244118d9b0fc629cc09d80ab0616029c1998b4b021e384c4ea84ad1b1a01541b5826b0506137c5524055818a34cc2c2884312d22a1c40380550d9a034a01cc35f001a282c4cc80390ee60c9201cc03913ba26d44c140399416008400680391bfa36bc4088d851ade32645c28c0b024602fc0448199176e0bb44c78d1f02e2179c16b8b41015e065419486e50a46198c2c58819099a157c04b87e314e604ec055830b014e0ccc5a58e1304c20dac1568daf1b0a35bc64c8b851816048c05f808903322edc0b8819506521b945a084cd18de282450584df03d61b2c26589230fc629cc09d80ab0616029c1998b4b021e384c4ea84ad1b1a0c545438077045e032c1398b4518b204f2062c9dd0b09025e291858b09961b042f089250a1a1502038c6630b1625044b489ab148224744dc80f703a500e66fe8daf001a282c01088111b0a35bc64c8b851816048c05f808903322edc176898f1a3e05c42f382d7168202bc0ca83290dca198c2c58819099a31bc69984df0b0a07ac42189d909961f8c539813b01560c2c0538333021e27546c68a870252352406781a102390086505800d133205a408a80c50c3e23ac2e389270abe075426c81c91b3200e422e87ab112a0a1c16782491246108c14d8c99170a302c09180bf011206645db8d1f02e20bb42668dfd1b5e28242f389411ade025c155836b03860b444138b3d015e065401086e500e226ec42788e280e336646c287e314e604ec055830b014e0ccc5a58e130c9a01c4152828309be00d429341c386d60d0c0bc850b09e6099c18e4097822a00e4505800d1332031422e87ab112a148c17684df03a2361464c8b851816048c05f8199176e347c6998b33050e171c49388eb0c3e0f740638169011205c42668dfd1b5e31bc50485e70abe35bc26c81c91b32025c21582d105f61b944138b3d17322cdc057801f10861f8c539813b01560c2c05383331696043c70989d5095a36345438129164608cc03885f31839025e505899902d22d044c48a0b1332171c491892711d6187c4a084e5135612e406981c3012e032a0eac9990b8e249c475845d0c3e21fc419805501a626ac36641c990f621cc0694115941600e417681c70a0d03165048039022a0b44062835e817b02f426441c789be14f20dac13b021e06ae0558333039105a64ee89b5130903161768a0b0abe0c84062827f01360a1c246411580722d041af80c585da282c4cc89410abe1364190823f04ea0b3c13f84e70a46143407b85ad050a097c48d87730ede1e2c491861480732824505800d133225042af8ba7082216244ee89d90a5e260403b84e5135600e430f85c711d6248c47f890d01a621fc26c81c3048e093444e8a45062e19343e180c4807300345058999130226ac27285890a5e01dc17784111b0a2e9c4ec89dd017632645c28c0b024602fc0448199176e347c0b882ed099a37f46d78c6f1412179c6b78ae70072199448085b7038a096c28e811505a204cc0ab8b99015e065419486e502d23634543822f108608cc6998c1d008606d418241158b1200341778a0b174e00e448081c5121e2b9c4cc898109ca10446c28c99170a302c09180bf011206645db8d1f02e213346fe8daf1412179c2af8d6f168204540578d33032a210c1948a870dca36340718a73027602ac18580a706662d2c0878e130a32275446888bd1b361ee4419892481a706ac02a80d28387282c2af84d90b5a21cc3b789b8836b209c2f941699bfa)))) (q (q (q (ReplayFast.packedGroup 6 0xb9c0c782ad02260ca4169836506d6161c021810d1b5e282c2af89990012036c03b895b047e139c3ba802709c600d468f822f150e36340718a73069e014c021836b05a60434250826106360c7c37d80eb01e202041ec40539c260aec41f8c0b193237f4266813b16960a3c3488c5904d100860078a0b033a36140068a07183e003c2f7801118da02b41738a0b0abe26644de80db13b200fc010403d907e302c64c8c59000500866d780ad1732179c029841d1ade20fc5c28095017e052c60580fb0326037c64c8bb706b227845928135057a0ca40388d8d01c629cc1a78d33021a282c2668d1f004200f40a4813f01e60ccc70980c9021238bc62c86790689014e6b7883f170a025405f814b181603ec0c980df19322edc1ac89e1164a04d415e832900e236340718a73069e34cc6fe84cd0276347c010803d00a500fe6a38d49058a033c4038ae7101605340ec81ba807b20fc6058c99170a31641724011801a281c086800f1416157c10a803d06d6010c0dc81fb0eea081402e8999033a26f428889dd13b2173438481df05ae1cec3a0858706ca08942d68abd03121794581822d097e00441bf403d801a281c41f8b85183e025405f814b181603ec0c980df19322edc1ac800f0bde316407f8b25026a08546c28daf1416157c6b782bd127e0ca401e800d140e003c49f8215021a282c2af80ad00da0fac3ba858f133200240ce89bd13ba276438481df0e761c6c38a871900ee0a4c43f84bf0ae100f64cc819d137a14444ee89d905ae206403a82e700e236340718a73069e01cc044893f1b0a36bc505855f0592384c07a803d007d022644183430e12223c38c8531121e137c2a140739bfa13340bb813b01560c2c0538333007a043a02ec36b140e085408682d3094a0fac080809d030605ec0e080e9020900fe0ac86ed099a06aa01ecd1f0041003e505800f14ed008e2af8606801f0d7c0078a0b004632645c2800d183e025405f8199176e281c41f8c0b01f6093c504807505ce063c044813518b231bc6c28daf1ade133401e82ad0086044c194803f0022384c68f805c807f003c0118c0b001a281c504807505ce00f41ad83531bfa347c6c28d6f19322e140068c1f012a02fc0448199176e281c41f8c0b01f6093c09a8a0900ea0b9c0c782ad02260ca46d786e5099a179c5cc8c5918de00fc1178441085e111c0948e13145e3634374826f02dd01766c2822f025236340718a73069e1ba4055830b014e0ccc0ac89d50b6a36646cd87f90d2221dc17a403d899a00345038a0900ea179c5cc8c99170a307c04a80bf011206645db883f01f6093c09a8c59042a31bc6c28daf1ade282c15e8071065236340718a73069e000c0a480ab0616029c199810f02b237f470982c900e6220c1438508800736144ea85b51b32366c3fc869110ee000a011ca0b12b6008c01e40038006095201ec00d140e282410a810d0b3e01d41738c99170a307c04a80bf011206645db883f181603ec12781351b0a36bc6b784cd00ba347c156803d0086065401f822f150e21c41948dfd1b1a1f8c00889d50932384c07b4075821a026c5a083fb05a2172a02ecd851ade32645c2800d183e025405f808903322edc503883f181603ec12781351a3e0654194816b141231640988daf14e60d3c2668c6f17320b9c2f3825100e21a446c680850b6a04fc0a481aa807f36146b78c99170a003460f8095017e02240cc8bb7140e20fc60580fb049e04d40ca832914120854086859f1b5e1b9402e803d007e21c417387e3045e02ea02ecd851ade32645c2800d183e025405f808903322edc503883f181603ec1278135032a0ca46d786e502d6282410a810d0b3e31640988a73027602ac18580a706662d2c0878e1300ea03bc173825d00e2073a007c35f141600240068a07141201b43ba8a0b0abe043410a83eb0b1e089405687530bce0b9c5cc8c99170a307c04a80bf011206645db883f181603ec127813518b231bc6c28daf1ade26943d7823f00ee347c0118a290c220654134822f001e0ca434881af00ba363470980e30b6a29cc0ac834f0dda03cc34981f5007a2d0a042ca0b134a2e143498d991b361fe4042887d01a9030e1b28252816306c40d986d8815f008406380c480e334cc1204061910a04b44a0864b074e2314467820b16fe1fcc47f82471069003e10a809f12a6209c0748b0b0e05003650582fd141600344cc800f0a22205c06e879f0a0e137c10c4039968621c42f080d7165100866b78a0b13aa0fd4062400f86be282c0068999001e27744da8982801f32645c28c0b024602fc0cc8bb70bce282c2af800d1332282401c8115015e0294069818f011204d401080c3018e187c6d789411ade018440888171032361444a8d1f045e04a40ca81911b1a038c539834f001e012c164817900e228b2030cc99170a302c09180bf03322edc2f38a0b0abe26645048039022a02bc05280d3031e022409a861f004236bc4a08d6f0c7601841568113016226ec42788d711c604640fe8209044502c66b78d85065200346c2895b162e030c063846b083a282c4cc855f1ade347c155822f02522d0c6c6821113aa12641a7814901560bb4457861106420c2c053833302b2032c7094061801a282c12580391416157c4cc8a09022a302c64c800d007202940108daf0bce02bc0698d1f020d) (ReplayFast.packedGroup 6 0x30742f38c6f031a35bc03881ed031e00846c28d8d01f229cc6998aad017e316404780370b260b641ac813503220d3c0928c9900160104709804d000e046c0438529129a26642af80451396005a029c87d10ee0352026c1591bfa133411c4041800e002450380870a5225344cc855f00820b5c4c288d3009a21d410d836506422ad2026c0070236104c201802b06ca256a020c0070012281c08d80870a5225344cc855f008a21d400b400b98b2002a00bcdaf170a281c5048b99183a179c637818d1ade01c40f6818f004236146c680f914e634cc55680bf18b2023c01b859305b20d6409a8191069e00240928c991a3e00ec00e8691002e36bc5c28a0714122e6460e85e718de06346b7807103da063c0108d851b1a03e45398d33155a02fc62c808f006e164c16c8359026a06441a780070012046c0438529129a104c00d8007140e046c4cc855f1bfa0b2417683430afa086c1b281ad111e010200bce1302b21bb400b8047865e02a418580a7067a38bc2664045940e0d0c2be821b111e095c05c81ad029d006e6c28b85140e28245cc8c1d0bce31bc0c68d6f00e236340038009024a32646d78c5908060f147138d1f007600740878691046a0cb400bc6931b32366c41e87f910fa21dc076400b93aa0acc0014009801600241aa81e906be282c003897712b6151c0038953073e00ac0eb400b8012002c0028965000e07dc4b680ad022224fc15389131222240c0348017073a0e7c1c4847504ee254c24985c70afa28243d984e70456147c28389ea802f0d54003829f12ca25dc505855f02aa0d92005c00913c600244b28977000e07dc50380ad02362534169891312220a0425281a90066011404e809f09ba11e400580070826046c50382d3015a2534022809d013e137420182eb0abe05541af400b94160d52004c009000a002450387690b1a19843c0876080130d540048a0b00450026004800700160a740f4804305c5002e1aa8a0b132a133400380091ade34cc1538e13015a2e146058b37107e049c5cc85e7006e32641698daf1b0a06745048c6f049e347c0d48215033e11cc252807b00363164102809d013e014c26e8dfd053e11e4214802b15362eec12484c50146117406981cd00e203940b68d8d12f6307c4ea8047001500261aa8009141629da004c007002e0d540f48a0b06ca027404f84dd03ae00ac4d280090f5d005e1aa8a07193202b460e81bf1732001c0fb82810522316425281a9132e046c2f382d31b5e282c0ce800900a6347c6378dfd002e282c2af80070726075c0aa835e802f384c00b404184ae020c2744017940e361460e8099170a02fc01b814b01be302c0208bb702be35bc15e832914e60d3c50584cd009a0b84038801d1b1a1a4401d8149021e20ec717833d066a0c2c1518085002e1a4a029c007071209941d68478808f0d14717403b9ade02ba01ccd6f14162e145cc85e70a9900be07e87f3025604ba003c007000a049450340219a662ab40174019850a139c05b4007800e0d52008c7c1127e271401d400f8d8a0a12006c22f0251001e50580070496282c003800d140e003c008894713ba27645058811133226ec021855f015a0b4c1b581e90b0e02741b28abf02f2217c431884f0a1624d401089b90b8e0302008c007001a281c007810d141208541f5806d003604dc2c782050eea28240d48215141626642af8101003204841b281ff00220eba010c6d9016202343cb80468023108c20e85c6801f00345038007001e282c49680ad05b624b2007c00d140e001c505824b1412157c036877508220364259826c800f003c003801107721dc4505855f13320c3c00c8511102e263c28380c280330dac50582d30012161c1b280768023003c00383b91416266400c800f141606744ec89dd000e24fc1dc800908a601e426f8a57028a1ef40088b908033144403c898e80230c3c4cc87710abe173456683231579001e00785ef1b0a36bc5c280bf001a307c04a814b140e282c2af8d6f1932302c41f810d01f6064c5db801118da27845928021133206744ee89d90a220b5c5a08b9905ce179c06d818f00ba0ab41b5804b0226161c1b28179000e00643f1803914e62a1c4fa8daf140e20fc5c28c1f012a02fc0a58c0b01f6064c06f8c99176e0d644f08b25026a0b9c0c782ad02260ca41be835b06d613340a480ab0616029c1998159027e384c220818100a6281c08686790426083c2ba40538d2631643488d1f04d1001e6b7800d140e20fc5c28c1f012a02fc0a58c0b01f6064c06f8c99176e0d644f08b25026a063c08983291416157c6fe86e500a632645c2883f181631640034053950e36340718a7300a627546cd827102fa208c4dc807280bb0084008800f1416266428882d71682036c2f3800d05ce2e64503883f170a307c04a80bf0296302c07d819301be32645db83590bde31b44f08b25026a04346c28daf1ade0af403883291b1a038c539834f004e014c266814901560c2c053833302b204fc709841d1332157c03e810900b900e664c8b85183e281c41f8c0b18b2001a00cc41d0072006433c4073899e16e202ec6911759014e6fe84cd0369009e41f8c0b19322e1462c8002804300840f4809d1b0a35bc0068a07107e2e1460f8095017e052c60580fb0326037c64c8bb706b2003c2f7801118da27845928135015a)) (q (ReplayFast.packedGroup 6 0x31642f382c3170a326450382e1003a36146b786911b5e06fc050803b001226642af8819001604fc0238e1300aa22cc11b4017802e11f41b2835306b61dd4100801f1332157c0038413095a0e042018265078a0f4c2128431012609241d682f909ee0b5c122819b008a06dc18c401f9c26056402386930016263c0ef809680371dc44cc855f0b1e01dc1af4017800e281c08d8009013e0274164805b1c2600ac0ac8047047a1a4c00b807f0b29002e60e8a070bce2e6462c8693056a0212001cb85017e31640478b990bce00dc2c982d918de1f14161816306b2282460e81bf140e000400489e31932028409a8007122236bc2098d851bfa13341768d1f000626643b886130aae0c02001c16b1816000c17082ad06aa08bc15c8d6f032200343728d8d01f201cc539810f02920cdc18580a703c638bc41d8e13129e0e541cb8875043e012c04040039a66179c5cc8c5914122e1460e81bf140e00044f18c99014231bc1618c0b05c22ab401b87c5017e023c2c9816308c200842668007120626642db8dfd1b5e361400e82f71b1a03e453983551b0a31645c28b990bce00dc3e280bf011e164c16181631a66118455682d906b204d401081910dca04ec60e8a07001235bc01d8691021e0cdc18580a703c638bc19686931b32366c41e87f910fa0572000c0010012266417f897e800300240008999051625fa000cb850016001c002819d173220fc2f38c0b0216282463780bf18b2023c01b859319322edc6d78001183e0b9c001829d06aa010c6b782bd005a384c00d8025071a04e200dcd85170a2e642f38037017e3164047808b0b262edc09a8d6f065201f2001c00b000a302c00082e706aa36145c280bf18b2023c5cc85e7006e164c005800519322edc0ce883f0216063c6998aad011604d40108191183e31bc6d78d6f00e2363407c800314e60d3c68f8c1f0012001c0ce8c6f1412001464c883f18b236145c282510d22006c22a8e1302b21bb400f8046805b0dac003829d04c20c341cb868c804b001c088809f013a016c315802b047a209c0ee827c803f1a4c6cc8d9b0ff2014a00dc215000e04440048dfd009a13340878e13046a10d4012832d0aea039a000cb851732179c01b80bf18b2023c00580051932022c2c98bb70012067441f8c0b021604d44cc801b00020b5c4bf4001800a00241aa8d6f00860dac003829d08762e140ce8b99107e179c605810b166e282403d8087193236bc01b855f082636142c3834306be0d4c1ad809d0baa17c47098dfd05da347c0b5801f06521b9402484df000e0a7403d8413002a00b4000806b059e09fc15581eb168501263f18a73009a27546c6800d01a6320c0c584c5145e2b44231802d00d601bc155804880372e145cc85e7006e02fc62c808f0016001464c808b0b262edc004819d107e302c085813513320d5400d82d712fd006e6998b85001200140ce8b99107e179c605810b141236bc6c28d6f057a0ca402e80d3014a2cfc2d384f50cf21f8c539834f003627546c68a871a3e210a02ecd6f001200146d78d8500e2363407c8a73069e006c68f803a805b010c003829d0222104c182882700a2054c4af401b800e06745048087022226642af8413003601741c5838d098e254c016811f02ca0fda02ec007082601341768e130baa0c341a18641111e0a1c066401b800e044420983b511b200ac0b681731c26013411e80171122190200bc09f013a209c08b400b8012002c5038087077a1dc4294894d1332157c327828b06221acc0b482cb0d0a1f4443f83de801706745c280bf18b2023c5cc85e7006e164c16c8a07181607b41ac8a09183a31bc0c6813503e636bc6c28007024a3264170818f00160ab41b583551ade0af4048805d002e0b5416b808114f218ac709807c802f35bc0038009140e049464c8b85173230742f38c6f031a36bc6c28343013e027443a862b1c2637f4372807880172e145038b990bce302c0f68a09183a31bc0c68c5903e600240928c9905c2063c00380bf011e00dc2c982d906b204d46d789991b0a34cc0108aad03220d546b7801700e2069c6c6897f01f2002c539834f0036384c02680830c560a1c4c782ec810700240038a07024a2e145cc85e7183a302c6d78c6f193234cc62c81f314120b841aa8d6f1b0a06340388d8d0016006c70981ed031e008407c8a73155a02fc04780370b260b641ac813503220d3c0ac86ed008e01344cc801712fe0b5c0d2811b0abe104c68f8265003a08f4348882712a61a4c016834306b60fdc1b68014807735bc0388d8d00750206003811b082600b404f85fd06ca02d203ecd6f001236146fe86e500f3347c0068d8d01f201cc539804c80e731646c289d50b6a36646cd883d0ff2089c348405d801204941aa836b000e046c4cc855f0826100c213843700560a64124805d05ae012c18e82590082027c13d833b041a080441386d7028101764cc897e80830dac18e8b3904b1006e004899906aa005c4bf8a0914ba069c003801b10ea29e454582870a11006e6d78b85140e28245cc8c1d0bce31bc0c683551ade01c40f6818f004236146c680f914e634cc55680bf18b2023c01b859305b20d6409a8191069e00244cc801712fe069c003811b0826100c00d802b1bfa08f408182ed0309005e0048999002e0b5c4bf4017801236bc5c28a071732) (ReplayFast.packedGroup 5 0x63c33c811308561f8c3728a730dd22d2c19b830b014e078c717883b13aa363468f800c80170d545c280bf18b20b640478b990bce00dc2c98003000a32645db815f1a66001c00480011b5e27744ec89031226244449f883f023626642af84131b0a35bc00589bd0bde037428882d70516205c6058b37009e088415e8329002a24fc2948785002618a40ba80bd096e1cf45c3800f01a1005660f82e700e2363407c8a7306fa006c22a8e1300d203d400a855f042a00941b2888306862af44428814802b31b401f802702b21bb40238d1f0071002e6b78b85017e316416c808f1732179c01b85930006001464c8bb702be001c00480011b5e240c41f811b1332157c2098d85141231bc03d82150f8a002c0018a09042a001c002811b1332157c2098015004a0d9444187d707be069c01a87050cfe27c40b381650bfa016a00aca090046005c1b2400b983e068c0b082bd0652002c22a80251c262a9c1b2888306a60d6c1f483df006a1c1433f89f118160b9c0c3801500e228bc3f18d8d04aa29cc01e869106fa0062005cd85170a02fc62c82d9011e2e642f380370b26001464c8bb702be35bc63787c50346058415e8329183e282410a8007001226642af84131bfa171c2db8023099a1b9417380711b1a03e40138a73021e052419b830b014e078c717883b1c26175418683651106190414382c1131e002a00dc55f000e104c2db87b304fe141c29281eb154a19b40e54019829205643498046802f001c00089031332171c2db84e705da276448989110006046c2af841300160b5c40c898f035a07ac2d68b29038a00643b7861700b223f427c400b89ce0854003807b023626642af841312b618ec190802b057e09d41ad84030b5a2ca401a877511060144276805f12a60d0419f8197071d000e00380010006244c14a4003800e000c000800b02360d544f18a09002e001c00180010016046c1aa8a0913c626642af8413013e0274315805b084e099414c8437049208f4413820d00820d0200bc36b000e157c209847d06ca012c1a1877512b60b541ef8265006a18ac14182971121002e504800b0002001c08d83551226278c5038529129a26642af87710516151400d847d06ca019c1ef867f0e05002e6058d850bce2e6462c8a09170a30740df8a070002278c64c80a1006e31bc3e280bf011e164c16181631a6611841708aad05b20d6409a80210322000c6d78529129a347c00e82f71b1a03e4539834f06aa30745048c6f173231642f382c3170a00244f18c99140e0b8400e8d851ade1a446d781bf014200ec4ee89d9000e244c08d89990abe13341768149002e30745048c6f1732))) (q (q (ReplayFast.packedGroup 3 0xcc07040038002281c00384d11222282c000899900ad00060008a0b06a900060018009000226642af800713c6244c4ec89dd06aa0dbc04d811b05fe0d940a884690a22260450489ab00ea045423e848d140e1dd401485290e1201840a34003800600240008999000e244448989030016010c00280dd0a22205c025801b013a17c2002c0070006002c14e800502362824006838d07160c12006c0090002000c0058043141200b4709821506aa35bc1568daf000e240c5c280bf18b2023c5cc85e7006e164c0028c99176e022c41f89991b0a37f42e38023099a302c0858135001a28240118355002e0d92006c2e7026e) (ReplayFast.packedGroup 2 0x1600380030826019400087c11112282c2af81a905be00140178b6d1416000400440058eea1da40364003800e000c503800512062444003894114162694000800b0b8e0bcc5ba400b8002282c05989a50abe104440882ed04fe2724286800987562afa002ca070006282c0008399000e0c4c00081bd0062)) (q (ReplayFast.packedGroup 1 0x4505824a8007001c0018005053a0e741cf895303d10016505800510220002002c0011416269449f8889000e000c2098065000a282403184530021) (ReplayFast.packedGroup 0 0x6ba0d540018a0b0002092a001c4150006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x808a40400900000240000a000000004000000288024000810200000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x808a40400900000240000a000000004000000288024000810200000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 j19 j20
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x808a40400900000240000a000000004000000288024000810200000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [45, 52, 59, 74, 77, 87, 91, 93, 122, 157, 159, 178, 181, 204, 207, 218, 226, 229, 231, 235, 243] 0x808a40400900000240000a000000004000000288024000810200000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · change Q7.OrbitH7.ext p d 46 ≠ false
    have hv : Q7.OrbitH7.ext p d 46 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 45) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j20.mpr trivial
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

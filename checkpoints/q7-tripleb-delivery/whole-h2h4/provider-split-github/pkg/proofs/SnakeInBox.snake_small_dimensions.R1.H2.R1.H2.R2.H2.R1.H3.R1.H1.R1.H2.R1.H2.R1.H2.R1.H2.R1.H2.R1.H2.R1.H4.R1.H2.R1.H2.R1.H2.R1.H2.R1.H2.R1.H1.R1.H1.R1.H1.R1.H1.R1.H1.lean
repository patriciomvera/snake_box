import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1d633c658c3)) (.fork (leaf 0xe21b435865) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1d239454869)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1f23646b899)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0x2023e4748b9)) (.fork (leaf 0x17e2dc53897) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1ae35469853)) (.fork (leaf 0xfe1dc39837) (leaf 0x120890))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x2023c4778e9)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1e6394718a3)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x10a163) (leaf 0xba1540e815)) (.fork (leaf 0x17e2dc5789f) (leaf 0x165ec4586)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1a233c6384f)) (.fork (leaf 0xf61d439853) (leaf 0xb956b236))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1622b45288d) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ba3546685d)) (.fork (leaf 0x16626c49883) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x2023c470881)) (.fork (leaf 0x1f62fc5d8ab) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1f61ec3583b) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1e62d459893) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1ee39c71867)) (.fork (leaf 0x1822844f821) (leaf 0x10d613424))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x2023c440871)) (.fork (leaf 0x1ce324638c3) (leaf 0x153876)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 91 [95, 83, 75] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(bitC h 48 0 4 (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 95 [91, 87, 79] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 93 [95, 85, 125] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 99 [100, 97, 115] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ba3446684d)) (.fork (leaf 0xe21bc3384f) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1f63ac718ab)) (.fork (leaf 0x1d62bc568ab) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1b634c6585b)) (.fork (leaf 0x19e2bc4780f) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x1f63ac6d87b)) (.fork (leaf 0x1722dc5a839) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1ba35469895)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xd159b244))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1f63dc798d3)) (.fork (leaf 0x1822c4568a9) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1ea3a472865)) (.fork (leaf 0x13e26c4781f) (leaf 0x132834))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1a632c61883) (leaf 0x1706d929e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1e2344678cd)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x11e88c))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1622bc5382f) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x2023846f8d9)) (.fork (leaf 0x1ae2dc4c897) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xce19431843) (leaf 0x2402803004003004)) (.fork (leaf 0x1fa2f45d8b5) (leaf 0x1606b9296))))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x18622c41803) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1ea2f45a895) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1d239c728a9)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1358ba))) (.fork (.fork (leaf 0xf21a432849) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1d232462889) (leaf 0x188f0a2ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(up h 125 [117, 109, 61] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 106 [105, 110, 74] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 97 [101, 105, 65] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 94 [93, 90, 126] (by decide)),(inc h 50 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 90 [94, 74, 122] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 100 [98, 116, 68] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x19a32c6284d)) (.fork (leaf 0xda1ac2682d) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1f63bc758e3)) (.fork (leaf 0x1d22a452889) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1f63746d8d3)) (.fork (leaf 0x19e2444788b) (leaf 0x1298a2))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x1fe3ec758db)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1b635c69893)) (.fork (leaf 0x104177) (leaf 0xcd593242))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x1ee3d479873)) (.fork (leaf 0x1e22c4578ad) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1e63ac718a3)) (.fork (leaf 0x3343685d09c1362484501a) (leaf 0x131832))) (.fork (.fork (leaf 0xea1a432825) (leaf 0x7a0ec1682b)) (.fork (leaf 0x2023045c8b1) (leaf 0x14e86c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x1e61cc31833) (leaf 0x11d80a))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1da3ac6686d)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1aa2d44a815) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x10915f) (leaf 0x5a034)) (.fork (leaf 0x1f62ec5589b) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1b235c63897)) (.fork (leaf 0x1021fc2f83f) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1ea2f45a8b3) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1662ac51883) (leaf 0x110619268))) (.fork (.fork (leaf 0x1d21c434867) (leaf 0x1ea3545a895)) (.fork (leaf 0x1ce35c678c7) (leaf 0x15587a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(bitC h 58 0 1 (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(low h 77 [78, 73, 69, 93, 109, 13] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 96 [92, 88, 128] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(bitC h 46 0 4 (by decide)),(filled h 25 (by decide))⟩,⟨(up h 93 [85, 77, 125] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 90 [89, 94, 122] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 99 [103, 107, 115] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xde19c2782f) (leaf 0xb5563234))) (.fork (.fork (leaf 0xca15424845) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1d62bc558a3) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1c23746d8d5)) (.fork (leaf 0x16228448889) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x1722d454839) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1ea3646a855)) (.fork (leaf 0xfe1ec3583b) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xe214427811) (leaf 0x1e638c59873)) (.fork (leaf 0x16e2d459893) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x1ce1dc34867) (leaf 0x1a233c2884f)) (.fork (leaf 0x1ca354628c3) (leaf 0x176ee62a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1c2344668c9)) (.fork (leaf 0xfa1d432855) (leaf 0x11f88e))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1de3ac738af)) (.fork (leaf 0x17e2bc5382f) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1e639c728e3)) (.fork (leaf 0x1722644b889) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x12222408809)) (.fork (leaf 0x1822fc5b89f) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1f23646b8d5)) (.fork (leaf 0x19226444809) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x10613d) (leaf 0x1d239c54869)) (.fork (leaf 0x16e2a4538a3) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x19e3346588b) (leaf 0x2b7)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 115] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 98 [97, 106, 114] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 95 [96, 91, 79] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 29 0 2 (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 101 [102, 103, 69] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1d633c6584b)) (.fork (leaf 0xda1ac3284d) (leaf 0x1de3ac678cb))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1f63b4758e3)) (.fork (leaf 0x1722a453889) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1f23646a8c9)) (.fork (leaf 0x19a2b44888d) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0x1fa3ec758db)) (.fork (leaf 0x1ee2dc53837) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x1e6354698c3)) (.fork (leaf 0xfe1dc33837) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x2023c4748b1)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1d639c71863)) (.fork (leaf 0x1b627c4d88b) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xea1b434865) (leaf 0xda19416825)) (.fork (leaf 0x17e2dc4f83f) (leaf 0x168eca29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1de33c6388f)) (.fork (leaf 0x1e61dc39853) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1da3ac728ad)) (.fork (leaf 0x17a2b45288d) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x1aa2644a893) (leaf 0x12d82a))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0x7)) (.fork (leaf 0x1762cc5583b) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1ee3646b8d3)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xb215429845) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1e62dc598a3) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1de39c53867)) (.fork (leaf 0x14e29451883) (leaf 0x10e615428))) (.fork (.fork (leaf 0xd219c32829) (leaf 0x1da3345688d)) (.fork (leaf 0x1ae33c638c3) (leaf 0x154878)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 91 [83, 123, 27] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 95 [91, 79, 31] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 93 [89, 85, 29] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 107 [108, 105, 123] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 99 [97, 103, 107] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x19a3144684d)) (.fork (leaf 0xde1ac3382f) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1d638c5586b)) (.fork (leaf 0x1762b45588b) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1f636c6585b)) (.fork (leaf 0x1a224447889) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x2023f47d8bd)) (.fork (leaf 0x1f22e45b899) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x1ba3646a895)) (.fork (leaf 0xfa1ec3583b) (leaf 0x123816))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1e22c456891) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x10960b414))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0xde19c27847)) (.fork (leaf 0x1aa324628c3) (leaf 0x1736df2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1e2344678c9)) (.fork (leaf 0xfa1d439855) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1e23bc738af)) (.fork (leaf 0x15e2ac5388f) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x2023846c8d1)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x12f82e))) (.fork (.fork (leaf 0xd619431823) (leaf 0x11620c05803)) (.fork (leaf 0x17a2d45683d) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x13224444809) (leaf 0x12789e))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x1da3ac568ab)) (.fork (leaf 0x3a06c0d019231862048) (leaf 0x18c7112ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 19, 59] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 98 [97, 100, 106] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 94 [90, 86, 30] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [29, 14, 94] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(low h 100 [99, 98, 104, 108, 116, 36] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1da344668c5)) (.fork (leaf 0xfa1b43282d) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1f63bc758ab)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x1be36c6989b)) (.fork (leaf 0x15e27c4788b) (leaf 0xeadce252))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x1f63cc758bb)) (.fork (leaf 0x1822e45b8b5) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1e635c69853)) (.fork (leaf 0x1021e43b875) (leaf 0xcf597242))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1622bc54831) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x10a133) (leaf 0x1ea3a4728e3)) (.fork (leaf 0x14227c4d897) (leaf 0x105e04406))) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0x7e0ec1b833)) (.fork (leaf 0x19631461883) (leaf 0x16ced229c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1da394668ad)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1be35c6789f)) (.fork (leaf 0x16e2644b893) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1021842f821) (leaf 0x73066)) (.fork (leaf 0x3e85f0bc1762c85509a) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1ee35c698c7)) (.fork (leaf 0x2022043c861) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x16a2a4528a3) (leaf 0x11161b268))) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1b232463889) (leaf 0x185703604)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 117 [119, 125, 85] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 24 0 4 (by decide)),(up h 114 [113, 116, 122] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 97 [98, 101, 65] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(filled h 50 (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 125] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 100 [99, 108, 68] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1021c437869) (leaf 0x11b806))) (.fork (.fork (leaf 0xce12423843) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1d62bc5582b) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x13625449883) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x2023fc78881)) (.fork (leaf 0x1f62f45d89b) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xf61cc2d83b) (leaf 0x124898))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1762d459893) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1de3a4738a7)) (.fork (leaf 0x14227c4c821) (leaf 0x10c611266))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x20238440861)) (.fork (leaf 0x1ca354668c5) (leaf 0x152874)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x105115) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xf21dc39867) (leaf 0xc758730c))) (.fork (.fork (leaf 0xa21342580d) (leaf 0x1de39c678af)) (.fork (leaf 0x17e2bc4782f) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1d6394718c3)) (.fork (leaf 0x1b22644a889) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1fe2fc5d8b7) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1c23646b899)) (.fork (leaf 0x13623c45883) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1722dc4b837) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1d61ac3182b) (leaf 0x1da394668c5)) (.fork (leaf 0x1d636c668cb) (leaf 0x2bf)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 93 [94, 77, 125] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 98 [102, 106, 114] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 2 (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 6] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 95 [93, 91, 127] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 91 [92, 75, 27] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 53 [49, 21, 117] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,⟨(up h 101 [102, 109, 117] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1b633c6588b)) (.fork (leaf 0xe21b43582d) (leaf 0x1ba36c668cb))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1f63bc768eb)) (.fork (leaf 0x15229c52889) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x2482901a02c05009411004) (leaf 0x1b235c4c859)) (.fork (leaf 0x19a2444688b) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x17e2dc4b837) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b806) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1ee1dc39867) (leaf 0xca58d240))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x2023c4778b1)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1d639c718c3)) (.fork (leaf 0x1b627c4d893) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0x13e25c0f817)) (.fork (leaf 0x17e2dc5783f) (leaf 0x1686c929a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1de3446788f)) (.fork (leaf 0x1e61d439833) (leaf 0xba56d236))) (.fork (.fork (leaf 0x107147) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x17a2c45688d) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x3485909a12c25049812) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0x5)) (.fork (leaf 0x17e2ec4d83b) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x102a03) (leaf 0x12581a))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1762dc59893) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1ce38c53867)) (.fork (leaf 0x340380600a113c27048020) (leaf 0x10de14426))) (.fork (.fork (leaf 0xf21a433865) (leaf 0x2023f44087d)) (.fork (leaf 0x1ce33c648c7) (leaf 0x17def42a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 26, 2, 82] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 15, 3, 27, 43, 75] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 95 [91, 87, 31] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 93 [95, 77, 29] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(low h 80 [79, 78, 72, 96, 112, 16] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 99 [100, 103, 115] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1da3446684d)) (.fork (leaf 0xfe1bc35867) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1d638c658ab)) (.fork (leaf 0x1762b4558a3) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1f636c6985b)) (.fork (leaf 0x14224447889) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x2023f47d8ed)) (.fork (leaf 0x1822e45b899) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1aa34c62895)) (.fork (leaf 0xfa1ec3985b) (leaf 0xd259d338))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1ee3cc718b3)) (.fork (leaf 0x1622b454831) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1ea39462865)) (.fork (leaf 0x17e27c4b81f) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0xda19426845)) (.fork (leaf 0x388690ca18c31061842) (leaf 0x1508f0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1a233c66851)) (.fork (leaf 0xf21d439855) (leaf 0xc357f23c))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1e23bc758af)) (.fork (leaf 0x1622bc4782f) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x2023846e8d1)) (.fork (leaf 0x1ae27c4b893) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1822f45a8ad) (leaf 0x160eba572))))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x18624c41803) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1d21e434865) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1d234464889) (leaf 0x1578fe)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(up h 121 [123, 113, 89] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(low h 97 [98, 99, 101, 105, 113, 33] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 94 [96, 90, 86] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 100 [104, 116, 68] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ba3346584d)) (.fork (leaf 0xe21b43282d) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1de3ac7186b)) (.fork (leaf 0x1d22c454889) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1f63746d85b)) (.fork (leaf 0x19e27c4888f) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1e635c698c3)) (.fork (leaf 0x10a177) (leaf 0xce595242))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x1f63d4798d3)) (.fork (leaf 0x1822c4578a9) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x103133) (leaf 0x3c43c8730e41c630851062)) (.fork (leaf 0x10d19b) (leaf 0x105603262))) (.fork (.fork (leaf 0xd219422825) (leaf 0x1622b41882d)) (.fork (leaf 0x3045f0bc1702c050040) (leaf 0x16bed029c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xbf57723a))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1e23b4668ad)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x1be36c6789f)) (.fork (leaf 0x10e195) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x10c15f) (leaf 0x6b056)) (.fork (leaf 0x1f62ec5583b) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0x2022043f879) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xb215422815) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1ea2d4598a5) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xf21a433829) (leaf 0x1be35c4f897)) (.fork (leaf 0x19231c62889) (leaf 0x184f022aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(bitC h 58 0 4 (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 24 0 1 (by decide)),(low h 113 [114, 115, 121, 97, 81, 49] (by decide))⟩,⟨(bitC h 12 1 0 (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 96 [95, 94, 92, 88, 80, 32] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(bitC h 46 0 5 (by decide)),(filled h 42 (by decide))⟩,⟨(up h 93 [85, 125, 29] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 90 [89, 82, 122] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 100 [99, 98, 68] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1de1bc3382f) (leaf 0xb6565234))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1d62ec578ab) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1a22c448889) (leaf 0xf15db256))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x2023fc778df)) (.fork (leaf 0x1722d44c839) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1ba3544a855)) (.fork (leaf 0xf61cc3585b) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xe214426849) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x16e2d459833) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1d239c718a7)) (.fork (leaf 0x1822844f899) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xea1cc2a853)) (.fork (leaf 0x1ca334648c5) (leaf 0x1776e72a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600a804) (leaf 0x1c234466891)) (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x2943283504e09812c2100a) (leaf 0x1fe3bc758af)) (.fork (leaf 0x15e29c4782f) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1ce394718a3)) (.fork (leaf 0x1422644a889) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x15222414809)) (.fork (leaf 0x17e2ec5b8af) (leaf 0x1646c1580))))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1b235c6a859)) (.fork (leaf 0x11e23445883) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1e23a4728a9)) (.fork (leaf 0x16e2bc548a7) (leaf 0x13683c))) (.fork (.fork (leaf 0x1d61ec35863) (leaf 0x1f63cc5d8b3)) (.fork (leaf 0x1b6334658c3) (leaf 0x2bb)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 98 [100, 102, 114] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [12, 14, 2, 26, 42, 74] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 53, 5, 101] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 95 [93, 91, 87] (by decide)),(prev h 51 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 53 [49, 61, 117] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,⟨(up h 101 [102, 97, 109] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1d636c6588b)) (.fork (leaf 0xfa1b43584d) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1da3ac7186b)) (.fork (leaf 0x1622a452889) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1b23544c859)) (.fork (leaf 0x13e2444788b) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1b635c698c3)) (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0x121812))) (.fork (.fork (leaf 0xa213c25847) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1822c4578ad) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1e639c718a3)) (.fork (leaf 0x1b62ec4d893) (leaf 0x103e00260))) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0xde19c17827)) (.fork (leaf 0x2023045e8b9) (leaf 0x1696cb29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x19e31c4784f)) (.fork (leaf 0xe618c29833) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x15a2944682d) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x16a25449815) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0x4e01c)) (.fork (leaf 0x1762cc4d83b) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1be3646b897)) (.fork (leaf 0x1021fc3b83f) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xba15429845) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1e62ec598a3) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x15629c51883) (leaf 0x1348b8))) (.fork (.fork (leaf 0xe21a433849) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1ce35c638c3) (leaf 0x1816fb2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 35] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 96 [94, 92, 128] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 93 [89, 77, 29] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [25, 61, 93] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 99 [97, 107, 115] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1ba3344684d)) (.fork (leaf 0xde1ac2782f) (leaf 0xb4561234))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1f63ac5586b)) (.fork (leaf 0x1d62b45588b) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1f636c4d85b)) (.fork (leaf 0x16224446889) (leaf 0x12b826))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1822e45a899) (leaf 0x155ea4290))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1b235462855)) (.fork (leaf 0xfe1ec3985b) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xe214427849) (leaf 0x1f63cc59873)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xee1a433847) (leaf 0xbe16c2784b)) (.fork (leaf 0x1aa334628c3) (leaf 0x151872)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1c234467891)) (.fork (leaf 0x1ea1d439865) (leaf 0xc4d82302))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x17e2bc5588f) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x13225c4a889) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xe619431823) (leaf 0x14620c11803)) (.fork (leaf 0x1822fc5d89f) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1c23646b8d5)) (.fork (leaf 0x19224444809) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1f23a473869)) (.fork (leaf 0x1ca2d452825) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1d61b43584b) (leaf 0x1f63ac5d8ab)) (.fork (leaf 0x1b633c668cb) (leaf 0x2b3)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 11, 59] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 35] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 98 [97, 102, 106] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 95 [96, 93, 79] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 53 [54, 37, 117] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,⟨(up h 101 [102, 103, 109] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1a23346284d)) (.fork (leaf 0xe21bc35867) (leaf 0x1f63cc758e3))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x1de3ac5586b)) (.fork (leaf 0x1762bc568ab) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1be36c4d85b)) (.fork (leaf 0x19e2bc4788b) (leaf 0x12a824))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1722dc5a899) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1e636c69893)) (.fork (leaf 0x1021e43b859) (leaf 0x122894))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1e22c457891) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1ea39471865)) (.fork (leaf 0x1be2844f89b) (leaf 0x106e06262))) (.fork (.fork (leaf 0x1ca1b432845) (leaf 0xf61cc1d833)) (.fork (leaf 0x19631c61883) (leaf 0x16f6d729e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1a233c668c9)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x16e27c4c897) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x2102202402803004)) (.fork (leaf 0x1822f45d8ad) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0x12622c41803) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x1ea3945a875)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1f23a4738e5)) (.fork (leaf 0x16a2b4528a3) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xe21a432829) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1a232462889) (leaf 0x1568fc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 79 [80, 77, 111] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 114] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 97 [99, 101, 65] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 94 [93, 96, 86] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 20] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 100 [98, 104, 68] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1de344678c7)) (.fork (leaf 0xee1d439863) (leaf 0xb8569236))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1d62ec5588b) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1a625449883) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x2023f478881)) (.fork (leaf 0x1f62f45d83b) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xf61ac2d83b) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1e62d4598a3) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1d239c53867)) (.fork (leaf 0x1c22844f891) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xea1cc32863)) (.fork (leaf 0x1ca33462845) (leaf 0x17a6ed2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xf21dc33837) (leaf 0xc8589310))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x1de33c5786f)) (.fork (leaf 0x1de2bc4782f) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1d639471863)) (.fork (leaf 0x1b22844c889) (leaf 0x1308b0))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1fe2fc5d8af) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1f23646b8c9)) (.fork (leaf 0x15626c45883) (leaf 0x1288a0))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x2023e47a8d9)) (.fork (leaf 0x1ee2fc5b8b3) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1f23a472869)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1d61ac2582b) (leaf 0x1be35c678c7)) (leaf 0x1d63346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(up h 93 [94, 125, 29] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 98 [102, 114, 34] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 95 [93, 87, 127] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 91 [89, 95, 123] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 53 [37, 21, 117] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1d636c678cb)) (.fork (leaf 0xe21b43584d) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1de3b4758e3)) (.fork (leaf 0x16e2bc53827) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1f23646b859)) (.fork (leaf 0x15a2444688b) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xba16c2984b) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1ee2fc5b8a7) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1b6354698c3)) (.fork (leaf 0xee1cc33837) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0xda1342580d) (leaf 0x2023c4778d1)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1e63ac738e3)) (.fork (leaf 0x17627c4d893) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x1ca1d432863) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1fe2fc5b8af) (leaf 0x14d86a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1be3446788f)) (.fork (leaf 0xea1cc29833) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1da2c4568a5) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1a626c49883) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x2023c460881)) (.fork (leaf 0x1f62fc5d89b) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1f61ec2d83b) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1762dc598a3) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x1ce38c638a7)) (.fork (leaf 0x1c22844f821) (leaf 0x10de14266))) (.fork (.fork (leaf 0xe21a433865) (leaf 0x2023e440879)) (.fork (leaf 0x1ae33c648c7) (leaf 0x1538f6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 91 [95, 83, 123] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 6] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 114] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 95 [91, 87, 127] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 93 [95, 77, 125] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [31, 25, 21] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 99 [100, 103, 107] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1da3446688d)) (.fork (leaf 0xe21bc3382f) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1f63ac7186b)) (.fork (leaf 0x15e2b45582b) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1f636c6989b)) (.fork (leaf 0x12223c46889) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x10ea1b)) (.fork (leaf 0x1822e45b8a9) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1ea354698c5)) (.fork (leaf 0xfa1ec3986b) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1f63dc79873)) (.fork (leaf 0x1e22c4568a9) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1ea3b472865)) (.fork (leaf 0x17e27c4d81f) (leaf 0x1328b4))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x20230440841)) (.fork (leaf 0x1c634c61883) (leaf 0x150870)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1a233c66891)) (.fork (leaf 0xf21d439865) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x1e23bc758cf)) (.fork (leaf 0x17e2c45782f) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x2023846e8d9)) (.fork (leaf 0x16e27c4b893) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xce19431823) (leaf 0x640a813024043084)) (.fork (leaf 0x1fa2f45d8ad) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x14624c41803) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x1f23dc798b7)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1d239c72869)) (.fork (leaf 0x16a2b4548a5) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xf21a432829) (leaf 0x1de39c578a7)) (.fork (leaf 0x1b234464889) (leaf 0x15787e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 106 [105, 98, 122] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 97 [105, 113, 65] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 94 [93, 86, 126] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 100 [104, 108, 68] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1da374668cb)) (.fork (leaf 0xe21b43284d) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x1de3ac718ab)) (.fork (leaf 0x1722c454889) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ba36c6985b)) (.fork (leaf 0x15e27c4888f) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x14f69752c))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1b635c69853)) (.fork (leaf 0x106a0b) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x1f63d4798e3)) (.fork (leaf 0x1622bc56831) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x2642c8390360680cc11012) (leaf 0x1e63ac71863)) (.fork (leaf 0x3343685d09e13826c4901a) (leaf 0x1318b2))) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0x7e0ec1782b)) (.fork (leaf 0x202304588a1) (leaf 0x14e8ec)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1e61cc29833) (leaf 0x11d88a))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1e23b4728ad)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x3283504e09812a24842014) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x10aa13) (leaf 0x6a054)) (.fork (leaf 0x1762ac4d83b) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1ee3646b897)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x1f23d4728b5)) (.fork (leaf 0x16a2cc52895) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1c62cc51883) (leaf 0x110619430))) (.fork (.fork (leaf 0xf21a433849) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1ae33c63847) (leaf 0x1558fa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 102 [101, 110, 118] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 25 [26, 27, 17, 9, 57, 89] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(low h 77 [78, 79, 73, 93, 109, 13] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 96 [88, 80, 128] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 106, 10] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(filled h 41 (by decide))⟩,⟨(up h 93 [85, 77, 29] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 99 [103, 107, 35] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1de1bc3384f) (leaf 0xb5d64234))) (.fork (.fork (leaf 0xca15426845) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1762bc5588b) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1a228448889) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x1f22e45a899) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1b23544a855)) (.fork (leaf 0xfe1ec2d83b) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1ce1a433827) (leaf 0xba16c2a853)) (.fork (leaf 0x1aa334648c5) (leaf 0x176ee65ca)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1e2344668c9)) (.fork (leaf 0x1ea1d432855) (leaf 0xc658523e))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1de2bc5388f) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1ce394718c3)) (.fork (leaf 0x1b22644b889) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x1322240c809)) (.fork (leaf 0x1822fc5789f) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1b235c6a899)) (.fork (leaf 0x1922a444809) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x17e2e45b897) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x115623444))) (.fork (.fork (leaf 0x1d61bc3582b) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x19e3346584b) (leaf 0x2b9)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [11, 59, 91] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 19, 115] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 98 [100, 102, 106] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 87 [83, 71, 119] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 95 [96, 87, 79] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 53 [55, 21, 117] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 101 [102, 103, 37] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1d636c658c3)) (.fork (leaf 0xda1ac3282d) (leaf 0x1f63ac6d8cb))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1da3ac718ab)) (.fork (leaf 0x1d22a453889) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1b235464859)) (.fork (leaf 0x19a2b44680d) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x1e635469893)) (.fork (leaf 0x1ee1dc33837) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x2023c4688b1)) (.fork (leaf 0x1622bc568a9) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1e639c718c3)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xda1a432845) (leaf 0x15a29416825)) (.fork (leaf 0x1fe2fc5789f) (leaf 0x168eca592)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1de33c6384f)) (.fork (leaf 0x1e61dc39833) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1da2b45288d) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1aa2d44a893) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x87)) (.fork (leaf 0x1f62ec5989b) (leaf 0x15ceb2294))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1021fc3b85f) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1e62dc59893) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1ee39c53867)) (.fork (leaf 0x1c629451883) (leaf 0x134838))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1ce33c638c3) (leaf 0x1548f8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 95 [87, 79, 127] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 93 [89, 77, 125] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 99 [97, 103, 115] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1da3746684d)) (.fork (leaf 0x1de1bc35867) (leaf 0x11a804))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1f63ac6586b)) (.fork (leaf 0x1d62ec568ab) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1b632c4d85b)) (.fork (leaf 0x14224446889) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1822e45a8a9) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1b235462895)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x123896))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1f63cc69873)) (.fork (leaf 0x1622b448831) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0xba16c2684b)) (.fork (leaf 0x1ca324628c3) (leaf 0x173ee02a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1a233c64851)) (.fork (leaf 0xea1cc32855) (leaf 0xc4581300))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1e23bc678af)) (.fork (leaf 0x15e2ac5382f) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x202384688a1)) (.fork (leaf 0x1ae2dc4b817) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xe619431843) (leaf 0x12620c09803)) (.fork (leaf 0x1822fc5d8b7) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x15224444809) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0x1f23a4738a9)) (.fork (leaf 0x16a2b452825) (leaf 0x114621440))) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0x1de3ac578ab)) (.fork (leaf 0x19e334658c3) (leaf 0x18ff1862e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 19, 91] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 98 [97, 100, 114] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 95 [96, 93, 91] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,⟨(up h 101 [102, 103, 97] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1a23346288d)) (.fork (leaf 0xda1942682d) (leaf 0x1de3ac738e3))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1f63bc7586b)) (.fork (leaf 0x15e2b4558a3) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1f637c6d85b)) (.fork (leaf 0x19e27c4788b) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1f63cc7587b)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1e636c698c3)) (.fork (leaf 0x1021e43b869) (leaf 0x122814))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1822c457891) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x16e0e41b833) (leaf 0x1d239471865)) (.fork (leaf 0x14227c4d88f) (leaf 0x106605262))) (.fork (.fork (leaf 0xea1b432845) (leaf 0xee1cc1b833)) (.fork (leaf 0x1a631461883) (leaf 0x14f8ee)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1da3945686d)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1be35c6785f)) (.fork (leaf 0x1ae2644b893) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x79072)) (.fork (leaf 0x1822f45d8b5) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1ae34c63897)) (.fork (leaf 0x20220438861) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1722d452895) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x11161b434))) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x1f636c5d89b)) (.fork (leaf 0x1d232463889) (leaf 0x15687c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(up h 125 [121, 117, 61] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 91] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 34] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 97 [98, 105, 65] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 94 [93, 96, 90] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(up h 100 [99, 116, 68] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xb7d68236))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1d62ec558a3) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1ba36c6685d)) (.fork (leaf 0x16625449883) (leaf 0x12c828))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x2023fc60881)) (.fork (leaf 0x17a2ec4d83b) (leaf 0x1596ab292))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1f61ec3985b) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xb615429813) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x7a0ec1982b) (leaf 0x1ee3a473867)) (.fork (leaf 0x1822844f891) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0xd219c32863)) (.fork (leaf 0x1aa33462845) (leaf 0x1528f4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x109115) (leaf 0x1ae354698c3)) (.fork (leaf 0xf21dc39837) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0x1de39c6786f)) (.fork (leaf 0x1de2fc5782f) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1d6394718a3)) (.fork (leaf 0x1722844c889) (leaf 0x130830))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xba1340e80d)) (.fork (leaf 0x17e2ec5789f) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1c23646b859)) (.fork (leaf 0x15623c45883) (leaf 0x128820))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x1ee35c5b877)) (.fork (leaf 0x17e2dc59897) (leaf 0x14b68f28a)))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1f23a4728a9)) (.fork (leaf 0x16e2bc538a3) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1d61ec3584b) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x1b63346588b) (leaf 0x63e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 93 [94, 77, 29] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 25, 21] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 98 [102, 106, 34] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 4 (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 95 [93, 87, 79] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 91 [89, 95, 75] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 53 [61, 37, 117] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 101 [102, 109, 69] (by decide)),(finish h)⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1d633c6588b)) (.fork (leaf 0xfa1b435865) (leaf 0x1da3ac668cb))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1de3b47586b)) (.fork (leaf 0x1622a453889) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x1c23646a8c9)) (.fork (leaf 0x19a2b44688b) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xf61742d84b) (leaf 0x1fa3ec798db)) (.fork (leaf 0x16e29c4b837) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x1b635469893)) (.fork (leaf 0x1ee1dc39837) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x2023c4748d1)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1d639c718a3)) (.fork (leaf 0x17627c4d88b) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x1ca19431825) (leaf 0x14227c1081f)) (.fork (leaf 0x1fe2fc5b89f) (leaf 0x1686c9590)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1a233c4784f)) (.fork (leaf 0xee1cc29833) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1da2c45688d) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1c237c6d89f)) (.fork (leaf 0x16a2644a893) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x85)) (.fork (leaf 0x1f62fc5d83b) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1b235c698c7)) (.fork (leaf 0x104a07) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1de39c638a7)) (.fork (leaf 0x10e1a1) (leaf 0x10e615266))) (.fork (.fork (leaf 0xd219c32849) (leaf 0x2023fc4087f)) (.fork (leaf 0x1ce35c648c7) (leaf 0x17e6f52a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 61] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 95 [91, 79, 127] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 93 [95, 125, 29] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(bitC h 15 1 0 (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 99 [100, 107, 115] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1a23344684d)) (.fork (leaf 0xde1ac3384f) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1d638c6586b)) (.fork (leaf 0x1d62b4558a3) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1b634c4d85b)) (.fork (leaf 0x16224447889) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x2023f47d8dd)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1aa34c4a855)) (.fork (leaf 0xfa1ec3983b) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1822c456891) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x10960b264))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0xea1942a845)) (.fork (leaf 0x19a324628c3) (leaf 0x172ede2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1c2344678c9)) (.fork (leaf 0xfa1d439865) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1de2c45782f) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x2023846e8a1)) (.fork (leaf 0x1ae2dc4b893) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xd619431843) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1fa2f45a8ad) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x18628c41803) (leaf 0x12781e))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1e23a473869)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x1622bc568ab)) (.fork (leaf 0x1d236464889) (leaf 0x18bf102ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 98 [97, 100, 102] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 94 [90, 86, 126] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 100 [108, 116, 68] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x19a32c4684d)) (.fork (leaf 0xfa1b43284d) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1f63bc758cb)) (.fork (leaf 0x1d22e454889) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x19e2bc4888f) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x1f63cc758db)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1e635c69893)) (.fork (leaf 0x10c177) (leaf 0xced96242))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x1f63d479873)) (.fork (leaf 0x1e22c4578a9) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x108133) (leaf 0x1131e3)) (.fork (leaf 0x11419b) (leaf 0x105e04262))) (.fork (.fork (leaf 0x1ca1a432845) (leaf 0x1622bc1882f)) (.fork (leaf 0x18e31461883) (leaf 0x16c6d129c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x13e2644b893) (leaf 0x12e82c))) (.fork (.fork (leaf 0x1021842f859) (leaf 0x72064)) (.fork (leaf 0x1f62ec4d83b) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1be35c69897)) (.fork (leaf 0x2022043e879) (leaf 0x12689c))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x17a2e45a895) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x15a2a4528a3) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1d21e434867) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1a232463889) (leaf 0x1857032aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 117 [119, 125, 101] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(bitC h 58 0 5 (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 24 0 3 (by decide)),(bitC h 48 1 3 (by decide))⟩,⟨(bitC h 12 1 3 (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 114] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 97 [98, 99, 65] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 93 [77, 125, 29] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 100 [99, 104, 68] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x108a0f) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1d62bc5588b) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x340580a012223846010) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x17e2f45d83b) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1aa3144a855)) (.fork (leaf 0xf61cc3583b) (leaf 0x124818))) (.fork (.fork (leaf 0xb615429843) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1762d4598a3) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x1d239c71867)) (.fork (leaf 0x1c22844f899) (leaf 0x133836))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xf61cc2d853)) (.fork (leaf 0x1ca354648c5) (leaf 0x1776e75cc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a03403005409004) (leaf 0x1e234466891)) (.fork (leaf 0x102175) (leaf 0xc758723e))) (.fork (.fork (leaf 0x10914b) (leaf 0x1de3ac678af)) (.fork (leaf 0x1de2bc5382f) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1e63ac728e3)) (.fork (leaf 0x1722644a889) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x19222424809)) (.fork (leaf 0x17e2ec5b89f) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1c23646b8c9)) (.fork (leaf 0x13623445883) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1ee2e45b8a7) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1e23a472869)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x1368bc))) (.fork (.fork (leaf 0x1d61ac3184b) (leaf 0x1ba354668c5)) (.fork (leaf 0x1d6334658c3) (leaf 0x2bd)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 93 [94, 95, 29] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 31, 25] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 98 [100, 106, 114] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 2, 26, 42, 74] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(bitC h 57 0 0 (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(bitC h 36 0 4 (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 95 [93, 91, 79] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 91 [92, 83, 123] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 53 [49, 37, 117] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 101 [102, 97, 117] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x19a32c6288d)) (.fork (leaf 0xfa1b43582d) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1f63b47586b)) (.fork (leaf 0x1722a452889) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1be3746d85b)) (.fork (leaf 0x15e2444788b) (leaf 0x129822))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x14ee9628c))))) (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x2ec3d83f0780ee1c82b036) (leaf 0x121892))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x1ee3d4798e3)) (.fork (leaf 0x1622bc56891) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xea1a432845) (leaf 0xee19c1b827)) (.fork (leaf 0x2023045e8a1) (leaf 0x1696cb594)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1e61cc31853) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1da3ac668ad)) (.fork (leaf 0x17a2b44682d) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1aa2d44c895) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x10615f) (leaf 0x4f01e)) (.fork (leaf 0x1f62ec5983b) (leaf 0x15d6b3564))))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x1021fc3785f) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x17a2d459895) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1c629c51883) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xe21a433829) (leaf 0x1de33c5788f)) (.fork (leaf 0x1ae31c61847) (leaf 0x181efc2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(low h 59 [60, 57, 63, 43, 27, 123] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(up h 121 [122, 123, 113] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 34] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 96 [94, 80, 128] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(bitC h 46 0 2 (by decide)),(filled h 14 (by decide))⟩,⟨(up h 93 [89, 125, 29] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 90 [89, 94, 74] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [21, 61, 93] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 99 [97, 107, 35] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xfe1bc3384f) (leaf 0xb4d62234))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1d632c5586b)) (.fork (leaf 0x1762bc558a3) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1a224446889) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x2023fc7d8df)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1ea3646a895)) (.fork (leaf 0xfe1ec3585b) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x1e638c69873)) (.fork (leaf 0x16e2d4598a3) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xee1a433827) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1ca334628c3) (leaf 0x1518f2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x1a233c48851)) (.fork (leaf 0xf21d432855) (leaf 0x11f80e))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1de3ac738cf)) (.fork (leaf 0x15e2ac4782f) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1d639c728e3)) (.fork (leaf 0x1422644b889) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x18620c21803)) (.fork (leaf 0x1822fc5b8af) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x15226444809) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x2782f03e04007a0d01601c) (leaf 0x1d239c64869)) (.fork (leaf 0x15e2a4538a3) (leaf 0x114e22442))) (.fork (.fork (leaf 0x1d61b43582b) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x1d633c668cb) (leaf 0x2b5)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 19] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 98 [97, 102, 114] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 95 [96, 91, 87] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 30 [32, 26, 22, 14, 62, 94] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 53 [54, 21, 117] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 101 [102, 103, 117] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1da374688cd)) (.fork (leaf 0xe21bc3584f) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1f63ac718cb)) (.fork (leaf 0x15e2b45588b) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1b634c6589b)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x15269d28e))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1ea3746a8d3)) (.fork (leaf 0x1021e43a869) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x1f63dc798e3)) (.fork (leaf 0x1622bc48831) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1ca38c62865)) (.fork (leaf 0x1be27c4d897) (leaf 0x107607262))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0x1722dc1c837)) (.fork (leaf 0x1c631c61883) (leaf 0x16fed829e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1c2344678cd)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x11e80c))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1da3345686d)) (.fork (leaf 0x1de2c4578a7) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1be35c4f85f)) (.fork (leaf 0x1ae27c4c897) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x610a212422843084)) (.fork (leaf 0x17a2ec5a8ad) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x14622c41803) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x1ea3545a875)) (.fork (leaf 0x1ea2e45a895) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1d239c728c9)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1b232462889) (leaf 0x1887092ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 97 [99, 113, 65] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 94 [93, 90, 86] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 90 [92, 74, 122] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 100 [98, 108, 68] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1a233c6388f)) (.fork (leaf 0x1e61dc3a873) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1e23b4758e5)) (.fork (leaf 0x17a2b45588d) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x13625c49883) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x2023e478881)) (.fork (leaf 0x1f62fc5d8b3) (leaf 0x159eac556))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1f61ec3585b) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xe615429843) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x16a2cc51833) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x1de39c718a7)) (.fork (leaf 0x14227c48821) (leaf 0x10d613266))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xee1cc33863)) (.fork (leaf 0x1ae324638c3) (leaf 0x17aeee2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1ae35469893)) (.fork (leaf 0xfe1dc39867) (leaf 0x120810))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x114a27)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1e6394718c3)) (.fork (leaf 0x1b22e44c889) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x2c43883906a0c818c21022) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1fe2fc5d89f) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1b235c64859)) (.fork (leaf 0x19626c45883) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0x2023e4748d9)) (.fork (leaf 0x1ee2dc598a7) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1d239464869)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x1de39c678c7)) (leaf 0x1b633c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 86 [85, 94, 70] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 93 [95, 89, 125] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 89 [90, 81, 25] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 21, 93] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 99 [100, 97, 107] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(conC h 9 (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(low h 49 [50, 53, 57, 33, 17, 113] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 95 [93, 79, 127] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 91 [89, 83, 123] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1a1c5e5868486b3241447f814a86af1fdc4c78a3286ab27944f48b66805b00b45a6435391c62d521a8c987130a048a1a3cd811b2d0cfe3d688c0866f1ecc0a5433591d22f5447140cf819e2d3a199c8c316a50cc63e8829e865f23a45eb88e6816f2d543e480b711cd0c9e2fd870a864b0f945b24323856220ca068cb4f0402034218fc5df0ba90c762fe89cc861b3e8c0ab8fa486032e640e942fd969e07f406842fb83f60aea17ccf711ee627bc0a542f7969e082406842f581a22d3a179c14b0f66230a178c7810f0a069a177c35f16ad032e5a78b8301950bb63108a3685d73ad476442e98c421fbc16842e79e52055479542e19f8a0b82172cb4f0402032a171c95916a90b261648fce85c30b247e642df92be2d5216ec61b0bfa09ea16dc5ad179616ba16cc7c311cd0b5e35b85d4857f2bd415f42d5829609443f587a710690b4e346868685a328dc60e8a34859f1a343488b66859b3dc41e58f72859720c4601882e85933f240ac8fca85831fbc3158a34857f180438542bd80e6048a15dc18503a10ae63108a3c856f024c0a542b58cfe2f9c34042b190be21845b342ad812a052a154c65317ce1942151c7c9109d0a7e4288c03109d08a61148b52852312f4261828b8c420a263f78a34850f15ac5aa428588b22d6a141c25904a60482140c14b04a21f0c42b427d8aa22d4a011cb5707460eac01183c7029108de1328236818b237c06288e484f7054435e85dd0ba909e608a83b484ef17f433f427582a2177431385d483b7076c5ce81d484c7239c60088e484bb1d943b38b6684a321740a5424f896e06340a181d0849b2024427424b86de09262418454848f250c4a78b66847323bc11c4245926e24c45b3424386520c4c120c2c3058a0482114c229117e08e6479814a846f0974090423589061214388423381aa035c0a4423195be2b2c22e422d90f621fc091422996a622ec07788be844f3fac7fd41a5834a38b2112c1a51c55088e0d28e28843f0694713421d834a389210dcd3d1a8d086669e8d44842f34f46a142139a7a3502108cd3d1a7d05ce0b98d38841f05cc69b420b82e634d20f2c1731a6507660b98d30830f061c68d41cf830e34620e4c1871a2d07160c38d148383061c689419d833a33020dec19d197d06de0ce8cbc836b067465d41918322328a0cbc197192506be0cb8c90835b320464241759902320a0b8cc7502e205d463341ab82e2318a0d3c0cb169d069671080011c45068668e85eb1a3d067e38e814a833324541968316832b081c300870c8327263c4c88122830f343c0a88d1082e734b43018d2e82d734745c58d1e82cb35243118d4a80173314005819b033a33dc0b28cb3198233440058cf919ae33820b2cce919ce32a45c28caa8017067c0d0819d1986066c65a8199194e065c64c819502d605cc0c3819302ca002c7fc8ff71851002e0058c3682cb059462241938326313a0c3c18718b905ce0b98c6c82d705ac63e4195832a322a0d0ccc519a9067e66b8ce482e305c4628814d18a505c60b88c54833b32dc0018cb8833706440cc8ca48323066c0ce819102ea05c463b8c7918e231946338c6118aa018c629419d9902321a0cdc197192906660cc8c81032a32220cccc97032f32340a78c8e832b05ac0c88c7a82d705cc0b58c6a82e7061c0b98c5a830f064c0c38c4c8327064c0ca8ff71fea309a0cac00b1869064e0b28c42832305ac0ba8c6882d705cc0b58c5882e7061c0b98c4a830f061c0c88ff51fe630920c8c00b1865061e0b28c4082eb05ac0b88c5682d705cc0b58c4882e705cc0ba8ff31fe2308a0bac00b186105ce0b28c3e82e305ac623817102e63fbc7f68c1e82e7002c616417182ca30ea0b5c16b02e23fc47f78c2082e3002c617416b987a05965a48c3880172d14615400980122f1c005415b80122f14005415980122f0c005415780122f04005415580122ee4005400780122e8c0054005800a2ddc0034003800a2dcc003400180022dbc001415180022db4001414f80022dac001414d80022da4001414b96962d1c5b1414996922d145b04123968e2d2c5af4121968a2d245ae411f965e002a08ecb010015046e57f800a82332a2c00541179512002a083ca87001504164b5800a820325a400540f78fce001a07ac7e5000d03ce3f1800681e31f8400340ef8fbe001a076c7dd000d03ae3ed8006818b1f6400340c18fae001a05ec7d5000d02ee3d0800281731e7c00140b78f36000a05ac793001502a63c8800a813b1e34005409b8b9e000a04cc5c90005025e2bf8006812b15f400340938af6001a048c579000d023e2bb8006811b15d400340878ae6001a03fc571000d01ee2b7800680ef15b400340738a86000a038c539000501be27f800280db13f4001406b89f2000a032c4f70005018e27a800280c3001c278800480bf000c273800080bb000c272800080b7000c271800080b3000c270800080af000c26f800080ab000c26e800080a7002426a800a809f13440044047899a002201fc49f001100ee1ac8008806f092c0024035848e0012014c21d0001009e1098008804b0844004402382420012010c0990009007e0498004803b0194000401b80c6000200cc0270001005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x59410881d91a4233fc0e0416582ca353229ccceb044f331c66c417598c205d20decc5f02e90676113819d037a3f820cec19d1fd1089e1138539037a3f7a29cc19d1fcd0c361868fa11f263e62186c30d1f5511b62368f9f1f263e5a236c30d1f5111962328f9d1f263e52232c30d1f4d111622282df1e4d11161738f34844b089416f8f24844b0b9c799422384460b7c790422385ce3cba10fc21f0446116c725422388d2396210fc3ed1ccd085e10b821f08b6392210fc4691cad085e1f68e648427084c10b845b1c8d085e2348e5484270fb4731420b8416084c22d8e44842711a4729420b87da39820d2c1a504161284708420b88d6387a0f2c22503ca128470741e588d638720e2c223038a128470641c588d6386a0dac21f036a128470541b588d638620d7c1af042e06b4692820a835f05946a841ab8356084c0f281c51a4506ae0b28d4e82eb06d42228465035e05d40d5846c887f256c5aa43ad8e321c7438f814b087210fa07cc1510272043c07c4363826611ca1b0c14f0a9215121a4c36106920eb21b0c90f062d0c7e0a8836301fe03e2033c14f0106019a115c151063d0886000822b06c2088229bc94d12b60c6229ac151026e044407c419583fa0652125c24b16b514ce0e98b9303ad11765a886ed17a21baa22ccb5b08ba2edc22c40cb8196033a062c0c516a90b764c682dc8a6311745ad445588aa2d6a22fc45f16b50ed61da8b588a5f1ba45a8452d8dce2d42295c6ed16a114a600087a48a4f055c5464525939e2d62291c9d716b105660ac8b028a2f00143f44515939a2d62289c9d516b113260ad84c8815f02bc5a6451180061602287c8c116a514364738b548a1323845aa450591d22d52281c8bd16a502161438b4901091406000822089ff22fc5a9415582aa25b21d1c3a316ad13f60a880f886b705541ad44fb829e019a059c0b3169902ae0558b4c815b02b45a640b181622d3227cc14d00550eae1d58b5687430e845ab43a7874e2d5a1d2c3a516ad0ea61d48b56876f0edc5ac43bf877e2d621dec3bd16b10eee1dd8b588877055c21d421582a21752003c007042913de4d78b5689eb26c45ab44f382b62cb2278c8e516a913be46f8b5489db2adc5ad44eb95762d6a004c009166d13a65598b5a89cf1b945a844e5934e2d5a271cab916b5138655a8b5a819303245a7445788ae2d6a26fc5ad169d098e1318b5489bb053c2a244db8b4e2d3a26cc5af169d135e2d48b4e89a7002426943d58c42195a0e4c1510d7e17ec2ea41b796ae0f541cc41ad839206dc6828d0719fa33ec66b8b4d01ba339c6768cdb198a06b20dbc1b719ae336c66281ac89ab07f40ee43599dc60d64772426984d209bc09043ef96b62bb436383ee89a30cb449a8314899f35ec3498d7c899b0da409040cd819a2d3a265c14d0fe21474280446d88da31ca1b9c3731f7d131e1b98fbc836f06dc679446588ca327a222c445195912fe5a987b9128222ea258cb510a9e12b65a8871d0dd11086217842116c912ae5a9832d0f72230a155ce9105563a4a254cdcb0e423732251cee311ea3b920bfc17f029600140a444a19c0e081c702449f9bb2372c5cf8dcc893b3a444328e92893704541de44998a9e250424bc251087e052a24ac4b903b9124618b8bab0621123e47888ed16cd123643e8881049309245ad448b885a04ac1ff44878ffa1216283883088fb189c3168122840f081c3c48b4e88e7078c0e94471831e0634090434586860d145a785690b4d11be300867e87730ee45ac421b829a14020cdc6370c62048a0c8c7ef1071061e5a886ed17be1ba20b9c5e10dc905ae44388830245002e0b5846f043605cc0cb8d2b030e002c6628191199a335c66f400b99ae066c6708cf500163432237c1651aa905ae6b38d6508de05ac6ab446f832e349c1078219039f05946a94197839e11bc0db8cf5032e066c671446f9a1606dc6788ce719d2342467e8b8719f506de0cb8cd719bd06b60b88cc8832f05c40c88cce82e306dc2378471032e06b4236817088e31194650446f888a32ba236cc6f0a4231c2235ce13000e3852234ce4d000a393a1f6ce5b0fe6397216fc2df169e3c6c1a48f1c85bf3c6c16f8f1c86e70dcc7dd83ed1f710dce1b98b5a837b3f6c0ad8fdc833b3f8c0048fe483370644669819d088a066c6594191837a11a4232819088d31114658446599362d4464e827c88b72d5471f87d31c81112e5a88ac9089317a4372444599520a1c655444196ae03ac05e89a6887f1ecc41c4439927e24f45b3443787da2a4422f44358e3a0942215c00104b610aa219c0f5029510ae115822088472d442f48b5115921da437544138dd62d42207c5e90dd50f7e7b883df1ee510364bb8a36880b1fbc51b427784ee048a04acb4f010e02542d443f587ea1cb4158440391722d4a1fdc6e316a10fd6399825087e71e042fd867e87df2d6c5598c0f15750fb623683d516ad0f9622d8b5a87c71dec2d343e192f225ec09143d595ba2d421e9c34306290f3e25e8314879b1f4447443c79002201c09143b3878e0f240a443b1880a103c5b243ad85be2d3a1cfcb4f0b5601ec2d3439d91762d4a1ccc9a916ad0e5e7b889e31ee50e56485890d02950e1e5ab83c902060ea21c2c2010703049c0ed437f888611040e8437b877e2e341dc43739f723eec5668b5286e3) (ReplayFast.packedGroup 6 0x3da47bd86748cd319a45aa46c19e16151478646bf9c5e1eec7184673878a19ca35ec54505e51aae0f381e116c913b62718c1d09d91a7e38c869e8d531ecc41c80f3066506463dc8190881f07a42078b508d4f152c09140e984fa02aa071ccfd19f6038c07481488d431a845a746a587c21012351c14b04721f0c47546a18402032234fc71f16cd1a7676d8ef080d301a427d469b9de23c0a34cc201027a074234bc04d0b8d08fe11f850089bf0ca4189826104b611c20ccc19916a2137a34acb550f86141407988588cd31a2c31bc23909e1185e0fe82ba83332d6c5a8866916aa185c21f81990c6d185e5a98b5b030a2d445aa82390d16185c2868afb0f8610dc0a5871d0962153c5ee852c8d1f09440a587c310b11a2e5aa8bd70ac2190a340c7b5106919a63348b5087ab0f545ee86548cfb3d5433dcf691ef519e61a183108cef1f4442c46758b9e15cc1648577039e0b8410c467387862d921c2c1e3070919c63e487af12f214a2337c71d029519b630183b489bf115c3058b5508aa2bec5a9823905e615145fb83490a06137c03b86428cd32d545ad8669087e0c5c2a2863708ae182c179466996a62d545ad828b0cda06340c786370a8619a2336c45509be2bec2b086428cd707f45a746698a8a0c4a333c26d04ce11c2331c6211469197e18b8bad0625186e30d861f024519766d58dbe8cb720cc5fb88348caf152c26e465181ee1432311c51f0661137e5aa845515f613bc30b87d10c450ab65aa8b4f0ad213c406282ad09bd185e30b864d8e3a1c42325c25102961ed40c846498a9e2312323c507024518de0c28b530c6e0bcc11c8bd10a1e1ecc0a586458e3a15843884633969e2564319464396aa08e40a587c30a0918de57d843705e518ce5a785690a3e136a313c1d11722075a311c24916b10bce5a982290472153c17946198472052c3d9850e8c0f2d5c4b786068c2f03140a546158816122a309cb530f722b6c1ce441f883e0ffa308c1e103ea076a0dbcb570f7217a40db460f96a6052c11c854f0a1d18365a781fd0191182e56f8b528c13139c04784128c0f2d5c26684f6897f2d4c56d84be8c0b048c2f9821a8bf306142a945f78ebe17d630e87588be718cc3178122825f04bc09045f18d221a0a2f7c84f10a603040a545ed8c52189409145e78a0e086a1bcc99316b60de44c48b588bcb049427e45e38c6a28c22edcb530a962b6c2eccb530f7214f227bcb5709ea1ed40a540f189ee03c41cc45d78f5e14a22eac75f0c561d622e9c55d0e3a174638a8be50e2113364ef814a86cf0d9c26645c7805e04a427c456f8eee1d622b6c18b031204822b5c10f09f915561bb83750241154e0fd81e3024e07721bdc37b16b115465ad8ac712ee13822a6c031028213e22a4c58309b915164a08b528a8709c413981208a8325fc4c081228a7f1f24294453d96a624d41ce453b9d7a3b4a29cce971d5913167368e8088d739b4743445b88d6116a250cdd11bc9124e6e88dea88d30a0c6dd44459b4e36ea1f6cda71b8108461088d9682cb05946b942239ab635ca10ec1651ad9082e6ad8d6c836b06d47ba856f1ec106d60da856f1ec906d610581b50ada3cfa105c4451e9d06d60da82230ad63c4a0dac1b50aaa3bf20dac1b50aa63baa0dac1b50aa23b520dac1b50a9a3afa0dac1b50a923aba0dac1b509423a620dac1b508d23a0a0dac3ed036a082c10e8e3687db0fb473741b588ee06d42a28dfc88ef11dc2a18de688ef0dcc2a08dd286e70a0c29f8dbc85070a0c29e8da88507084429d8d98842307641088d8283b305940ec8d6e82cb07040b28d5c8057003c006814d00960a0c015434d887e0d320bfc17902fd0b5e317897502a217f42f082d682b71d9c0ad893f15b22cb2113cb230b8d022e249808a80f3124c03c41ab898a11da0b8c17119da06ac29c8d02838305c40e0822719dd0c3618683728aeb15d41b94579861a15e22e7c5750af117367b78f808b973db47c045c99ede3dfa2e0cf6d1efd16fe7a28f5a8b7b3d147ac45bb9e0e0b9a2d8cee11ded16be76f8ef68b5b3b8477a45ab9dbe3bd22d4ceb51d95169e7468ea28b4b3a3c75145a39d1e3a922d0c21f1cf106966f881a48b3f37cc0d245979b9237722c8cdc71bb916066e48dde8aff367c6d9400b8016363a2bec00b1b1905c62be8171199515f66638cdc833b3f4c0ce42199fa20672107cfd31fad073e7e88fd6832f065c6bb41af832e35d2005c197001635e20d6c1af1abd065e2be81cf0432083c0d681971a5115f60d78d628af706bc6b0419d9faa0672164cfc705910dce7db83728af33ed41b944c79f66131a2bbcfb1098d0c367c7830c8aeb3e34186446d9f1611b22b9cf8908d911967c384648ae33e14232456f9e9611162b68f3a85cf3c6422242259e2e089216fcf1505ce0b7c79142e785ce3cc22b6c56b0ada3c3c16f8f1e8adb0b9c796456b9df6155677385539da2154675d854d9d56152674a84a19cfe11a61f68e6a843f38f410f42179c76085a109ce390425116e71a820a87db08741f684691c66116c721446988d239421f6c3ed1cbd069670181a483cb38040f241c59bfe0712235cdfb036908762a2821d08d637e42508e0888d711ac70b45459bc6150e6e785419b7214fe6d2853d9b2a14ee6bf82119ad607660b28d58838334040d541658a72))) (q (ReplayFast.packedGroup 6 0x13b45ad48b78a3a17ba276c87d15961acc27648b596aa21f457784f0914f21f445348b38bc20852458c75b029522b65ad84b907c913ce56c84f2914f064c40d489d88ae13ec1b5481b95961acc40d489b912a048a1b5c36b06da0482073cb5101ce139a3d0cb510ed217a407387a0907f2d5c41f87d70c5a0f8244bc83f16ad1cd62a5873486370d0c18d489580b6015c35782749127142c329488d8a1620c2445cb4f019a2df406748858b7616f2441c1290f1121de1cb8b5890eb2d542518b5290df2d3c0668b7f05e91ffe77682df8ffe3bfc16f486d969e014417248698eee1d62361c6c50d86048a433c26316b11a6e76d869b0449218e16682f916b1215e1f087b10a510ace7488bb11d250abe15782b316c921464aa884b8a3e214a424c58f0b1a0d42422c63b130e28c2126c7d104991c3e3888be10e1d182e3058b50908704b40988120907f17a41cc43fb845a195a073cbef07f5038633980e101ce0eca41ecdb7095236fc6ea41c1969a335c0e0467d8ae61fd433e4037876a00dc1de4837911a224409147359122159c26e46bd828a003413280310995101e20386bc893f376c24f8db71b7d0b6e16d8b4e899713e409043df8c3e132a192cf711ee60f7c192417d9b961cd46e6417b82f605f45b248338fea3d52417c1130df120ae5ac84290769209e5ac842907790f661ec89e316b120962c7858d0245208e14384ee903f2534277481b95de2afa40cc7770e15011602280ca902f1aec5658abe867f2d4c49a833e8f9b1f3429443cd929a0f323e7c7cd0f9e0efa05dc0bb16a1112e3e38352857b187432c40bb8d76112a037c06f01760af2409c49d1d3503ce41c80f2901f1ee441c80f381e6052a3b9c0ab004202b239fc7730e7d107e200841e81b7180c30083b881b3036406d8b64901b042427e47d78bd2194a39bc77b0bed07060b881c10f32339a314c5870c52146c2f346758cea3e6c39b467596ae3e6c7b585cd0fae19d210ec1a11ad205d466b821d099e0d1a364cf9b0d91202e7cd86748aeb3e6c2ba45bb8d8216ea2b8cf9b0ae10b7e36082de8af706842bd445b8d7e116a109c6bf0425085e35f82168b431afc2d041af834206ba0d6c1a1035905960ba81a102c9065e0d0819688d306840ba846886e706840ba8372901305d40d0821c88ef06840ba8476842306840ba821083b306840ba81d8838306840ba81c082e306840ba8170850706840ba82831b8115fe005857e8b9f3e6c2e7430d9f360c322bccf9b0af111b67cd846c8ae73e6c2b945bf8f6a16fa2dec7b50b790896360822485cf1b0478482e68fff1ed47a047f58f6a3d0a3ddc7bb16a51fae08984fc8fd304dc09d81208fcf050c0a281208e6b1cd40a542a5854a0d6c5b247e58ef618d43ac44ff8a062fdc27f47e38a3e213a13ec27d16a11f8612d8261024113a65ad86c715de13a23efc56106a51f7609684728fb72c642f147d98ef61a223ebcf7b1efa0e5c7af8f668f3b3dc43ce8f728fab07f40eb42a782ea06840ec84cf068d0a9615282a716c91f2e4a6892e8de71bcc5aa42ab85563a147348e708f5f0b242bb82e10f5d1f163868bef0e151ad635a8b508a27045c28946198fde28da1edc9e307b62d622bec7b10731002e0d0857d0f8a35a43de861900151f160d7800a8f7b05bc6ab47b59e6e0de479c41a183422d4235fc6bf16a51ebe7ec819c8c3306b40cb45858c322d4a2b1c5850ac613723d5c2010d951e3e098878e81db141c24380ed10651ea609987a7884e0ffa3d2c5890a32179a3d1cb4d03c600bc05547a183d206f4273479f82621e22020c041005a13e2077c0ef017a14323cec9ff02951e6e2148a348f3333f406e8cfa8eb71d6c289479796ae1ed441c80f509c9072609185e103362d4409183e1039101c6038806502451e565a787938b0a162409146a98d522d4a3c8c0f3018214221eac62107a909d609183510bfe09d23c7c04b0f111e3658b8977157d1e2e5778afb08bd1e2601784f88f0b1774329477d80ca018c26d465181d6194227bcb57029613dc3da80f5107113b65ad8aef09d919362ae864c8ee321cc41c476d8a3e17ba0afc42907fd05760af815d07791d8e2f482a88ec3147c4274501847a14023aec03309f11d6e075851488c3118c23047518b6e16d45b3474983c604cc0ea468184a21a040a5474184a2052c3da88388d7b10045b2419983321af418b843f16aa2bbc5a98668812701fc04984d6810f13bc34a8505010e052a39fc68d0d051cde7b585cd0cea1cce7bd8f7d059a3d747b347318f5214a203bc08d00ee135a397cf671eed1cae5a8871d0a9e1c9a394cb510eca1c6422e472796a214b45ee852e82e3335c0b841bd8bd22d420bac1bd0a1605d2392ce711d091c8e158850b0cb505be6bd816f1af91af65a981990d7a2b2c5a84155847205545b3471b96aa08e419a82630f8e157c0a546bd96a22d5435e46fb8c061be219ac33516a91be65ac83b917520ef237ac51f16aa25642f786f391e6157c27846f19ea23d9a376c1cf04311bae6d18daa8dd32a9c5518a308dcf08040ea46e3931e1b8a372c0a1019d0e5677183951dc9023e04b808f09fd0e76199809107391b8e3d68528840b07dc10286728dc309b413381208dbf06040c181208d9b214c5fe88548d97078c09381d48d932d647af82cd0b82) (q (ReplayFast.packedGroup 6 0x276e5ac87c713b5239658c88e48f8317ac32947318f821cc24efc7ef147908562fd821493bb262c091492996aa256449449db93de14924ecc7c70669275e3dc84028fbf2d5447987de93ab081c0e8494596a22b6c2f480e68dd735a44a2417395b605ca318c6310bf61baa4e9c47108a923a63e888e893a314741164945901225124d1c51d1035268643c86688f6307cc0ee453f8f6214fa230c5c110661182364c30d098e1b224cec7ef1479251626783468b2f257400444619ed23d447bd8f670b2e1eba01ec47b08c100b6016803c8a2b2d6428a8122920723a45ac486b8e3a161242ac855179a2162405c51d0cfd1b063608b548feb253448147b590d6052a360c7d10d811bb65ad846308f2117a364c2c905c21bb2360cb5512b215a457a85088aef15dc17046bf96b6118c23d853088b3116433ac46308ce2d922e6c9a30b9911964d1821f0cea1b244a2421d998a267410e42a7933a331415341b593461b220d0c9a3101505d64d0899d198a1fd47cd81a10f6a1b0435f8175036a119229cc9a10a7116a64d085a885d726841754165998a0592234ccc5133a11a21b9ccc5133a0dca404ccc5101111de662899d08ed0846662899d0421076666281d882e333140b84347933a0d1a141c99d198a0a0a2bfc99d0afd002e4ce800b1b3e36d2164c9a305910b864d182e0939f268475849cd933a36724e5c99d1b3527264d08eb2938f28bc51587588a2b0d442ff8514938b0944366452f92b2146c4274187830e14ba4e1c1510481148e3e8852287eb0fd4128403d807a13e24dfcb5b08be2e6c22b49bd95ee14224ddc343062100ce019802a927303fc27e48e995ea23a2297c52f08ba182c49c49b9806623da4d8c9590ec11ebe4d185790f5d26be0af8b58935b375c6d184449357178446f49a98a3e0e7c2f74493892607124d3c977146526963bb86ad0ba9257e11b895e91570e7c45541098f721fea07dc10901f613f2159c2b31cf9268e7e088571f8526865a98ea716aa2204754449f9b8a127a4cfc60310ae272c37c42b7856e14ba4cecd910d6a364a4cdc3290625262e02b851d131525ce5ad897308a90c661948318933320cc7b441358c6a28e2097c135025d1286250845a932f018c42a499583fa04cc0f184b703b9264e1a1831486330d0c18c498d998a2d3c674879903b1262e1e386cc93130b1c18841c1998a070242dc51f12b2216a4c0c8b91d1125fe3a78de092fb1fdc3fe812292e72ef41f246b98d6e1ae409147fb96a624d4199461f8ff6187a4b8ca39181628da4b6c96f146d14d62aa853492d718ec10a496982720504120496786760c8418a49658bd614aa4b1c1c51baa37a2256c4ad02950e8e07f83a28227044c18f41c58fea071222dc7f508b507963fa81e48b3f1fd42cf41a58fea06924b0cb4f01ba03324afc36712b710241ff45cd9eba2d6410f8f690cea17347a8880b1e920e5c7bd48f7809213e2455c9550bdd0f0608a83c091532d3c02886a080b7017c02d851f11ed1bae4bd88b287b7376424f84a90dd5024604888ab115203ca1ecc3d907b6052245bcb5515ea159c2844805900a22da4a9c7750d86048c2fd8714928f2d543e188ef065d25167a38f508c6718cc3c08b4e915f22bc45584e49287201428e884e92771e04300871692730e8c2f5c5eb16a124ce030858492531bcc32149238d1a1a441234921963a239635d873684c72d5411c88e50ac2098a48fc56509b5238628c88e081030204437491b884e28e2483c7b3120e143a3d0cadb0f41028e5a78343009613e405181a68feb37dc3b48df4832f1fd40cb89191ae1065e0cb8d88923335ec6be8b971ad1139e5a88ac909cd244e5ab85e90f7224462728c150731243e2dc814a921b1f2428d812292171d7c3eb427996b2120c13c416d8b06161c091416982da05a45b2490996ce1c7c56a852e8a132d542778c0d0a11241649487f30625240e21f831091ff12f409e81dc91f711c41b584fc91f3078c180c30103a923de0cd867e91e3147c47048ed840e07ec38847d38fa62d52474cb590c021452473c7d116a9226644c8b5491cb2d5411c814b0f8e1412471c8a5073123863c0846e8b2f3ddc23645818b2e16046e58dcd1b862e7c6db48df96ae2b241cc489d830a1f523c2c5830b0e064a2dfc789029a13e4091850b0f0916f644e8b5a8b7716ec2df42e785ce16fa109c2e70b7907160e28212835f06bc6c447f5832e362a2dfc7f50b7d087e3fa8f56842f085c35f821f1cf522ee10b8e769173085c73a42259e0a089242bcafb16a91da63b48b508f2b20940ea82010f29206e1f088ba802b005445c405d80ba215a1fdc05b07f51e9643e881a8c3f187c3d241e983c607a40de865891bb078c0f481bd0ca51b8e3fb86e289bf2e7426f46718fee19c22fcc4b90bf1152635c854b0a911536132854c89372d64241849a88eb182c23a489580be2252441c04911050f7e28383de89ff13fc5a948db8d62151c2ac84dc8c4b1adc2ee8625042901d613e8b4500e9088e2bd822291a7081c3bb81da8e6b1ac439a48cf840e07f43e248cd8f7220c2465c43f129a0c5a0e4c1c916a123260c784ed16a1138e57784e2865f0cbc5aa48c7829a048a461cf030449230628f867e917f0de44c18456917b013427c48bb8246066c2fd86af116522e62aa850089db) (ReplayFast.packedGroup 6 0x2abc5558a30960b2abc5558a38958309cc5604b039d3e16a2232ced708c92c065a884690952128241dc7b910611d6e3dc883a8e172d64300870b0eb61c4a29cce7d093a14e23adc07f0eb52bfe194831295fb0d0c333898895f30de42024af786420cf418b4aed864219ca503ca0708a92ba6103862695cf0de422a4ae38f5e2b866d5883c91f721ac47d4adf8f9226c256ec56909e11e0e4a78af30f060022483c267120d1d6e3ad814a95af1ac40744ad389a20e72568c5b90a212b3e2ae8714841f083c0ce4acd8ff22c7c51a4ac789e22ff41a9492f963e162c4974ac5850e222a561c47114892b061388aba943316ac50c45f38c162b2c4df43f3969e147c4ac85f30c660fcc0b64abf83ea23fa55ec54d04852aee23884728c472564311491f95b6278a3f1c7d112b21f8a249c4a9092518be0f282168be71dec31785f302da247a4f1c54f13c50e761ce80f306650896776822491572d3c3bd895511552ae609988f8956f22ec744418b8316019a324c8f30c912ad616b812295672f5c38a4ab188e2078c0ee4aad8d5a19bc22e4aa587da292a550c5f31542048a125c18904952a8e0c5824a954314743ba846e953f1ab433786ee839f073c10c44659de23bb4461846493bb09444ee4a99907a1eba54bccfd121e33ea501cb4f0ad225643be8a02952b2ff43ef4a938a9e15842884a91977e115a29fc9790a7d29160f1812714892a3e0b8820a951b243c0564a8b9d122a2674f898a947f0b0c1628a3e950f09041244a858f2618ca4ffc9ff06252a0e01c832901552a06238849482e72d4435b817294ff0894173446585be119253ec0b3015a09f425f46e38f921b8a53dcedd1de129e6579859694ef2bcc00447fb926a1fec4f5cbd10a1d1436479850c939b210c0ed478d95de1e324e5c2410921241e161850091f7052c11c8510814709b40514013802e004c47d4535831a004c29a46bd96a624f4483459f8022003c35e42178b3e085a0d2c1a5042d16862cf85a0939306942d0420f8592083a0e7c2c9039d16a64e485a8932b2724763498b93923b120d7c1af1399065e0cb89cc83cb37bc0f249759b0e272a490c9eb16a515be35a856e8a7f21ec29f4889830a2652443c05513151fc62c5892080bb016402e43fb80aa0fea00ac0110029158e1ae812b0816057a0f7c76903dd1296443856283db12940f643a792ea0e9a318c6af0c6118a63f886288dc722243714033826200ca53ac35114ad29ce5a789590a3e216c1cf825087430e845ab44d5830a13523e5c9350f9507e65a780d903f22d92362c8710d3d0afe36285670eea0afa022cb4f01ae0112538c1e309a929062ff881881c733f467d8a4101c520662b4881894df1b3433b8521087e0322094c261025105ce0b98b50937306240c587e08caf159c32b431984aa0ca418c8bb7132504a609489b887cf0f9c7b84a6d92961a7a535cb1f100628c2527caf50eea293a534c77514cf1ab43ac4a658c6a2bd43ba860108de1f1428e856706a1156e2ad865691d323a45ac4a639baa124a530cecd1dad297e0c281fd09292976396814a94b72d5c3dc839894333b6c50c43ab8c160eaa50bcef1142d14be3e8852e925f2544497444b95ea19bc11c844a94b312e40c6866704820c4252bc97d0f9a048a52ac34707d9173676b8ef10b99294e4a689428d9307f40c286268ae315cc2b886c894a32bd42b48781149f18043e249cf9d3a273a526cb4d0072078c05641b5906606d226ac84309a9292e2548dd4812f025c4624a4982421b7c3f54a4792aa1d8202dc78100b51066337871087572d5c1d58b89074905ee0bd814883db106423381ec948b08040ee41ed865607b42644a438ba6052a484c90916a12906002890e947f210c0e94a2f8fa610aa459cb5b030a12e44b9421f843e3da20efc1df03b90e9e35788b287430e9c5de83a08f6b3a4474987b49027204c4e74a2d9d0a156202dc5fb00b5058e0b18d6881cb0394070478f84da1e3a514cded03c928966c289ca8ac7152c2b145599d36273a1b0c55906c107166ea81c49443082c1a346b18a1600e441845638d62158a0e2ce851bd207147384a1d946e2fb451d4a098fde282250dc14f12f90f9e1f38f728b9b230c77685cc94333bc44428a1791860fa250ac3471b59173616f85cc94271dec46044c7868e1112170c4c705c109de7398e848337066c13b4a11888a1282507ce9b139e3b024d6cdad135911de4198faf08ed26b66db883d1b7e26b2506cec11ea23b5c3ff47af9bd2071233dc3471b5a36fa23bcf691ef615cc3d7445b88ee116a1f4c5c1106619ec0d043e787ce0fa40a44a0b92de1012504c96f080a2fb451d4a0786f2101228bc2390d1e052c1288bfd0f66145a459c5ff1165281601e86aa8a9b01242a64a0382da048c28d821a84eb1fbc3148274940318ac4ef41f983f2069a4ffc8830481181e5ab8adb0c0d00ae018802a93fb00c427c492f926a1fe449749fb95b22b545b349f784820c42048c32915b612fc255854b12fa02422b2c1230a9315942a449f596ae1ee456d839893e316145e882f293df08c427f481793062c6457588168a73131429c47cd8f5a1f32073c65300e2039a4f6c5070ca527ae5a8854f011e1c9a4f4c7ad13cf1abc358812293c723cc27f49e18466032a297c3c70a5d11265a88adb0891)))) (q (q (ReplayFast.packedGroup 6 0x21ec43f85ed16ae2d4456d85e90ebe005412387b912260e645ac8379049615bc22a86ad15f61b7232bc2eb0b5518961948241063518562a584488bbf1d7c2f4865886fb153c54f43378a0e196a165c76b091d07e611c832e83232d5c5a889450bd22b6c2a780f10295005600a8b1916b501c656582f2802b2c7c00a403d8bba159200acb19002a2d3c1a1826b163600f41b2837d10ca0c544b4824111ee0b2c5a6403d969a177c1358b1b14560b1c5aa8015169e0d0c18c84d1066e00542ef8b4f063209ac58d899312ce01c45158b55007a1d7c5a8403d83f209ac5a7834309a210b44b482c70c561ee40c8803d090e1f4c02e81230d86195c5a841f983f22d5a19bcb590fa20cda165c50b169e2d5c18c832d0f720b2a0fccb510d5a1dd40fc4071963609ac5a7834309a228ac163862b16aa1d0c3a587390c2a25a4163826b085a1ee40c8803d10621f4c02e8071089118565ab81f916b21f4419bcb590bfe125a0fcc42d04d625a41ff840106562d3c1a184d1058e01445a8833711e6153c490860b0c2a19142b0871d0e2a14444cf80dd078a069c10681f88c2b2d3c24180cb0a6202940c488f7048117fe5aa8af50fbd0cde1288839066d177e1358015169e2c6c1a18310802b2c6400a45c796aa08e44ec814a802b00541b28b5706de2d645a8823f95b6244a00acb4d1636005411f8a2b14462d443af826b0c2a2d54315862512d2171c21f85df087e161c26885fe8bbf13442ff851b0bcd171e5aa85c7058a0b0c3af8529161a053428381210bbe194a312c26b062210fc5978b5916a21ab43bb8b550cbe0cb4312860b05e518965aa856908be1e2c11a80c5033d17fe58687ad0d89177e2f585348a531eb43e485288b8f2d545ac8af50e3508fe5ab87b916a22b6c2f48a23073100f60a885df048201342e3889309f100565a68b1b058e09ac4cd8a2304d62c6c163831106820cec21f8b5510fe21ec5a8875f0e5e18ac12387770d5a15a401e8b550ad22c6c135862b0e5e21ec1638311087e0d0419d887f16a21d7c12380150dda1cd45aa856916a21ab458d826b062210fc3af816d0cbe18942ee832d08ba2ab437b87b30f2228ac41c403d96b22bd4284823f0f8e17fc0b6822d0e6a053452184710079092e135801504962a8c0908139140917fe2ff86248e6b1ddc135842d164e04f41eb85bf083e101c23886ab157d1cbe5ab8b510bd22b6c3dc8a2307311b7640c809b1651136626c8bd909ad138e5ad86c709c5176e5ac8115104d0f5e09e83d6897f1f4c28443d7897a0ffa1e8c3d707a22d92123cb51048e13b45aa4413887e0d0c156424784d6091a1cdc8790c91091e5a887bb048e0de41b28b5715b6225a123c4b5048d0e3e2c6873487172d647af82cd0e5d091e5aa8247126a21e45a887bb0d89091e123842d07162e9409e83fe871718ac5a68b5510ce2d3c1238b5516a21eec216839b0bd617741c782c712d215241ff838b0bb6104c3568777144626942c3816d14ea02e45ac8b550ad208e41978335087e267c26887150dba0bca1c7cb51073617741238b550f7610b4188843f071e12fc513887b0172197c197832d11e603ca1c7cb550f7615a425f887b0fee1f342948b2b0fa62bec1c7878a90cf2d443dd867913260b1c19686c585e608e44f545db858e126c53a814d0482062407c441396aa0b1c2b48413029a121c12084d1047214d421f886688271ab42a4897d0aca295c29487d30f9e0eec57d860310310e3e1c783be8737091c30a8b5516a21d7c3dd86530a0e0e6c1638969161a1fdc20980b91446056c3568777155a29e422e88ef065e10fc4a584d11661104e5a885290f7e2ab21cdcb510ebe2d543dd839b144e288c0ad8b510d5a1ddc5568a7908ba197c19688390ee21b121cdc2470826091c5aa8b510be610b432f832d05e621f44df839b027a0ffa209cb510ebe1854329850716aa1eec3568aad08ba176c5aa8569062210fc216896b1482180c37b85090fa60eec1c584128bb712fc11687f70bb52cc63b8869e961b0b1c2a4856502a20904502c04d0b7d253e09e81fb030a107c50288fe8bb71efc2944565845a159225fc16d0d5a15a41fd865f02460cb42434413827a0ffa123cb5516a21d7c3dd8b5715b617a4272862b097e122c11c82470d5a0912123c7bb16ae2d442f48adb073212fc5a68319169e25ec4bc8a2302da2692122cb5510f2196408b8b5115b61824209814b023a02a4075832f129e091c1228b0d09e512fe25f8b5510f22d5c3dd8b510bd22b6c1cc89350f762cb42ed44bf969a2d5c3dd8b510bd22b6c1cc84bf16a22d5c56d87bb0bd20e645118b570f762d442f48adb073225ec4bc816d134912fe5a7867913260b1c19684bf0a962cb22b7cb310add1d663ac8b318b0e0f8209cc14102710f761ee843a8217042c413467984d619e2597cb5515ea098a150c341062906461508190965b121c1f04b2b89e22d5411c4b298c5208b2593c52100a2136a1e0c4830781122e208848a964b088c2678a2481032d3c06a808096472d6408583c90df121961a18310827304e409042a180a20d0c43282a0964321f45aa4aa59b4236ac5528b50963712ec58c8b5a962b37540f24a4195ea2902545c8b91515280e5a7877714050196039806507c12c1e01c8329015926365a68cd713192abe35a86269557) (q (ReplayFast.packedGroup 6 0x97c4cd43ef969a2d4c14f82c700d62d641b784bd16ae1d3439d8a4516a206340c78adb030612c43dc83a710f22d521d3c54306261fbc128832d10710a7e5a98b5b10fa2d520e6c60b1536117a0c1c411046e239a0c0cb53053e06145ad81cd00d62d640c181810eae1d342a1856316ae154443e8b54853f12f42a98b4c80d70fbc25b806b030a154c5a6406b8e9a2d5403585870b06290402f8b5280d721245a6875307de12dc5a78b5116ae0e9c490818f031a2d543e8854311062b0c000882504822d4c3fa892f053e22dc035812290930fbc490818f031a150c1f784b716aa1f4448183ef1242063c0c68b5515ea1d343a284b7169e2d443228a271092150c5a689ff065a0ca45a984969207158c481492187de12dc5a78a4516990fbe5ad89830eae0fbc5a9436782420d9c49c416782ce040c0a94503963e178a078cb570bd203c2055c50304fa02aa058cb4d015e02c428588dc8b63210c23941a19d823b742d888850b8224840d04801969e081c2b484da8ebb1ad40e843318a3a0cc22f6cb550ac223cc577887d152a22d229fc8010a7d0f965ad8a9107c9155e2f686528a8f14843ae41939632064c4a544dd8a8e155c26e48e78256057a3dbc3df0f6d224e0308799152e2d3a418c1230a321812335c5210a3e19ac06441af835e35ec0cb81ad1aae2e546be45c5969e2d3406e85c48eb30ca43ac409181222d4a05cc0b916b5112e2258b548f6f1fbc449449389262d42312c2550c49091e58c82468d8b1b145a94743868610fc473829e842308443db4011802220c209cc1390e8527365568b50911f2edc51f478d911e1e32297c0550a5d1b7636e8b588f9709ac3e541f990f207e24decb9d15f9247e5838b4c920f0dbc57c481795062d323f5c9e316a51f3648f8b528ab721fc2ad44eb90f61f32270c87d102d04260848b528027003c009418986ee06243f5425396b613ac60984e08443094c110471395661c4a26cc4d9169d1a5e13686968f0f1e1c53c437586ea241a2a4c87f0a9114d6007853486930cb41a449a79406048a4d2c621146d06d65ab8f49036925c628580aa8ff71fec5a9494f84ce09b436f82670dc2210c089453b8c420b4221bc6b50c162a7422b424b849610da1f1c6b504962aa422a43cd897a2ae218ec53b079903965a785190b0e0f8a070c31d16b1037e07080e501be0eca027c04f004a0382211cb510d66108c33740bd817a030441a492f897a24ba33cc35d097a09ac33c492f84d626ea2d9c51d053d13a643c892e89c70de41b28618847b2d5457a85610a11018e36680630cb507be0f78b5a83e3136c06e85b283df138c60c84e880f307bc03c81f0844308f411047e596321f924a5c62b146524867bd8f691066230c5308ef28c2b18545a84913899e289247fcd691aae133c510431d930e0c72417cb59090620ba47dc96f12e108be1258aef08a901365ac804d0291008e5ab8149045e008a471ca4b16a1224e0c982b890472d544a6832e82172d640a483b302150bd641182f4911b253415143cd9dde0b7a03ec3cd16a901a603e806887470e8c5ab48718eee1f12433c60902950e263f68496833f0e24438819e90cb189c0c788268703078c1c048318fd222f2415cdab1b8a0f6a413c1e313991f2e3f989a68f6f07042bd8d71144a36b41418a4b16a11e465a7834311511d664a0839c8d4f1784353449386e6124a3a5caa503c91d0e090854311ed1ce65a78ce90f32202229cce690a711cd61bc835f14b50cb61968b4c8e5f2d442a589448dbb0dbc41546c396aa254456e46a196aa1f444de467988161ea231bc6030fa60ed2294c97d00ba048a216cb550c6d00561358014847f08fc5ab43898d3e21cc0cf40f78b1615ba026c3b304760efa00ac04d16b62d44565801501ee138c5aa4247832628020fcc7ed0f9503de0268b2116b5013602686ad16a102ee25a867881732d6424d8483071214c202fc22d14e901365a6805f169e0144026834316a221b43508287169e03745aa893510f20bcc3628bd10f6623ea02fc04d01ee2d52026cb4d096a04f40268b4f00a219e44c98343058621b405280a709f20804540404d809a00544d28b50809b2d5409e862b0b0e160c5a8875f009a02e41638b0d00be29d205cc04d096a259c2c38b5501760d94188843f0682253c520822d165d01365ac84b5027a2d543158b510ebe161c0268b0d0f5a0b1c05c843f09a21b1205cc7f716aa14a405c81f8809b091c05d8365120e005425a862b16a21d7c4b385830b0e2d54216813d07fe102420f83110cbe0d0419688a70dda101c35581f511fe11c402685bf09f21fdc3d6888c86471fbc191448b818a19ba125cafb16a903de43c892e81772d5c5a880f716b61aec3af80bb15b617a400a897711c6138207bc62b01ee2d5c5a88adb06de244c5ac42458482219207bc6c301ee1ab45a840f796ae2d4456d85e90ebe1824125824501ee12dc24540f782961edc07b84e4848b092c5a8875f16ae11242a587b9126a2cb207bcb5115b618240a580f70489092e5a8875f16ae11245a6854b04962d3c18c84b506861ee42688b2c8d872d5c5a88adb0bd21ee41cc424b96a22d5c1258adb0bd22d5c4bb8a5a8adf1ddc533424b969a092c5aa8b510a922d5c56d85e90ebe00543dc83990c561ddc356875884972d545ad84b5058e) (ReplayFast.packedGroup 6 0x127a2a9c57b164a163c2a98d56948f36dc254877e81df2d4c07788ef0a1d290e0058db10b01059e20d816687b736c46e183da947f2d3c674879902c928b618a834516a928ae6db800b0b2216042548da31b5d1a6e43e8b54864f1dd4193431f82220c7a2e1ce7d1d0a204a2a2ccfd0b8633ea0dacf490b5a221434d81b485b30b645aa40af8a8a02ba03dc8f300f61d12458c5fd1161134e194825f06290bd60d3843f05e90d9e12f8242825f04bc1b344898912134a4ebcb4f03fa0202257cadb13ad0a8613584af0541274e4e98b5a8fdb1fb434745118a9e1c74479851094432d442a789448ba71ab43bb85d287eb2c4c58583f48237048c2ee811a939f25e45a883e10d7207a2262c559139e0acc2624a1186520c6a1a5c34b085e134a502c96f146d214e0cb81c10af51b7e12f84b507fd155e40a882110a5044e36f81130241015602c80550a0e155a501c7690ebe075a260c57908da15dc107c1cf0982083a13dc5fb04f526ae13583d293270b1c43e8456922f0ca412a8992860304cc18040c1900603022c7cd69099e24422c6c82b145110962db8510883b3684415433d865a197a165c7130ef20b2a047cb550266023c10381dd03c62d32047c7ef16b60d9419e8a030b162d3c5a6888916a608e443c858f0b1a253448b832f0cd21a2c4a387c907b2254c047814a867b26ac2b18b5b06ca102c31a87a916a628845ad83650266102c1ff841d084a284419e8a0494432d3c28f88c112b226c42f787c9073e024c0b6873b01321172047c60b011d0cf633a833d079e0c845a64a1183ee077a502cb5304722d6c1b283e507b222043348745087e15841e7814b065a1ecc3628b5094072c7c0fc8b5293571ab45a846eb8dd611124a1c9ab16ad08766748b4f169a1e6410e481f8fa2250a2d2cb550fa2207a2d1c5a30b4a0acc7444a019b4220aa4f1c34313c5082e0e0820a93ff0b1c4a349f78a92147c02d83c7054527ae007801708e1272e138827308e104a609489ca93c71b8434b89f693b32d543e187ef109d275612084de933b1fbc34749858fde1a3a4a5c0510686032245bc34314b106c642b81b08f5f378445b87ae8183291c0608850922335c451248c5920e23a20f2c8b703c917d61bc8a3c87ef0de418983f71439091625b824486671dd42fa40ab96a60ccc4a080aa83e707cc0ff8b64915724445ab470386562bb21dcc5db0772180c46042a392b20a8c2b246858d061c0c342481996a621e419944f5900628d212bc25709e902a63c08569015120363c085690f891dfe6e18dd8875f0ebc1d4476387c228ca396c6eb14211c5e73e849d145906c630181b110311c362b489510189186e0a5866f0ac21c5a30ac60b07b1175e5438b5a8a07200c281459795e21dfc2cb417382e62d6a296c51f115513d620487a681fb03f440644e78812057a1ecc85715de14c21dec2cf0d0d0a7e1b7829e842b1d7c3b141e996a21d7c30a411d873e052a08dc61b0429043608683bc820f0ecc1ec84f48203025403b840281d72d3c28f809481531c541f1870c813b215c5758972812f1acc3f78ac9169a025c4a0893f127a027404b8ac9023625dc3dc85e9136603d4080814b0bd2153c296409d8cb6041c5648b4d02361ee42f4897713660474462850b12ee252c2f4809d0e5a02a40a580eb0bae07a430a847c83d307a407484e6918b2d9c4f9866e820f142c2f4840f01d214b2080c10701ea047452e8438812f2b244a5811b0f7217a44bb89b3107203d4080814b0a9e025a080cac90f7217a44bb89b301ea252c080854f0295046e4bb8b0f0571040608388c50dde046c080825c929721f45aa483b8a0e20ea49cc87d16a521c643889d50f89248633782391526052a275c98509d5240e2b088f311d50046018801090d32d3c28f89590f0215a426b46c78d8e21a247cc255054122de0c2888396a2368457044c983ce1322424c5fb0eea19bc389480f826223e20b9c97702e51d4e5aa87c30a111d165638b5481e303c40a5470b840e1dd40ea43ef96aa08e43e1887910450e9e0c6893887331914128429f8822095c3d3425395ea1c2a0f7c2730059060642b807282e72b2412940738c8a1a3a037c3e1133901ae5a9817300de01ac5ac84bd0ac609cc138807306ba06043a6874516aa21f4440856912b22d6c238822f16a21c4428487c30cdd05ce037806b16b212f42b1827100e62d3c5aa887d16b604245a6407396aa2d44037806b16b212f4276856304e205cc099806b16b201bc25e8b5109da158c138827308e201cc1ae89590ad208bc2164173969e04245a64073858a0904088836680df12f40378b570eae07bc0378073058605cc5a78b5316a2160c5ab858707c21ee45aa8adb07321784338816c83df07bc5aa4173969a04265618273110501ce0358b5900de2d4c5ab874d0e7601cc3a68b530e762d5c5a88adb0962162c5a685510f72078c03787ef04a21d6441a850b01d22512039cb4f16a22b6c2588b5316a22b6c1b787b9169a29140c6818f03060e9c4958917101e0422037cb5300de21f45aa406f87de2d3c2c58587169a2d4c14f82c700d62d641b784bd16ae06043a6873b16a22b6c258817316ae2b6c16384bd00e606340c784df0a860c4c3dc83e1065a0e642f0806f09ed05ce22a8b5510ae2064116809b02e6178445283988aa3))) (q (q (ReplayFast.packedGroup 6 0x3dc0e0855281ef06b40cb800b1b4236bc2c08b5b030a1fbc415862f154a0d1c4c6851f0c4625644d886cd16b2155c3e1881d120e0924163860e816f00cc6ab81ad032e36dc51581c1164a0f6c441862e80d700cc03581c111fd01ae6ab81ad032e163c5218a4b0e96085a019c01b0e9e1d543a38757163609ec5ad803903c601ac07b83290066094c5aa827b16b6006c07b8b1b00d600cc01c81e3065203a40b382c7016e0c6412a831500361d1c3ab8b1b04f62d6c0c08d69035e339c0b8857b0b1e36c45218b5306f208740c28483046213fc3f588ef029506061768811102a24cc30740b781ee09ec5ad801b00d61d540b382c3058a210c1638d69035e078c48380b712b22d3c52f8db71456295c1ed88830c5d02de00d87470fde2d4c6b481af0e9e1d5c58d827b16b602dc52f8db7145601cc52b83db133a215c10b81810fd5094e5ac8b55053e0b1c16182c516a603a41298319169e0ae440888151266183a15cc54909d60ae428c85e685730d442b285dd0bfa25aa129cb590c462d3c26a8a6504a50a7e58d87570e8e1d545aa832903c61d3c48284df13360c5c32f896d04b610fc1988b57016e02740398a1d09aa053c1a8421d96a6104c52388570472085c27f818183ca08c20b3c3290e9e1d1c58d8b5b120a137c18b865f07ee10fc1248455030102de5a78a730a3e1f0c047c39f029500ce5ad874f0e7a1d1c3ab8b1b0266271c511855109a6097c1618033053e08744e38b5516b604cc14f803903c60ca42a88b5301d2134c21f82c704be24cc3098b57011e06140c689d51092151c3db899d04721b141b0868b016e1812019c1e316b62d5412f813316b2094c0c2888903ba2d3c3118967006607b41b286bf02cd087621f832903c600e44108557109602b42a38b4f017e2ac20b3c41f03e503de58f801a818b14b45a7406b84f62d6c00d8b1f0bf21d3c39e806b03c6205c13e8b5b0f0a339c5a78cd7038215ec093803912260594071816716ae11245a9406b838215ec0cb8a2b1b6e0f6c441862e806708fc5a9401b803600cc3af80c50c5615bc035828a818b00cc66b81c10af6065c13d8b5b169e28fc4898db1018a291c444828a818b09ec5ad801b00662d3c3c28cd7038215ec0cb8a3f1226290c100812703c6085c0f281dd096e18ac27a403399ae07042bd81971aae2c9452180c50d5a00ca062cb4f19d21e641538a4b154a18ba037c82d0ca500ce3bd85f70b06161c2c5827b16b6187400d84b90fde01bc14582b90bea2d5c12f855108120cca00dc1c10af6065c6b48d711226290c019801b16a500ce10e8a4b154a18ba00dc01b0c522d544fb401b803600cc3568736806703dc13d81c10af6065c6b48d711226290c5ad8b4f043a292c31780331359006e07b827b038215ec0cb8d691ae2244c5218b5b0036162c5a7821d149618bc01989ac803707042bd81971ad235c44898db11486166412a827b16b612e4194865f058603dc0f1881700360c5421f82c704fa0c6448f884316a62d3c2c38b55007215145aa856916a61af406282830a420f342b240338066078c25c8a5f025a18922ccca47110618ba2a2cb4f121e2482141cb5511de1efc19740f784f6335c0e0857b032e35a46b8891314862d6c6ab88ff0ebe133c30e8a4b1b5a18bc4d688e314d21eac07b831919ce0a0c67e8545152e166c2ce85990972031630e875f01ee0ca432f82c7018a2d4c5aa870915ca2bcc0ad82cf0fb11ede41688290d891eae5a78ce90f320a0a266c5e9099a1ee456d89b28f0b298425c8a4515860b0c26f46c78c5628d22c6c23105e50d5e12f84b515790cce25a896906a226ba148cb190f0a1b1a13dc7ab0666339c0b8857b032e0a4451587b70d662d3c30e875f04f62d3c3c086b3097a2d542a884d315de15a444c843f0c8a03140a5427b8b1a1f9458c827b06ae05b23dbcde1034a28a45238da11b5d1eae1998ce702e20a445a7857b032e28ac6d08daf148e085c51487f11bc11e562c08a78879b054426542918666339c0b882e9079a0a4430e8a74879b0f343ca430183c60c023cacde10af6065c6ab8b25148636c40d28a291b4220aa148c3790666339c0b88b4f130625dc5ac8b570b1a0ba46f0857b032e0a441e6825f0f2a23fc2c78a4b14862a1a2c6c78511c90cce19982e88553141c15444dd834a36842c64333897a2a0c60e8a8306f20ba412f898316b225dc5ab8795131e264419984dd02da368454044dd9ad206bc67481710af6163c5218db1083a085c10e874a86671acc54183790666245c174825f13062d644bb8b570f2a289c2a888990652299c21f8b550f6e1eac3b084dd0f86052a3d5cd69035e33a40b8857b0b1e290c6d8841d042e08743a54795827a139a199ca8315220ccc6ab879515062a441bc861d130625dc5ac8b57159a04f412f84e68f2b214c0e08b2486671eac3598b1d0ebe049c0f18991131e1e541994a919ad206bc54887f119d205c42bd858f148636c420e8217043a1d2a548c8530b1e07042bd485390a637845218db1034a28a46d0882a950f28a40d24a839b420ba4540861d14e92a062bf8de110a636bc2c081a51452291c41583cd1aae07045924a798b1a069253acb1913bd299e12f83ce94c300c409d826111ed154e58d8553030a2c645ad4a5d82e215ea52bc58f038215ea525cdb11b5a) (ReplayFast.packedGroup 6 0x200c58f8557069628e20f4cb4f0ad2136202acb550c562d4c02a890b0a7e141c35c40558c56177c2f4805512f619844b540558c9a2d4c0f485e900a907a631581e9078e28da41dc32d065220ea424c16d0add20f637b87528c2739a43094837887e25344c48ad2819b02840664503929a140a418c609029519365aa864d096a05ca326cb53002a1932416c8f30a9e1f3412c8881067919363f78b5316aa0af42f4875f15b60df412886cc87332bd41cc4281969e2564326828086fb01841be462f8d5a18ba1a5c63d1059083623f820d069520b641b867102450e8e1d18b5690530b1412086e1117920860c6812489eb36dc25484f48343127473e898116063d7c5ab82cd1e923ebc738871700ea06842518ecd036920660ec8a62902b12a458a48138e56125a408ce691cfa12745454389926a0e22309ce710e2d15ee66b8b00888b18ac30941d983b215ea03ac3f700ea111207dc37701f5200631a8a348fdb0fb43f686bb9cfa2adc35d421b82da086a3fbc4a10fe339cc74288128fdb0bac0da47e596a608e42a546bb893a2a220b9cb5b0d7605ca3ecc69b15de10b23eac4a91b6e28546df8a631b42131a3cac369140207922cec7bf029511965858b13033d0af65a982bd16aa14fc35a879480f33b3403c8ec11db61674232479583d2268a3aac71d159d0fa67d783e883070dbc0c1474f8652090403385d6857b0af45a6851f148a2d3a15ec75f0bd20af2033c37700cd04ae214836f02551d2e49a88188a5b2bd42b3852c8e6f36845714665906e199202ac75f00aa273a386cb1912ee1e922a5c54b10fe13fa36fcb1f0d7b20940fc42b395b61ee449a88790c9213da095c12b05651ade1af896908111a7e11885610469102621484090dbd019e03383128d0308f412842e5969e0d0c06e82e48ccb236c09144c5898a3b0231ccd710b0505ce58c81728c5f1a7c38942f99eba2d641ac82f9142d0af633282bc8c3b2d6c1b784b50bad00765a783430dc20074064461386a228f2038cb5310fa01c2307c3e114651816591804c85572adc15545f79ce201e22cbceb71d9a2d544c08a891db6165c2ac8e851ce212a44b145f580ce090a2f1ca1514a9173629f85648b53152402f45a58a860c4a03cc3db00f1068675c81a087470db41d14269831e063413445a386f218e41fc8a308b3b2d5476684a31dae3bc47768a7e8b2f2d4c75b84a31d821732224c5971ea10aae54482ab0891166e43c82f28b3311fc23c8b6480e301c45a9456d92fa23322abc63b14650e9e73883a688d7287c32d431f8a42155a057c27d015d03e6395814a801f003c2b680f884cb39cc235414184ca050418f43dd8b322d521dbcb59076e2efc1dd417782ee0f72047cb4f0a3e023a209c25f15fd10463cc81650b062c540f28dbf148a355c11142b388221b7a090cb0300ea104a03cca89089201d61598e84808b2d3c1a18044804f004409040218042009c03c80748a6f1da43af81d28a47051402041c1838228944ba89190415140e21f8537176e0c52206cb550ad2151a1c3c20103a1008e1c3802285fb2d44254896280ff11541bc8a3680cf12e40338b5909060984120825f13721fcc310807f081a2b9c4d2407f84be1fcc4dc84b904c209040338b5909062d5c29d897280cf1f84130824104aa26e4194806704be01fc5ab896f0fc2053c130824104aa1fcc19485e30a06130c18b843f16aa093428e8b5316a214fc55a40678972019c5aa407f80fe12e43f08261048209544dc832916aa019e3f988cb0fc609345a785210faa019c041809f05f901fe1308255065201fc291807f04aa10fc5aa851d0499148e5aa82410fa2294c25c831680ff097c31587e104c209045a98255029e26e43f98351147629ac2618b190a4612444b9843f16aa215c35087d10cee03d4043814b16a221ec116807f0d721d7c2ee845c8b332534043452389862c644b98b5510ae120c291459785be21d47764583944a1ef40b8457b898e1ef41a3450d96aa157c286455780a219fa2a9c251132e1a020acc159120223f40a5454796aa256428445458416131a297c94d112223aa296cb5511221692288c94d0fd913d66df8b14818b2d3c2c580c482e305c4512897512322a3a275ca5d0b1d139e28383e089bb15fc3ca44af86c20da42c084dc89270d841b48581148e2a1a0b2ca5d02c91126750898a888b3a844ca44139d4216a21fbce9f13290fb645d85a287b722ec74543cd9172168a1d3c8b91d1506be0d78dae873f06bc6d8400b835e002a0cbc1971b5d0da60cb8db086c3065c00542a7854e0fb21a3c2a70889088e1538dac838307041114333838215ea0b8c17104450cc64588b5881df03bc5aa41139086044a08dc9e702350c7e1ae84e685db09842a342b98d6e212214fc16d10610846108849284f72ebc560407b80f62d5212cc4af16a5094e12a8a1081fb0da40a180fc843b252c5a742158e1a2d520c0c36d074d059e1008800802309640084125824a0c7a07bc5610a2102de589859680d71fdc275403380ae14ba00dc01b163e00cc13d8b5b00d60ca46ab81ad032e002c00d873d0eaa2c6c05b831904aa197c67382c705860b146d08b5502e21edc3f480111b5e2c9410a8653048611c42c08dab10562d5c2f5836d0c5e15ac41e40b7803600cc267827b1aae1d5458d8b55016e)) (q (ReplayFast.packedGroup 6 0x39f45a7879916aa2d4c2518ef919ae0a9c40a82170b4e0bac0848b590986015444082c50586061453087e90e9e055c0c441099022061424682311d9a1fac0da8f830bb60f2c28b40d996a6042408b80d9048e00543f786c6848f2d4c0ad8b550fde22543af86ad02e608b4031839910be2184128876b0ef2153c484410989722d645a7800916ae091c13f856304e2042213fc0d90515091e5a980d900122d5c5ac82cd1ebe045c5a7879919d23be47a4827f1d9a2d542518eb71b6e29741b084a90b2239a46ab817106d2291c2d08015093a39f42d382eb0b5622143f78da11b56335c27a8dbf03b220445318edb1ce23bc438b88c31d823b5c77682df08c23ebc56585ed04a208e4031854b048d09fe06c862b051104a65ac84310c09045e5a783190fde0ca406c86ad16a62d540ad81170d8e2bd425c87d104be104c28188810cee13bc2828399086a218438082ca822f2d3c3158b59022e1d7c106411789720364209828a81b32d3c08b83430252036211ec19f066d04a65aa88a9050e293a08bc12916aa2d4c08b80d9110205ce3f787d10bfe01ac57a825104720d4c0318567113504a608b8b53098603645aa87ef02e60d245278561092d045e06c8b1316162fb42618b4f16a600245aa832906321fbc3e88173087e252428184d3062e09fc44085ff022e2d5457a8b57083604a407f836d07460e8422181250bca180c4ed814a822f1d7c3db8a370a2e19543a389b5022e18ba0b9c7d10fde05ca06cceb716323ebc5f684c319d229745a78b531df200245ab8b5901b20b141618ecd0e7a36840cb8a47041a08f4410810913c63e0c15e423d9b6e33a452e8361095216445a784c301b236840cb8a4717da2d6439e820d1cd216847668eb716323ebc3cc8b5516a6128c77c80091aae05c46d584f51b7e0f34175823d002a3e0c0da85f714c6335c0ec423d96ae2d641668f5f1e922d542518db714ba0d8425485911b42065c5238e690b42355c0b88dab09ea0f3417585ab110a17046df8811036a3b6c7c18ef1118620cc7b48f7b09820e2c7a882df1dda3b5c76087171ce2298c66b81d8841b2d545a988810f0a2984120853502af1edc3e040d980122d5c5ac835f16262c6458584c30d5a2d3c5a98b550fde1bb43a3823d06060d0c4dd87910cbe0834333886d050e0cac11780d90e22055c0cf83ac860733a452e823d00122d5c2618b1916b236840cb8a4716aa2d4c5a7835f1d6e3ebc3cc8ef90606291441088c905ee3e0c76682bc860739f424e8db714ba0d8425485911cd22d5c5ac8da1032e291c2d085a705d60b347af8faf16aa128c77c8f491aae05c41818dab1f0613d46df88111d9a16b476d88851de2170446188331ed23dec260838b1ea20b7c7768ed71d821c5c7388a6319ae0762181ce7d093a36dc52e8361095216447348d5702e20da452385a10b4e0bac7d78b5509463be46d08dab09ea204476681b485ef102c2a188e6857b39f424e8db719d229741b084a90b2239a42d085a705d600245a78b55094606d44088cd7082108f60048b5716b20d7c26186ad169e2d5418c849109be10fc117806484373ebc77c8ecd036907a67d78ef908260c647c18ecd0e6e1fb20b9c677047a09420b2cb4f05ee222c290874280cf39a40d040658eea19144c2405d82ca2892004c64d1412002202ac32900ce0c4c4dc824880132d5402a81730bf22d540b984b906062d5410d856903d22d4c274854900121ab43dc8b59071e10c402a869715b605cc15e805d00ca1ff44be83e102a217844b5824114b626cc301855706220f2c21f84bf076d0196274882d065a15a43bb87b915b605cc4668839060e303443d8989080610fc1a2877d00ca1a9c21989b2860f1ee43ac430396aa05cc25c821b16aa2d4c0048055071e1a5c15e877709d215240b98313105a28b444082410b0e05442b2859d0a51086e5aa8173169e12e402ec38f00122d4c0f4805515b62d540b9805d04362d4c5aa864d163e0d2a10dc3430d2e0c444c4824102a2024202ec34309a21ee418d831511021fe41ce400996a62d54004863b0c7a17345aa8173097201545a7838f04ce2d5434b8ac302e500265aa817303d21fcc2028b5309721ee402a838f0d2e2d6400484e904ce1fcc3dc8adb065a0c1c1818839105a01743378759047203d443d84030dae1b6c4d9897b08ca212202ec5690eee1c343568adb02e61c4c38882350aae13dc1bc89d28013162c28586b1127e1fcc32d8b550ad21ddc27485490d5a2d642188173057a197c44082c5048215540a8811100ba1f4c1da8857046a067c4ae8b130011017602e821b0a51162e2028b5516a613a43dc8055071e2b6c0b981e30972197c44082390155155e1af899f07261e2a202cb5502e612e45a7838f04ce015434b8b55158605ca0f4c40500aa07a42c581e30eee2d542b4895102e6247c0f884b9057907a65aa817309720e3c12a8b5502e62d4c2028777057a0c6419480550d2e0c5432f8243145a10fc440815102da07a4141890f149910165aa838f02e62d3c25c8b5502e6095419480550d2e0c6c1618ac2871f193420287ef10010d2e29f86bd071e25ec1a540798b5a3ebc03c8eb689b31fbc12886cc880b01545aa81730bf21dd435684c3057a19345f68b5315b62d543f789c5080a1f9432287cd07c2235446c85b28697) (ReplayFast.packedGroup 6 0x27ec0ac400992b21a82003cb5316aa001c00480150c56003c00d89870c31006e31485a880132d4c5aa8007001e1d7c035854900661f443f785a9088a1ae442a85dd07ea1172003cb55001e00245ab800716a625643af80370c52006c4408947029614344e687c90079006e5ac84831165005e17b8f8280271b5c36c8402800f003c00386c116a5001e25c800916ae2d64009801b0d2e005c009801b0d2e2d640048b57000e111c0928240800f2d6423f800916ae004c0f684790036197c1908169001e2d5435688570ad21ddc11a8721036210c45a985470fa60edc06f867303d607d40034017802e2084120401796aa0cf4038800916ae2d641af801716a6117c30587ef0d5a204a00dcb55001e2d4c004895900361fbc5aa800f12b21ddc356885700e5006e00d8881128e1fbc314851f05720a8a00dcb5716b20d7c4ac86ad0ebe00dc22f860b0962261200bcb59002604ac5aa800f16a6002400b87850025005e01b8b590972005c31589590fde006c4408947029625643bb86ad0a9214343aa87c9134e026c51b401b8652020200bc9590ad21ddc3568857046a1d4c337401396aa003c5a98ef90972005c024801b19ce02e475b8ecd002a3e0c356877716aa15a42548db71aae06b41b085911cd205c41b48a470b4200245ab804916b20d7c01b8faf094625640098cd71646038c11184f51b7e0f3417581b50bee298c6d081d88173003c5aa801700122d4c024801b093a2d544ac8e7d0d5a1ddc2b48d5719ce05c45ab804916b20d7c7348037035a12e42518ef91d9a004c75b80b91f0610a406c8881128e018c0a540d992b200dc356845f0c161cac4c240498c561d7c2b487770d5a152405b8a410ba201ac42485a912fa2c2c11e401b80362d64218800916a6005c5aa800f12b22d5c25c803716b20d7c3f786ad0eee15a400980491102251c33787150c060ed43e9850d029502e67d784a91b6e0d842c88369148e16842d382eb036a2a244c084f51b4236aa031c50d0c6e1d52024c6ad067a117c305872b092d006e5aa8b53001e152400d806b0d5a09d200dcb5900122d5c315801709c6003c24e8b5512b239f47348b53006e3ebc2548db71aae06b41b08591097215a43bb86ad00263adc0318881128e07041b48a470b42169c175801b00123be47668b5509460b0c162888112b2355c0d6875f0a921e5440881b51f0625a44f58471139604e4024850b0b7e1f2428682d480c71fbc4ac80370d5a117c305872b0d1d006e11880f8802f003c25c8b5516a60ca400b865f1102006c2e98af50b8d006e194800f0972005c12a83150cbe2d545a980630eee1ab40048b5716b210c41af843f1102251c14c83b50c061c4c3374017801e2d4c3608063002e2d545a9800f006e12e40048b5716b23adc5aa89591aae06b4673817106d2291c00d83291f5e128c77c8ecd0102220435b89471f06368405c8dab09ea1fb205ccd5719ce05c42548db71b4236ac54b8dbf19ae2062040cb57062625cc130825b08e1018e5aa8b53001e1ddc35688570c8a25642b48753029501565308470806f18ac3af8b1905221e9200bcb5516a6003c2a486ad0eee15a43af84b912b21b045ac862900261fbc0048b570212064c315801716a6003c3608b590c561d7c10684de802f08344b9401390ae08d43a9866e801f03642fc8cd70fde33a452e8361147e160c1b48581169e003c18c8e690f32355c111849f0b422d4c06c8209043a0a1c0048081008a0d0c01b8eb7002a287436384c31cd22d542708faf0026261c315897f0eae0fec02f85070bce211c235401394520f3417580151f06355c5ab83e71d9a2d542518ef91e923684153823905fa004c1bc89c1076610c43a283c105262622009c5f71eba2862007c0d90bf200245ab8b4f01b22d4c5aa80370972004c31584e30ebe003c0048b570c56138c3f784b9169e08245aa86ad00aa05cc0d9888114de17cc3958250801f0d5c2098017001e22040ab4013806e18ac30c89870fde1b1c7c1806319d229746ab817106d22d3c3cc8cd70446127c1b0858101b22d4c5aa84e1001212e475b849d1cfa3ebc2518ef91e9236841538815042e169c17580b900122d5c25c875f169e2d5453085f5021e04dc00985eb0ca61edc283822c817339a440885ad110a3b342cb8edb12fe0be43ab855b07be0d42031cb5516a6018c5a9803701b200245ab84830972042402a4063847203645a98b55006e00245ab862b09c61fbc25c84830c3226dc28b854f030a12344f7405580122d5c31584e30fde12e43af8b55112a01541288063045a05ca02ac54f00c22d3c5aa86ad095a248411880dd0346059201bcb4f01b208240048b5716b20d7c2418037008a0204094403781b217e425c8b4f01b22d64241800916ae0d7c08a87ef0c5601543cd803709360f2411982790fa6355c1048b5516a6128c05c805500122d5c5ac8109051502e605c887d15961fac08b852109b1045e17a8aa713bd02e673e849d19d229741b0817106d216045a7879919ae088c24f8e690b42169c5ac800916ae0d7c24d8ecd09063be47d78da11d6e0a9c1758815102206d47c1813d030a22cc29880b9058a0e440af856b0a85042635b841280ab33a46ab817100122d5c06c8b5909062c641af84c31b4236ac52e836910563adc7d783610b0218ac3af849d0fde))))) (q (q (q (ReplayFast.packedGroup 6 0x7663c68b568217052c4a38349092d010e01a813f0fde0b4201bcb55092e190c4a088ca806b2d4c0ec82c7000e2d3c1008037027a076c3b48699031e1ad41278b5504b633a40038b4f070a355c0b888531bc229741b482011b4220ac5148175006e1a643d78e7d156e06ec5a98b5509463b342d5813d03b20dfc22382c70576076c3b4818f0d6a2d641b78429049e3d7c16682470c261fbc24e83f70d3a00d40038b4f16a61a64100813d03b61da4127818f048e2d5456d8a210f7208f40a540359e92084c2e0810b1e922d641668b5509463b342548db71ebe36840038b4f04021e646748de1000603dc38e80dd08ba17ac01a8043034e335c1a384a10a723b0c76b822513323dec087820f021211b41c58f510ffe0c2c77c410b848e094432d85430216090212dcb570bd22b6c12d87ef0f7208f4433425b86ae0fbc418410b8a1623da01acb590766042c1bd8035074908f62a18837128d07660038b4f040200dc34c813d03b61da40c786b5049e2d645a9816916ae17a456d812194421fbc418812107de0d5a0b4cb55000e2d3c100813d03b61da434c818f0d6a0dbc214824f16a6091c3f7812101ee12c438e80dd049611740b485dd045a227c451848482430e2424b89410b4900de5a98b5509463b346748007169e0e146ab817110a6378452e8369040236844158a2902ea36ac09082bb153239f455b81bb0b562d6401b8b57059a3d247c18f5f0f323adc35d869d0426170408a81cf021215cc7bd8999044a3b5c7608cd704c1068e24e83f682432d4c5aa84a31d9a33a40038b4f070a355c0b888531bc229741b48da1105628a40ba8dab1cfa048444e8a99156e06ec2d58b55000e37846748b4f070a355c0b88a5d06d236844158a291f0600dc0908dab113a2a645a984a31d9a2d645ab82cd1e923d7c3cc8eb70d761a7410985c1022a073c08485731ef626641128ed703463b020ddc49d1605068e6d08e7d1aae335c130406796b23be426f80668243001c09d813716a600dc5ab8f491f0633a45a783851aae05c44298de11b4205d43cc81bb048201d65aa84a31d9a2d64166835f1ebe355c0b88a5d06d220ac5148dab1cfa092454c8eb705d61aec2d5869d0426170408a81cf021215cc7bd8999044a3b5c7608cd704c100de6748007169e0e146ab817110a6378452e8369040236844158a2902ea36ac73e8b530f3217a456d803703b60aec0e887691b6e2a6451084a9156e335c3da83471606128473985c31cfa2adc73980750d6a3e0c5aa84a310620fbc77c8078806f001c5a7838516a62b6c7c18b5919d2355c0b888531bc208046d081750242063c5018a2119ae1e745aa8ecd09463adc17585ab058a0f9401b838306f203c201bcb5509463b342548799006e258c0b88a5d06d220ac51486bb0d3a3d7c5ac82491b6e0d1c2508e730b863b0476b822505ce170408a81cf021215cc7bd821f0ffe3be41f7814a8243001c09d813716a62b6c7c18ce9169e0e146ab817110a6378452e83691b4220ac51481751b5639f43cc8b551d9a128c0908007169e0e143b481bb16a61fa409d8b590aaa04dc7c18ce91aae05c44298de11b4205d43cc84a91442335c3ce803712c63adc0d183ef0295068e7668b590f323be412085d71b6e096c11e4121913a14cc6db8a990d6a12a455b872b19ae0d1c2508e730b86048403a85ab1d6e3b040d183ef0295068e766869d1dae08941738f5f16b23be412081a304ea076212bc1a30ffe3d1c10f82cd04ad09d61668f46833b073c76b819c83b33be426f88c30a720b9c76185c11dae04543ff81d884b7096c57f426f8ed2182434742478a9a257a0d1cecd1ebe3b5c0ac88c31332172c12381a284c305c46d58db7153212a41a387f684af17040f541d9843e0762123cf5f1efa3d9c224415f9e92057a11ecf5f05d6355c0b88a5d06d220ac514881102ae39a473887171d823b5c0ac88c30b76170408a81cf0212335c2b983471ef6128410f85390639001e5aa8b530ebe001c11c88790ff61ecc3d686df0bba2732111c77914ed06d67a48b5716b23d7c16681b4843b01ac36f402396ae106c0114209871608220cec2250339086e0cf883884331ef448841a3822a068a106c109039d01760b887bd00b90826236810882bf3d440af41eb822a07667bd81a38346073a0dac16508ed068e2b98108833b19f408441938d0221620afcf4916ae057c39985730212073c18681818b9605941668f5c82ef3d440af41759cfa12742d341698cd208e421f8bfd158a0d4a0b2c8330b91057e4198f6a82b33b7477941579db616ba09cc3610b21002e0058590825715fc2c8412986c21602092c00b0b01045e2bf8580822b3ebc2e7410f9f5e15e2084cfaf0aed03e619684c3122a0c5a071c175035e06b46b8820b12ea36ac24f8a2913022a2476d8ef1118620cc7b48dbf12c639c474285591d823b5c77682df1ea23d9c7be846d05c2002c2c085a1079a0bac2d588850b960c3407182c91fb1038e0ce84c3043103664168b5281731f645aa400980122d5204fc74b16a502062a58b528043027c010407386ba095a024c26f0a4500f620a8176806f006c1534011825a0602006c00d002100ce15586ba8037070411140159cfa12747348361095236dc2c889c90b4e0da41758a471452204410d400796aa001c2768b52801f) (q (ReplayFast.packedGroup 6 0xc400f813d027e200c51a408995ca1b0a018c01f16aa00047af8b5916a6128c0108ce714ba256473e8ecd000e378477c84b91b42065c01885330ed2078c6ab817109ba20ac6d58a2902ea022425c801f027a04fc09b813b04861fcc51a408985f6074454c8ab7037616ac04484b9000217a456d853f0e5e015c23e83e1024628e40c8815102820d9a044cb571e920b341af88850812170475b8f8300661a7446181b513321a6c7bd8947152e15c466b838b04c22832018c02116a612e45aa84a319ce3b34000803101e1007e010801f16aa24b431940758042339c52e80071bc2049c6ab8171095e04f47c1813b026e00045a983ef048236840ba8075152d007e5ac801f16ae0d7c1668f4909762d540008f5f16a6128c0108ce714ba256473e8ecd000e378477c8da1032e00c429981e31aae05c426e882b1b5628a40ba80890042339c52e80071b42065c6f084bb1d9a2d545a984a3003e00c429981e31aae05c426e882b145205d46d58ef916b22d5c1668f491ebe39f409e813f026e04ec7c185f515321fbc55b81bb0b5622142e08eb700661a7446189991ef615cc18681cf0212307451b408988120bec7c18a99156e06ec2d588850b823adc019869d118626647bd85730ae20c341c581cf1ea204243ff869b1dae251c54b8ec119ae0982018ca5d000e36840cb81171df22d645ab82cd1e923d7c6f08185031a063c26f8a470fc2114c12086b7145204ec01884f91d6e3e0c10b817505d616ac44285c1022a073c08485731ef62664461869d0d761ebc0b88d5702c21b2a042cb550ad22564068814b10ae14343e986dd146d007e5ac801f00422d54496863280a7280c510814a80773d7c5ac8ecd00661a7446182e71d823b5c12b401f96aa2d4c29f8adb0bd212ec000856912b2001c0858b53000e0ca425d8b55000215a40108959027e04dc5c9813b0bea090c12087e10922137c2998a0303ce1e8413e80b109f600ec00f80850112022c0d5834f069a014c23f812116aa0d7c4b9822f0ea6108a090c19108ea0de460e8284821703c40e981d108e614dc02b872f13ce11f409183e1081e20c441e822a81e30ca456d8b5512b21ad40c684df058e09044a3803101ce1da402140e781d219bc39340d1891623b2061cb110f0d028e66b8e7d04c2030454b409b92b2162428d8166810f18240784059822a3b040ce405792b2015c02c851b0c5a039c0b34021800200843608b52804312e4010407d8a7e11f43b1405193ce048c04d87148043001c10080510042298412040218002001c1008b5300fa076c3b481d100422d6435a83ef00862d5c1af80a704961cac0a5407d810e2d5c003813b000208040288b5300fa2d641af80a316aa029c120822e814f2d5443c8928814711c4120842b0fa60fbc5aa887912b214340a5408796a601f41f78201010e2d4c03e83ef0d6a2b6c395814a810f280c510814a80fb001c09d8b55000215a425183851aae06b41008da1032e045c0288b5912b2378401082430bea09040eb87e1148e124451480c3042e13ec13e8eb70f422d5c0e0835f03d208bc34d85ed0d450156214823712b5014609b818d03a1007649b876709e5000625c8007169e0004100801d00aa001c000807d16aa2d4c43c87f9027604dc5a7805105ca090407b810a803b076c0e8818d169e014410083430146090400e886d014e0c6a03ec13b026e2d3c10088b7068609040eb8317014e21b202ac4b9000e00040068b4f040201545a78001001a0634312405583a204dc312400189720002021c5e915b620c201bca210e8100d63e8894d1205000601a8b5316aa1f4457a800110f225343fc808680032d4c0038b4f00021a641008035049e063c01b854316aa1f443f78173032610fc4c4403796aa2bd43e8835710f2200c1ee4001806a2d543e88b5309463b346748007169e0e146ab817110a6378452e8369040236844158a2902ea36ac73e8f83006e00d45a98001027e1fbc1684001847e04ec09b8241000100de15d81d115322bd444a8ab703761fbc2d580371df20084309806b032605cc02181a3087e220443f822d1dae29ec18b847d044a1ffc41d82e7160a057a01bc05516a900860c684df14c20902000c007027e00d47c18b5316aa128c7668ce9169e0e146ab817110a6378452e8369040236844158a2902ea36ac73e87ef140a3d240108035000e2d3c1c2813f0fde28147a4813b1f062d543e88b5309463b346748d5702e2214c6f08a5d06d236844158a2902ea39f43d78471156e06ec2d58af5006e2d5400084df0a5a253440f889a806f184c14481a30d3a084c0218ed7044a057c3ff8ef9124a17fc01b402183ae25cc04e81e703c201f40038b4f0402075c01a838516a62d5404e87ef026e1f4402a802080fb39a424e8981160616ac75b88110d3a084c0688879047201f2068cf491df22bdc461815f0ffe3b5c76086131532120c2408f5d064a0fa202ac87907b900860f38b550fa2124457f843f049a1f842848521050e13ec01080d080873b0475b403596b200d40218007169e080409e81db0d662d4c56587690d32114c0c7824f02d22d5c2f4812080872d4c01a869b1596001c5a7820116aa010c0ed81d10d661da422984b10fde042c26f81d916a62d540038b4f0402010c01a81d108a61fbc57784510d36137c1ee8a2f00a9) (ReplayFast.packedGroup 6 0x15a45a984a300662d5c7a482cd0042014400a813d027e0a22028c38705f6339c5238eb702e228a417588111b5616ac34e8a99110a230c30985c113323b047bd8ed70ffe3d441c5846d00a602e2010cb5900662d5c1668f4916aa2d4c2518e7d003e127473480071bc2355c0d68da1032e04a44e485a709723be47af8ecd030a291c5148981160616ac44285c10042005409e813f0511008603c887d03821ebc30981a30d3a230c75b802080672d4c5aa80010ad2001c25c80150fde256456d853f0bd201445a9801f0fde2b6c04b8b550002001c25c8d570d6a06340c7872b007622040198f830a860c4c4a0849680a314cc3b4872f00a211f40e8805707c2048c4f38043045620f42074051827a04fc46e85070c1d00565ac8b55003e2d4c00a893510f212ec0038051024e0bec1c08207000211cc35a807d16ae0d7c5888b0900ba2b94042405996b20b347af82f71f063adc02c4085806e1d94327832280fb1fbc56d87b90c92125a028c01f16a600540038b5510f212ec5ac800100c62d5c1af807d002a24b400a8b5307de19bc7af8b5916aa007c00084a500c62d5c16684a31d9a127473e8e69000e37842548d57035a06146db81391392169c6d08197148e28a44c08b030b563d241af86b510f200dc0e087af0c26068c34e82130b821d943b48569126a1fbc5888b09162e12ec4ac805116aa128c766813d1f0604540e781090ae63dec4cc82251dae3b0475b40518dce076c46982ad01361c54572860305620c8c41c863f0f5a0144042407d8a661da401b86af000e2d5443c84bb000212944ac892d00fa2d5409b813b048208bc053407d83a2059c486832f0471018e43c893515b61ee4324838880bb2d542b48215083100a6000895900ba224c4ce401596b200a45ab82cd1e922d545a984a3000e368477c84bb1ebe007c24e8e690002256473e8ecd1bc212a42b4801505f636dc09589c90b4e01f473e801f093a39a40038de10952368425d801505f636dc09589c90b4e2d640148b5706be2d4c3f78b550002256435a818d031e02240b7838503c60e0417b8ce711a63e0c52e8197148e28a403187610a3e23641404089800e063c0c68e7d003e12747348de10952368425d801505f636dc09589c90b4e18445ac802916ae0d7c7a48b531df22d546ab81ad032e291c514807910fa22043768089110221f46ab8007031e063435a8b5916ae0d7c77c84bb1cd200044ac81e703821ebc0d08f830852150c18983d7130a0c84200872b0b320732044c6e703b6339c10181710f5e06847c184290a860c4c1eb8321080d01f61c3847319ce355c52e81711d6e065c4158dab05d628a454c85ab1022184c442869d1d8217044618ed713321ffc7bd8f51071611b402980b880c71ad45ac8b5706be3be45aa89590332114c22381a10f5e24440b18063133901e67af8b59059a3be45aa84a31d9a007c24e8e7d1cd2001c6f084a91b420bec6db812b1392169c6ab81ad032e291c5148981160616ac44285c10d6a0d7c00080370ed2234c0cc81c10f5e3adc30988111d821a7476b88c30ffe26647a88f7b071611b42298053821e083201bcb5512b2251c2b48b590fde052c2a786f30a1a1c7407b88f30e5616d4212852b10ae2b9457987d315b227ec158837b0cb60f2c3208526802b2d640148b5706be2d545a984a3000e3be425d801f1bc204f409f8127026e04ec7c18d57048206b400a8e7d093a39a46f08d57035a36840cb81291392169c7c18b5509762d643f78185148e28a40e087af0342307451b4015845e00c443e848d1d6e070400a4031800224a2014c01f16a62b6c00384bb0fde2d540008959006200a45a9800100a500a6239853303a206f43b487a100ae00a4450803680eb1ad456d8b550e562672029c6b516aa2b6c4ac872b130900ee35a8adb0e562d544ac8947029500c65aa801f16a62b6c25180071b423be425d8b59093a39a473e8ecd1bc204f4093813702763e0c6ab80970bd206b439a8197038213744158dab0b4e28a44c08b030b5600cc2eb8a991d6e00c2019cb550946127473e8da1035a065c6f081c109ba169c734882b145226045818ef90f5e184c73881a300f100c673e8613007500a63f78b550ce2279c137401f80022d4c3608029000e014c00f84b908e500864cc8ec11ef63b5c08787ff039e3d44104401f8042339c52e8d5702e20da4029802900022d4c5aa8031003e001c25283ef16b2128c73e8ecd1bc212e417d81d10a6e36842498a47013636ac51488a7153205d455b81bb0b56010c5ab8f4906be102475b8f8300661a7410981b5044a3b5c76080a2808714fc4f3804280a72d4c018802900a63d245ab8b55000212e403a8aef014d01565aa887916ce123c044405397260fbc25c80528053001c0c7818d173a061435a8031003e2d4c5aa8001094a0fbc401856916b2022c02a81e300720e040c188d30406026c03e8b5706be0ca43f081ed123e039c33780df0c161c4411a815d06f61e2c01484ca80ab022c00381850042339c52e8da1032e291c2548db702723784514821702ea063c0c68b9d0062007c5a98b5500020fbc5ac84a31cfa3b346ab81710f5e2adc0dd80a30b56068c34e80550d6a2b6c395814a80ab2d5c7a4835f00aa084c7c180f116aa2bbc05340f196aa128c76681b5044a3b5c7608eb68117))) (q (q (ReplayFast.packedGroup 6 0x21a036c06d16a9026e356809a81170d44045408981122d6a093c77515d1006e3d58b4f19d21e6400d412196221e0a08bc4dd02e904465aa894d0d2a0f740a587c913ce027a085c879131103c658980f080e71f9c03940f192ae088a073c7ef10c21b32068c7bb0755030e3f78812817321d43ff40a78fde09440188a6e8077102c1ae87a8804300ec010406785ba019a051cb5306be120c246858c813f158438e870e81372bd430087750c35025e0f981df16c9023e01d8f4680f309ac03c408b82460f1c3984089896a0d944df40878a421a22042c351147101f66f084a080f3050c0a2824480eb08e43a2406d96b20cc411685c680cf25f429d40579ad2015a031c521033501763118ce880b30b8c04740579aae133c2a240538fe23b02028c66b056901364d48b4e808705942e583971ebd00ee1668876806f180428f8781056900d6199858e806706bc523403192b21a3a000c00116a613b45aa4029868212cc244401790f2005a013cf8303d5007e23384c8803b2c2400e401795ea00d200ac2190381001e7c185728003001c5a986c10001001e25c8006801b2d5c56d87b9003d001e003800d006e0744100820716a6005c00084a516aa15a44a88533006200dc0068b53002e2d5443c8b59002a0d7c0148857045e0f6411882c3058a00ec01389350ff21fac0194029800e003429981e7006e07440fa8203040207ec1038b55000215a400b8b5310f2254400a8b59086221c428486c30c061f4c47a83b7078a0f0c38180df0ce60cec152835b055e1fe449a865b107200a43be89e880632d5c56d85e9006225e42be403b96b2044427e83910df100de5a98017001a04dc5c9813b00762d64006813702760d7c5aa8037048208ba01dcb5716aa21e40008241140606445108379045e08540a5403796a62d54000801710f21b0c11c403188fa2d5c2f4876911ba1df44f383e1010d00a65aa856901a1003600b800d16a600042528b55002a00a4018803716b20d7c2238b23031a1fe42188667048220a4020850b009a196c0018250806f000400b86b5001a2d643fc8b5316aa1294018835f126a21e401b824b0e561aa40a5403796aa005c5a9800110f21b0c11c40338d52052a018c9350ff22d5c15987b9165900360c68b59002a063c013800d16ae0b0c110400d802e2d640c6818f002a009c00686b500022d4c120837504421eec56d8b5510f215a44a885e90e561394328814a8053063c3f48b5916aa005c00a83750f762d4c43c89350d8900867a386f0803f225c273883e802f00540038b5309722d642188b550002256400f853303c200a417d81d1070e081c101856900620b1c32f8021081a1d4c43887d3002e180c1db870316ad00c65aa8015000e2d4c2518ecd1d6e37846d084b9003e14cc0f18d57035a065c01482fb148e28a408b8217070e339c0b88dab15320fb417585ab03a2080c1038b5903c2079c3b4800112b23be47af894700622d540008007097200a42b4801f03a2080c29981e103ce00545a98b590862003412a832912ce090c18a8377022213f414c85eb07760ed433983d110ae2d5c3a288af0f4100c673485f70d3a230c173801716ae3d241af82cd133200dc0b28f7b0d66014c2b98f8304d6107c4b3859908b1005e2b4876912b2005c0214029803e2d6425c8015026e04ec120865f06522d4c3f7833d16aa00044ac8569004200c42068753127221ec420866f07ca20e432d860b114a141c4f38726804312e442b8aef045e22b44b98379036d007e5aa8001002a001c25c8b5908620614333801f0c2200a45ab835f00420b1c4c4865f06820a64381837b0776215c301880c80432d640148b5706be001c25c8015003e00843f78b55000215a40c686b512b22d4c01b87690eca1d9c0ea88d301a206645728af30e4620a2014c4b9002a00845aa80d900520b1c19e864a80532d4c000803a8043199c0c684b9001a090a00fc0150cce063c0c686b516a612e45ac8b55000204ec3f48243048215541ba87ef067a1eec41c884110ba218442f840d15ca2bcc125825d0962052a00bc51b0a0e136c03688dc802b00045aa8623002e2d5400a887916a500560038021024e00cc73e801f093a39a40038de10042005c00a838103f636dc1c28ce714ba12a409c89c90b4e00045aa809b19ae3d7c5ac8ecd173a06340c7802906d228040f287af1302184c0dd81a302ae2d4c2518935094a229c34e807d16ae3d24166835f0426170402c4033897211ca00bc01f093a39f473480071bc200841c28ce714ba36840cb81291392169c2fc84a91b6e1dfc5148b55000212e40938473031e06345ac8033058e2d4c34d8cd700521ebc00b8b5512b201d200bcb57002e019a019c01f000e00845aa80010ad212e409384730d6a00545ac87ef12b22d4c0ad8947085a19bc5728af3006617a45ee8b5706be00da00bc35f002d00ce394845d0562193c32d40218042007c00a8b5916aa0004003803316a621e40fc84b900c616242998b570ed20d7c053803710ae279c11887ad013e08e2019c00116aa0084061801f002a2d643f786b500662d5c1af8b5302b621e401b876500a22b94158885080a32d5443c89590cd100ce010801f16aa2d4c03140219cfa007c24e8e69000e37846ab81ad1b42065c09489c90b4e12e477c8f5f16b22d5400089591d9a) (ReplayFast.packedGroup 6 0x8a400c8ef91d6e0d6476684a91ebe39f46b48d57035a163c0c0839f099e06140478b4f19d21e640fe8a8f140604a43eb8cd7003636844a28a21162a0dcc10881d90f6a085c0ba812b004206fc03e40439b6e291c021862116aa08e43c0851f0ad2256449488c10be217bc16c8af315ca1bdc37f80f70a9e076c3b386ee80872d3c67487990326010a11bcb571e9205740e182c703a22d3c674879904072a3c5ac82cd1d6e0d642548f5f0302133c6d085e3162a085c0ba8657110a170408a81cf021204ec4cc88c30d3a1aec66b821083a32d5400086210f02147c4ac8929118217bc4ec85f115e62b9437f80f703b61d9c56c84b083872d646b48d57035a163c1cf815d059a07047af818100aa36dc6d0865d162a085c0ba8657110a170408a81cf021204ec4cc88c30d3a1aec02b8a62811f147c0e8892880a700040328b59028608a45a980191df207045aa83591d9a3d7c6b48d57035a163c0c0839f099e01546db805315b600045aa83591d9a12a46b48d57035a163c0c0839f099e147c4ac85ef0406378410581290cf6258c6d0802680a7291c5a78ce90f32064c021ceb709522c5410b81750cae2a3c56d8e7d1b42131c66b8a6308b6009c0108de104061ed2013ceb71452085c0ba86570d761a7446182e7098e12840218053011e009a02ac1850491006600081c116aa01541f78b4f1242037411582c3061606ec0e184710032069a115cb55038a0fbc1f1824b02960234490422980ca0ba2028cb5515de2d4c34d82390cd21d1421f82870e0a1c1c028421f8fd600c20a2c775104a17520a1cb5b05d20196000814502862d64115821f095235a46ab81ad0b1e0e7c5238db7045209043f783fd07f23d7c73e818116aa3b343fa835900ca050c0a2822904820ff45aa800107f2090c5a981bb07de071449086b50296092c04640659cd212742d085a700ca2d541208b5302fa092c0e240659df20c4c5a98eb7065a126411c865704b22d5c7a482cd110a17046d0865d162a204434e88c31332043c1078109027a1bc43ff8ed7141e1c944b18de1039608bc032422b87fa2d54111422996b60ff45aa822396a601c4565887d09a21fac21f8984821b2d641e4810c8443027c21b87ea843f2d6c0c2861c84332d4c356860115ea1f4452787130732027c38c871f10b2186c28b894912ae235c4f289fb08720bca10acb5304720bcc05784fe841b2d4c34d8acb0fd6094434786cd0a3a01c43f2812313860d22104cb530a9e23cc20142038bd21d7c1be42018a1608e405541fb96a61c7434f87ea83eb2d4c5aa81c50c2a05f20e9cb4f0c66074c28f892b1119023638e808d0e4d07ce269843f0cd107ae6b48d57151e06b426789111b42178a0f4cb4f0f3233a46d0821083cf14844f04059969e1dec02c41e582fa0cf403841df8a82250c0914073896e01ca0edc7510295076613e897083a72a145a741d18f021c2415a41cd96a624d43dc86c482232014088401f8672105c253801e836f04b40db40eb8a3e1e042f7866f0aba03ac56841c5929a268202ac78102420074310851f07de1cfc2f8814b124216dc02a40439d6e28a435d8053008505f60be8b5282ef2d6457a817711d21f441a88567047214ba0e0c379134906f65a78ce90f3211a20ddcb53003a048431083ef129a21e40dd8207140619a40a588570dfa08c425841bb96a60fbc4a688790cd2052c42b8ae50a9e08c4114872b12621bfc1de401787de005c0a541b7802203fc30181530d261a1a0d5c0351ad220240d5403b896e00ec1348362836b33a42758d690e7206ae267867a83471fe456d893509ed06865a787c5050e033c18f419d9b6e35a46ab857a82fb24d42cd416795b624d43dc839a806737845148da1006504967348d69024a27241e680350cba3d2402b839502fa298c250816681a30ecc06840b98b8202e2068c50f01a213fa079c89501e505ae5288b4f15ea18042b0809f119e2aba0abcf4916ae1ed4431815681e71fe449a814b0f6603b40b580f30ff5065e57a81970295066e3b782d2832f29445a7871d0ac2027c0ca875c832713ac6b48d57099e2a3c33d4191871a0efa0c1c4bd00f2185a095ce7d156e04aa047c08f1e9104960d7812483030e7c0924015802a0e7a09fc13f073d038e7bb80e28273230c10f813882cf17dc32b869d04ca1314442816682ef253440f412b893a04aa013c8c31dae0b9c3ff85c1043e009a0b9c265098905a63928a0f02d1059e76b816682e3213428e851482cf230c0b3416f8a3a279a0b4ced702cf1ffc0b140539cfa014a0b1cb571e92001e0bb8181022a073c084813b000e0b347ae86f0817317dc05c416195b60bbc118415f840e1dec313413985ce04e209ecf77027905766d0882a828322140a0415993022a2434e82130b8204540e781090276266446182251df23b5c58f8a0f1bc207120abca89028104e62e58026804304e4544869d11860b9c13b8a0f1dae1ffc10f85cb022a073c084813b0042001a0a0c5c101731a7408a88c3039e266409d810880873b5c0ac88c31332010c08a81cf0212001c05c86f080cb1ab40324029885e07fc01440158666005401a413f89d6297431c40079efa001a09ecf7d08d9043e7bd810e82773dec00341399ce60f6a08acf83022904de7c1857482572c0c2d54129942a127a043c20702c2)) (q (ReplayFast.packedGroup 6 0x12404f86d513ce1b44154412b867a092c179405396aa2b945798857002e09ac4b38b530472188422a83d904620b14161846305e613fc3f3832d127e24f420f853705420b3c35581d90ca900a61b7826b0052061424180550d7e14c416282c308ce014a091cb5316aa005c5ab86310bd203643dc8adb0122052c2728315087e1942086c00116aa2d4c11c80170c4204840be893510f200743fd860b15b62b545e887bb0f5a1ecc5ab858510d60dd449080030ac2030c5a7834301ba03f402484f1013e248c36a86d10cb101261b783d90d6a11c4024804b07660bc44cf871281fb061405140c3803a188430f84a50b6e048c16785fb06e1022e00b826b16aa2d4c01b807104720cb426883d3087e2d3c2b488b481032d542768b5280fb2d4c4b780d90999014e3f38043083e2d92028c29d053219b4509404383c21ec201bcb53159605f200bc05100862d543e880010c422d4c44a8601006e2bd400b823903360204029843f1292255c04582c710fe21ec1168491154201f41ef80f70b26171411385948117010c5aa87d116a6225457a82390fbe0d4c0a5856701160944443408196aa201c1e3822d0ace0d4a03ec5170296125c49f835480a72d5442789d10cd101465aa84ed16a5010e00084a900fa3d7c5ac8e7d1ad2355c0d6858f03020e7c5aa8ecd06b22d4c75b823900a6030c3f980430d6a06143ca818d031e28046db821702ea36843f086570cba39a429d828b093a01445a9863115b614fc395808113b901465ab8f49059a0562021c0011ad2355c0d6858f073e010c0288a471b6e01f402980c30fe607040dd8ef91e923adc5aa83591d9a12a47af8e7d0302133c6d0865d162a085c0ba8657110a03f45ab8f49000201f402980c30fe607040dd8ef916aa0d647668eb709522d4c11c85610bda070c163874510ae08c43f540fd82961f0c4d88ce9151e131c5318ab705d2055a028c00116b201f402980c30fe607045ab81bb1df23d245a98ecd16aa35a46ab81ad0b1e0e7c028848d02ba023c5a78ce90f32080a021cb55008614dc5a9823900c9030e0298eb700022d541ac8ecd095201f47af8b591ad2355c0d6858f03020e7c06186b5030a1e545008db7042e05d46d086570cba03f45ab8f49059a04341af807d01861ad4000862116aa06140c68b530086038c0a589210e56027c56a8ad915e6092c12089fd0a421a1416781050fde1b32086ce7d1cd21fbc29d828b093a056207ec62116aa2d4c11c8adb0e56052c3e180e30fde02042a986a481c70fbc194899b062a0b1c07140c380a63adc5a9800116aa0d6476684a900fa3d7c5ac8e7d1ad2355c0d6858f03020e7c0618b571e920d7c16681bb1df203f40008b5900fa030c5ab835f03763be47a4805316a63b345aa8d691aae06b42c7839f00a212340ae808f169e33a43cc820281fb291c07e8e690fde14ec145849d0b42070c2d382c70cae074467481eb162a056207ec35f000218845aa82390652266c18a82c7087e251c345832f09e219bc0a587c910ae153c11882110e4d038e21f89468187010c29b8b5516a608e4032405380022d545a982391d6e0d6476684a900fa010c7af8b591cfa133c6ab8d6906de014c3f9825f04e209cc7348471093a07d429b8ef900ca2d5c7a482cd018600045aa8b530472014c021827100fa09cc238853700ca2d5c1f887f316b20dbc241812b091a0434118808f0fd6052c4ce89c5000a10fc0f340c39b6e030c166800106de07d477c8eb716a63b342f68da10445030e0a58497133a00c44e28251000a335c1968349087e2d3c67485210cb607a412087990a161c9407e8a0f04663b5c05681a70ffe36840dc86f11bc2038a032cb530c4218c456d853f037e1f5a029cb5900fa3adc5a9800116aa0d6476680431ebe030c03286b5031a368411b8b571e920b340e98b570d6a2d641b78b550472050c0e283ef10f2208c11588570cde052c3e984430482000c2a781ef0766036c1df871307d6081c1d4805312c9074e77c81d5044600043108b5516a6266c12182290b3e0b1c0a589210a4207cc395868515e62b9456c82cf020a1fbc366406596b2010c03e80c306de00045a981d316ae3d240dd81d5047a0dbc000862116aa08e4032899b058e07cc4a3832f10ae052c3e4823104221caa11ec00116b201f41b781bb1df20b3475b8b5506b23b347af8da1044508de5aa8b53047218c456d853f0e56052c3e182290fde02042a9812284530fbc5aa806513fe266a111ce7d1ad2355c0d6858f073e291c0c08e690b4212742d38657110a17046db84a90cba2c54408869d11862664087820f021204f437887ff1dae283c392805714c5084637f86fd1016279a0eac22316a906ee0dd8b5483a714dc3108b5516a608e43188adb0a7e1f5c0dfc0810c8d030e1b78b5316aa00040c2848302c212340478b4f0c2e1ab40dd872b0296251c21f8065079e0cb40614143969e016c0e9412b96b201f41b78b55030a2d4c24684830462087c5a7407d96aa13b45a94065887e253426940538ed21d7c0ea40438fde01940a1822916a63adc0008b5506b23b342548d691aae06b42c7839f00323be411b8065028608a45a980191df200045aa83591d9a3d7c6b48d57035a163c0c0839f099e17a456d8053058e010c5a98adb000218845aa82390286014c16384ab00ca) (ReplayFast.packedGroup 6 0x39a43ca81170f5e204432b87250d3a283c4618ed705ce1ffc0b18a0b1ebe335c3968020806f00340f18039065203a428e89d9002e02fc48f4017802e2d3a015cb55005621e45a9402b96aa0064014801b16aa1fbc00c802b16aa006421b817c805700ac288824b0fd500ae5aa894d013e0442014c3791189007e3f7853b00320034099827b0036078c385801d0d662d5457787f50c8a267200ec453111d006e00c800d0d920614180880f0c421f743f7801d003200340c287ef0d922d3c0af862106022aac374801a803b2d541208b4f0fc62d642418a0680372d3c28f8b5512b217bc2af80950e8900665a984ed16a9005e075891e801f1fbc4e2400d802e00046b48d57035a163c1cf8621099e2d54766800d112a2bd45a98eb709da01ac00c8ef900fa006c5a78ce9122e2a3c094800f058e1a6c4de822d067a02ec3f7807f01da052c04d866f124236842b08de101ba0654514886f036636dc092400f8002003400b80190c4222545a98b5500d6006c5a78917047218040cd8af504c60074007800116aa003400b801d003e2d4c56587e500cd007e310889516a601ac00d8b4f068608e411f8af50c02007c5a781fd16a613b40c283430fd603dc30580dd12c2032c04181b300960dac298401f82961f1c1a982870e0a0c7c306400f801e1fac04f86d113ce1b544f6400f82961f1c3d983530d8a159c49f893d12fa017c3318507023e20d41ea835510e6067c00782ce803b005c0008621001a22545a98b5500d6006c5a78343003213b4135807909a21b143d9809b0306065a00dcb5515ea23842b489e7045a112c49d401996aa2d4c0358af5112a05f443c801d126a2b545e882630b0a247449186650a0e0f52006c4a91d9a2d5400b80011ad2355c0d6858f03020e7c2678b591ebe00a45a98eb709da128c00c8ef9001a0b34015815d003e2d3c6748917151e39a42d0804516b200046b48d57035a163c1cf800d005605740c08019002e007c5a789171cd216843cc8ce9059a2d4c5aa82391df2128c75b80291ebe12a476684cf01b22b6c66b814b0fca006c01b8b151b6e0f340de865714c617dc34e81390ffe3b5c0b9819d1bc21d7c03240459e9201245a7834316b20d7c5a9818500aa01144eb80a3058a0ecc268882f0dc101266db8193162a0f3432b88850b8204540e7810902762664461869d0bee298c6d084c6803f2d640008d691aae06b42c7839f001a00ac0ae8b5516a613b41af82cd00323be42518eb700523d7c2548ecd002e060400f8f4900920b1c32f8055065236846db8e690cba168458a83cd0cae22142e08115039e042409d899911861a742fb805714c5012600f8f4900022d646b48d57035a163c1cf800d005605745aa82cd00323be40148f5f1d9a133c024800116a6023a024c04916aa15a45a982390032005c19482550f6e0c5421f84f115e62b941ea86910d1a10e417986c515b22f444fd881d02aa16dc2c240499cd206042d08db716a6128c75b84a9041619ec58a83cd0cae22142e08115039e042409d899911861a743ea85f6803f00645aa8b5309da005c3188adb0fca25f400f82c7045a20ec32f401f801a00ac310801716aa2d4c00c80d902962b6c3f280370c6225f43dc85e90ad21e0411c84ed09fe1b14255827d016201245ac835f0c4223e400f806f01be1b5c36782350df61c52024c959065e0a0c32380bc806f18c42768b5906be0614241848d0a620e4c41785d7029a14a43df881a805700a4174400d96a62d5411c801909da005c5ab86310bd203643dc8adb14b6052c27287e507c211044f989f901ea25f4006850710761d6c3b288350cbe10e448b82c715e60cd45a7401996aa2d4c2768b5910f205f449a81cd04722f445ab833f126603f400c8de10d5a2c7c15c81448033000400b8b5502422d4c0be8ad510f224d43628b591ad2355c0d6858f073e00dc0e68b5702ba060425484ed01fa36dc5e88239067e16144998921018633a40c98b15042e2a3c5a787bb06ea0d7c7a487f909463adc0148f5f1d9a258c1f68657009239a40dd8019005611c2024cd691aae06b42c7839f099e04a4254867b162a2d545a982cd09463adc76689630bee1a7410985c1022a073c084813b1332089476b817309423684263402996b22d5400b826b0102022c5a9810d12ce050c5ac8081021a2d4c045836f16aa005c135856900520b1c43f810b067a154402a843f009221ec43f8af304960f8c395814b0f66121c116811b0bf6288c51380a902b6086a024c80d0a1217ec116897d0a0e210432d402996aa15a400b826b16b20204086896716a6022c1b781230052069c029812b00e622dc22182c3068626ac03c804b09a213e417980a517a216144358003009101ce5ac80011ad2355c0d6858f073e022c00b826b010204345aa8569024605740c084a912ce00a46db8ce703262c5410b8a8f16a608e40398b5906de109c13586310122197c18a82c5058610fc3f3832f09e21e9c3e98857032101ce7a482cd1df23adc1b783591ebe3b34267805311921f541f68da10cae131c44285c102560b0c0398e690bee1a744618999021e083c084813d0de21ffc76b8173094237844ac83f30f920cba0d3cb550ad22d4c11c874482872d3c1a1892f1312134416182f30d8a182c56d8bd10f5a1ecc5ab858510d62484014800301ba)))) (q (q (ReplayFast.packedGroup 6 0x107400b80190002001c31a80150eea003c5aa821916b2241c356802b16ae0034013801f05860b144218329006200a418a860b0005005e73485a10b4e195c44285c1002e00046b4802119d204fc00a84eb083a12a46db8b1519ae06d200bc8110d3a230c4cc813b026e073c08487db1596005c37189910fca231a018c41b0072078c0db87e0805b000400380150eea18d400c800f16aa1ab40068b53058e08640158b5916ae0dbc205802d065a0bcc3628bd10f7621ac3af8186805b003400080070c6a006400780150eea2d54356802b16ae102c10c8b5906de009c00f82c3058a210c5a980290c16000c18a82730a8611c409780ff075e0582001cb5516a608e416182c7087e0c244a38669065e2674337885707b21f4c001871308e2036c01683b280532d545a9823905860b1442182c703c61fac10a84ff0296035406b827d000a1e8c0a4824108e203ea010c019001e2d5400380f116a60b1c28f86f5043e256401889d901ce2b9456c81db01ed007e5aa8b5304720b1c58f882307de1f2415c882503f100560068019001e0b0c162884316a62d54000800703c61fbc00f400f9d9a2d543f78001000e18d400c8e7d001a078c6b480151df22d4c75b84a3001e007c6db84a90d5a1dd400580291cd2127410c8b591ebe00ac5ab8f49059a008400080070c6a2d5400681e300321fbc5a9800f003e1ab43ba802904322d644838033031a063c02b4033803200040038635001a078c3f78b53003e1dd410c8b59120e1ab4117809f133a0d2424b402180662d4c5aa807106920082019cda1035e1dfc2d085a70cae22142e08115039e042409d899911861a744088b15006a1972015cb530a7e2b6c3f28052805300043f7800716aa00340f18019002a003c01384df008a125200fc635030a297c0ee8b4f040e147c509895913621f8c3b6804d00ee1f245ac80930e9a1cec0b6848301320584377400f96aa2d4c3f780070c6a006400681330262071c0e586ad0eea007c00b8219140e2d6442b83e5013e182c128800f006226744438521087e0d2406482f3050e0c9c1164027969e2b7c1f9402196aa2bbc5558668803f1fbc00386350032005c503848303662d6405380610135006e0c580830199005e3ed898f041900565aa87ef000e006400681e3018a2c7c5a98879002a2d545a98879000e2c7c4a687ef0396168c1178668802b297c1f782390572208c3e4882503f1001e310801f000235a400d84a91b6e002c6f080191cfa003400382c7058a0b0c5aa8ecd16a63adc41385b110862aec2518207031a113401981a502ea195c00b8f49004e39a4408849d0fde1a7410980151df2230c0148019000e3b345a98b55094600046b4800d00360b14161884300663adc1638827157616c40c6844d002e009c408869d040e005477c88c31bc212a46db800b034a05d432b8f4904261fbc5ab801f00c2153c0b58b591ebe0b342e08999021e073c084813b0a861e24290802080532714018852119d21e7c27585430f5e05a200acb530fde000411c8b57005e078c49a801502ee0c3c1828511005a03a400180d0804f0034017820716a6006400081e306521f8417680e901c61fbc010c68316a62d5436682391242052c08c810509fe02d403d8af313f5005e0a68b5316aa14fc56d81c90fc900565a7805b0a3e03044aa85ef023a025403b8793124e0cfa003c01916aa00a45aa8001093a00ac77c8ecd003e35a400d84a91b6e002c6f080191cfa2d4c75b84a30042005435a818d031e137c0cc8da11cd221fc43d81af13921dfc2d38a290cae204434e88c305ce014c5ab8f4900ae001c3ff8ed7141e1c9401a87ae802b2d545a984a31d6e12740158ef91d9a1fbc00f80011ad2006c2548db70016378400c8e7d001a078c1b187dd03ae281c0238017003e115c305800d03c6075c239836300422d545a984a30fde00040158ef91d9a35a400d84a91b6e002c6f08631146a282c3dc8f5f19ae00543bf8027006e08b4443851d10ba003c490820901ba0cb407c80ad018e051c0da87391b42012201bcb5316aa14fc010802b0f9a06640b7800e804f006c6db84a9000235a466b80150efe282c7af8b530f72182c251801f0016378400681e3169e339c434851f12b2003c08088930b720cb440481ab015a258c0a38da11af6009a00bcb571e9207b46d081af0efe28a410b81750cae221400b8af703ee0c940258f4900563be45aa8b5309463b3475b8de1003636dc25480011ad206bc3bf8a290016085c0ba8657110a1fbc00f8329133612443f088cb006e031c0a78ce909d619744b186bb0d3a230c0b28115039e042409d89991ebe01ac44d404b9cd2204434e88c302c605943ff81151dae073c50781090e4a04ec4b189990cba012c7af401796aa2d4c2518ecd1d6e378400d8db7095200046b481af0efe28a4005821702ea195c24e801f1cfa00340f18b4f19ce147c478895909d6003c4ec8b591ebe19742a782cd146a005c734815880af2d4c2a187f5133a191407b824b0119014e5a987b915b6206c443851d10ba094434189210c8a082405a8af315ca24fc158404b80ba13aa024cd7b12c6009a022c491017e247a010cb5516a6128c75b849d00563be4766801f003612a46db8de10032000473e800d1ad2081c3c081270e922d3c67484df1b421e6452e84eb027e) (q (ReplayFast.packedGroup 6 0x197c0068185004e0c44133802903fa29c40c5808301420a540694029802a000c005801d004e0c443f98b5309c2003c00680071166120c00d8017030a0274035800902961f1c070816d14e500260038b5300160054270800f1166000c00e800d002e157c004402796a6002c00a84e1001e17cc0068007116611ec001801d0cbe0cac19084810906006c00b8185013a007c43f806b087e0d0c5d680270266107c04b4027804e052c3e380e102da25f4539402780d618d4030854f0abe039404286b90eae1cf415b82da803f002c001801d067a2d4c00a801f001e002c001801d002a0cf4003800d030a005c04e8b5309c20bcc38d860b087e022445f83110fe6287200bc65f03c62d3c1a18a5f03fa26ec0968016802725f414f400f8016000c00e865f06520cf45a9801516ae25bc16b8adb01b2024411687fd09ed002e5aa8b59000e003c1af8003001a19e47af801d0cbe0ca4734833d1df23adc5a98015000235a425180271b6e12a4356800b00521a6c6d081af148e16840168b59001e001c5a9802910fe303443d835f0036000400a80270006007432f83290d5a003419e863503c615a400985690c6a10fc1a180e5045a17ec460401386221fcc3338993045e182c04f880d0e1e17ec116829f02da1464285814b0f661dc4201801304fa15bc0598b0b162629b40f8402d969e33a43cc878f116e1fbc275822f0cba3b3404f8b15079a195c275865d16a6128c7348eb719ae1bac53183a70bee1a7446182e702ae1d02014cb59000e003c1af8001002a000c00e8b53067a00a401583110cce115c30582f2805718d41a18b4f0ad2014442b80748053000c5ac800f001a19e41744027800600745ac8007001e0cf407e400f96aa000c00e865f06522d4c5ab833d01b218c4007822d0ffa125a010cb570f7225dc4a18090803b2d545a98935003a005443c801f16a600542748b4f003a2c7c3fc8007001a2224422821c803f293c2b089f0803b00340018015003a2d6433c8b1f058100765a9800d00322d5200dc7750029005e00d86e0802b37840038003001a078c0008d6916aa3b3400a8b530946005c0f6801d1b6e12a40058027031a063c3338da1035e291c5148217003e0b1c1618241088e113475b884310ca1e3c01787890e162d3c673852114a213ac5ac8f5f0f5e00ec16683ed0cae00845aa8b4f0ad20c1449a895101d2135c0778a8c80433be40108329001e39a47a485f7028100865ac8315052e0a6c1df804f0159007e00e80011ad2001c0138da1035e291c2548db70016378451482170006199c00b8b5516a6128c00a8ecd001a007c0068003003a2d545a9802104a600a40b580f28053001c00180270cce00845aa8b53002e063c006878f06d611c449a887916b214043dd86c4803f3be426f89bb1d6e007c7348b4f19ce3d241e68a5109d6195c5ac8f5f0f5e221401d82cd017100865aa8b53002e001c00e8015169e29445ac802106be117c305817c804f007400b8b53002a3b345aa8de1000e000c00681e30c420d8c3ee81d7111e25cc09388571d6e009c000800d16aa005400b862116a6001c0f1888f12e6215c09381d700060084014860108de01ac467856702e20f94305817c805300740018007001a078c4478b53002e00544b9802104a62d5443c885716b20d7c1108388804f3be419e865f00520d0c4dd86e1004e2944300831f119e0a1c37284fa804f01a40fb800306860c8402388570c42003400381ed16b20d7c23c82050842166420a80270776180c40688cf050e158427d80a1019e0a3c043817f087500a60008d69095236dc00583291cd2272442b84a3169e339c528880d09d604fc5ac8f5f0bf6291c1668a291b420f3432e865712c617dc34e88c305ce170408a81cf021204ec4cc8f490f720244243822c804f105411d828d087600f40bd402196aa21e442b8b4f0d8608e200ec00d000e005c5aa8b53002a078c0c286c9111e25cc5a7848316b21f444ac87ef0d42216c2af8250802f2d4c5aa8007000600340f18b5715b6005c0c6818f0cce1ee401082c705860904421878f005e1e243858b4f14fa02ac290801d001e15a44778315121e10fc26b402196aa2d5c5a987b9000e000c00b866715b6007c1a187ef0636042c3ac401f800e000c3338631001a2d3c3c08569003a0cf432f84df0622003c21f887f045a1df42b6401d8f722b6c0f18879126a1fe429e800f15ad005e00b8b5316ae2b6c5aa8015000e000c00681e30fba223c3dc8019067a197c06c8329003a29442b48b590006003409380190cbe0ca45ab80d9067a1ee43188adb000e003c43f8c0d12fa100c27b814b06f21e5c22a86d30db608d200ecb4f0fde26ec27b86e1029e2cb200ccb570f722b6c0f18879126a1fe42ec86b101d21d6200bcb5316ae2b6c00a8b55000e000c00681e3030a203c18086210fba223c3dc8017067a197c2fa80d900322d644b688ab0ffa1784116809080332d5c56d805506f21cd42aa84f70bc2286a00bcb5715b621e40b388fb0bb22d6413e8055102e0de40d1401596aa000c003800d03c600745a98acb03c9001e0038b54801f18c4048400789da2d4a001c7ef000235a400a84a91b6e002c00387750d5a00640078b5316aa128c75b8ecd0c6a39f400f8ef9005a127410c802b00422d647af8b571e9233a416684eb027e) (ReplayFast.packedGroup 5 0x3416182c510860b1c00181e3065200e412a80e9062a005c5a98adb0015005e21f8b550ad22d4c11c842d09fe215c305816108e201043b98022801f00340f1800700120b1c5aa801516a62d5c56d87b90a92003c44b4013801a001c00482c3058a210c5a98b55058e006c00080150006078c0c284d503ba2d3c2a4801700d6007400f8013030a2d4c162824106d600440d4823080270054003800916a6005c00682c303c60b1426a8b4f16aa08e40358549058e0bcc27f832d04fa07643d1824102a2004a00fc26d029a018c3c4401d96a62d5c3e68606802f00340f1800700120b0c1628843030a07740ff84d5169e010c5a98b550036000400a863500062d6424184e9002e07b41af894f0226259c3c486730a421be4301867e802f2d5c003800916a6003416181e3058a13545a7801516aa13a45ac8185090605842a48843058e000c00789f50bd617840c486e1002e000c003800916a6003416181e3058a13545a7801516aa13a45ac884313ea17ac0c486e112ce0074003800916aa2d5c5a987b916b206142418161002a003416181e3058a13545a7854910860b1c31a800316320084227897711be1f2c48d89430bd629240a6802f0082077c2948773020e1f3a00ec18503ba07fc021801b0c6a10fc00e8b590906109c1b783ff0a620ec401f882f0772090414b8788803b001c0048b5316ae1ee45ac81850906058400a8b55001a0b0c0f182c509aa2d3c2a48843058e006c4fa85eb0bc206244be82411476053401787890eae14a4055852111a2136a00bc0910629003e5a987b912f625e44be829f0401002e003800916a61ee45aa82c7001a078c01c80ab047100265aa80010016000c00e865f06422d4c00d80150c6a001c00681e309c2003c012800d000e2d4c005801509c2003c4598003003a120c000801b002e061404e801f10fe009c1bc8365026a1d5c0048ad5005204d4585843f068600c40a583310f8e25f4539402986221fcc50e4009802a002c003800f004e000c00e865f06da006c31a802906221b8400481fd0316020c05080d30c020c7a004c01d000e002c00a800f004e00a418887f306ca0de409a8757003600240164025949e2944237860101360a1c5a785210d0e00143c78343116e03240678973038e009402380a5014208cc2de810302f219d420a8152806302dc31a855f01ca0b6c2d487510bfa144c343402d82961f1c5394029802a002c003800f004e0d94001801d06f204d43ab8b5309c222cc21e800d002e120c0c2809d003e303419e843f068600a400180150686018402c4029829601b43d9814d01ca100c143827d0b79009e0038003003a))) (q (q (ReplayFast.packedGroup 3 0x1ab41628003001a002c5a7878f0aaa0b0c23881fb1086090407d8b5303c62d5c00c8adb0f72245c3f7839d001f2d4c11c814b09fe001411980ae80172d64003800f06be00245a9801516aa13a400985690a921ab4163801b0006002c19682ff05e61b145e887ad0b0a21ac0fd8953029a2962005cb5900160054356800700122d54000800f06be000c0068b5309d20b141638017003a00ac5aa401d862a199c37081610362004200bc00700122d5400a801316a608e42a486ad058e006c00681e309fe0bcc13e81d9127e1e8c1208151002225f43018713101a2bcc0cf865a8017001c007835f00122d4c00a8b5509d2) (ReplayFast.packedGroup 2 0x33c38c86c50ff611c41208233065a24fc49e89ab01f61fbc2928a3516260d52005c00d000e0024001800b169e1e3c12080170022180c5ac82c308e20b1442180fb058e2d5400d801500261ab42aa81fb06862d4c31a81e3029600143d982330d8a003c30583d90341005e003800916aa00541638b590036)) (q (ReplayFast.packedGroup 1 0x1c00a86350036002416382c505862d545a9884300261ab40058a4f057e2944237860115ea026c0358287169e148411c8713000a1f1c3d9801f0686) (ReplayFast.packedGroup 0 0x5a88b4d000212e45ad84bd05d10006000800d0006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x58000000a0000080a1001001000000000000085000000810000004000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x58000000a0000080a1001001000000000000085000000810000004000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x58000000a0000080a1001001000000000000085000000810000004000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [26, 52, 59, 84, 86, 91, 144, 156, 168, 173, 175, 183, 205, 207, 235, 236, 238] 0x58000000a0000080a1001001000000000000085000000810000004000000 hsat ?_ (by rfl)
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
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 42 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 41 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j12.mp hpred)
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
  · change Q7.OrbitH7.ext p d 72 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 7) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 7 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j15.mp hpred)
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
  · change Q7.OrbitH7.ext p d 84 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 19) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 19 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j16.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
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
  · change Q7.OrbitH7.ext p d 118 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 53) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 53 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j14.mp hpred)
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
    exact (j13.mp hpred)

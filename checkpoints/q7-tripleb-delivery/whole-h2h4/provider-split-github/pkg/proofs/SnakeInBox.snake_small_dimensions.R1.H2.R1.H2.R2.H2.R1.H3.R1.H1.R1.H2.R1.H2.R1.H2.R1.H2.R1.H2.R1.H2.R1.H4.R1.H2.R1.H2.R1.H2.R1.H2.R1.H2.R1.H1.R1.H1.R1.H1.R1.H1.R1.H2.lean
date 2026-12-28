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
private def pr : ReplayFast.Prog := (q (q (q (ReplayFast.packedGroup 6 0x3ee06980f3199d034e09a82a9055a03ec09282a301a50ab614e8ca085530a4c65742a398de148463842a19c26001c70a40059c9a0014727425d9cb61fcc72e41d983b22d3c78d83491e39076678d81d91e3908d611a8fbb04ba3ee211ac23516b505267ed80bd1fb904067f180091fc9000e0798cd300060a4c0808cb281e70524150829d01e50a861498cb0853b326c5a88c9d03510a6e5aa8e3f0fa6390214bc5e90dc90a4e65481b119550a462fb8684851f24fc49e8b66851b0974548845e850f000412d82868513152c5a9428784560882142cb510bd22d4456487690dd50a063758b5084ff17a4375427b9ee20f7c7b9427792ee28da13ac7ef146d06960d2809684df2d5c4d68bfb135d09a63718b5084c719fc02b868284bb11b41278b5684af116c5ad425192f225ec04b424f95ba2d42126c7d111d1092e1e383c90131092645d8b52848f26a45ab42459ee2278c7b9424384020906093819e847f0efc5c683b8846b3ee47dd8acd16a508ce393872316cd08c63438bcb0d0908b64718b548453261c4c28096844b36046cb40cf819e2d3a111c8c316a506de3e881b6843f23a45eb88e6843b0f945b2421b837a20ca068cb4f0402034210ccfa3016e3e9210bcb9903a5084e5a781fd01a108460fd81c0841f3dc47b989f084130824068420d81a22d3a105c7810f0a043a102c35f16ad032e5a78b83019507e675a8ec883d718843f781cc83cb3ca405a8f2a83b73f140ed41df969e080406540b981723f3a0edc0b91f9907664af8b54832306445a8871b0e29017632a805d0ca5073e35b85d4839b28dc60e8a3483933dc41e58f7281733f2405c8fca838f1fbc3158a34838b2c3c59b41c1830a07420dfc621147906f642f886116cd06e63e4884e836f2144601884e836b1ee456389a883671fbc51a41b18ad62d520d6c45916b5021e5aa856b010d06a62a88b52834f2bbc3854115822a0ed20d2c5fd0cfd068e05285dd0c4e17520d0cb550f9a237a0cfc1db173a07520cec7650ece2d9a0cdc809109d06662418454832f24dc4988b66832b0ca4189819385860b1404a41878aa22d34059817f81aa035c04c417995be2b2c22e417790f621fc04b4121824205ce1948b4c82e3120c5ac416d9fd63fea084c1091c5905ae0848e2a82d3042471441678212389a0b2c1091c4903160628d4682c703146a2415f818a350a0aec0c51a81056e0628d3e81e303c469c415981e234da0abc0f11a6905560788d3282a703c469840f581ea346a0a8c0f51a31053e07a8d16829b03d468a414b81ea344a001c003198105260018cbe826b000c65e412f800632ea079c0f3194503ee07d8c92825703ec648412599023212077cc811905034e63a80d301de319a091c0d318c5045e5a48116820b2d1408240879692021a03bcb4500ed04862a8803a823f1f444e6403b969a00ec055411d8bee1a1a08dc68b0bc61962087c0cb169d042671080011c45040e68e85eb1a3d03f64c78991012d03de0a7865a81eb343c0528d1081e334b43018d2e81d734745c58d1e818f35243118d4a818b34ec054400b998a002c080800319ee03146598cc119a2002c67c8cd719c103166748ce719522e14655400b820604240018cc3020232d407e8ca701f6326407b80c701d603c407a80c500163fe47fb8c288017002c61b40c5818a311207ac0f5189d03c60788c5c81d703ac63640c7818e31f207bc0f7191504266628cd48207335c67240d381a6314404d8c5281a7034c62a4003996e000c65c410181e603f465240f38202040c07980ef01a631dc63c8c7118ca319c6308c55007e314a081cc81190d040607d8c9481fb03f464080f7191103f664b80fb991a027464740f7818e03cc63d40c781d6031c63540eb81e203ac62d40f181ea03c462640f581ea03dc7fb8ff5184d03de0058c3481eb031462140f3818e03bc63440c781d6031c62c40eb81e203ac62540f181e203cc7fa8ff3184903ce0058c3281e3031462040ef818e034c62b40c781d6031c62440eb81d603bc7f98ff1184503be0058c3081d7031461f40d3818e311c06980eb1fde3fb460f40eb801630b2069c0c51875031e06380d31fe23fbc61040d3801630ba063cc3d018b2d2461c400b968a30aa004c009178e002a05ec009178a002a05cc0091786002a05bc0091782002a05ac0091772002a003c0091746002a002c00516ee001a054c00516ea001a001c00516e6001a000c00116de000a052c00116da000a04ec00116d6000a04dc00116d2000a04ccb49168a2d8204bcb4716962d7a04acb4516922d72049c00b16860022048c00b167e0022047c00b167a002203ec00b16720022039cb29001501c657f800a80df2a1c005406d92d2002a035c79f0005019630b800680c7185400340618c26001a02fc611000d0176306800680b7182c00340598c12001a02bc607000d01562e8800280a7173c001404f8a82000a023c5390005010e27e8002808313dc001403f89ea000a01ec00309ce000201ac00309c60002019c00309c20002016c00309be0002014c00909b6002a013c00909aa002a012c4cd0011008e265800880430d64004401f8426002200ec0f30001006e04c80048033025400240178126001200ac0650001004e0028021000d0046002801f000d003e000801100050036000800d0005) (q (ReplayFast.packedGroup 6 0x3a5c7564367800a3a02150ce6d1d010976150825c86c737446f243619ba237aa1a9c2351b750d366d38dba82b7056c6cb42cf9ab635ca063c0c71ad90a6e6ad8d6c82cb055c1bf8eea82af04bc1be8ed4825f04bc1bd8ebe825f04bc1b98eae825f04bc1678e98825f001414d8e82800b0014097815702ca38da002c0051cdd04be151812f06e237f2151c2a306d2379a151c29d06ce374a14ec23506c636f211ac23506c236a211ac15b054636620adc15302b6360a0a9c0c702a635ba063c14b018e35720e7c35b069905b63178975014a17f42f081ce817b1d9c05e893f15b22cb2046c353011901ee1a9807a8117124c0454079892601e2091c4c508ed034e0698ced02460a74681414b81a6052c0b68cee8433086411a438384320e0a1c0c38107050ed67b78f8087673db47c043b19ede3dfa1d7cf6d1efd0eb67a28f5a87573d147ac43a99e0e05aa1d3cee11ded0e9676f8ef687473b8477a43a19dbe3bd21cfceb51d950e767468ea287373a3c75143999d1e3a921cac1671cf104266f88108872737cc084438d9b9237721c5cdc71bb90e266e48dde870f367c6d940038006363a0b1c0031b19034e0b180d31995058e6638cdc82033f4c08041599fa204020a8cfd11fad03ee07d8d76825703ec6ba400381f6000c6bc41258256357a07dc38702a2058c0ac812501f634a21c3c12b1ac50e160958d6082033f5408040b99f8e02e211acfb704690e0e7da823485b33ec416c42199f1e08621c0cf8d04310a4e7c5829283cb3e24149416b9e3205aa0b4cf1702d1076678a81e503b23c8a0f2c1e51e610dfe768837d9d760dee75583739d2a0b3e73f829b800a39aa0b3ce3d02cd057e71d815e82bb38e40ae425d9c6a055a002c16504ba0014719829b1c8500160028e5084bb097472f41099c0604220aace0102a905366ff814c854337ec097416586e205941508df9059e3822150c2a11c2d0dc66f183699b9e0d9e6dc83639b4a0d866ca82a39afe056e6b58153818e35620a5cd010245031e14e80c702b6054c6908cff0295031e0638d4c853b33ac0b6ccc719b103be63080ee8293317c077410182da04040a48fe0820304047f4416d82da0a740a48fde853b04047f3421984323e847c98f98843308647d5429385263e7c7c98f96852708647d4416b82d60764793416b83ca3cd20b4c16903b23c920b4c1e51e65059e0b381690536392a0b4c0051cb1059e12e8e6682bf057c0b3829b1c91059e0028e5682bf0974732415d82ba057c14d8e4682bf001472a415d84ba398a0abc15702ba0a6c722415d800a394a0abc25d1cc104260848157059e38420abc2a11c3d05560b58155059e383a0aac2a11c3905360b4814d059e38320a6c2a11c3504be0b3812f059e382a097c2a11c3104ae095815f024a34940ab412b818e3542091c12302ba05540a68d228247031c6a740ef825e0a4c14e812b01de048c151435b92b62d52148c13305590886345829081ff02f45828b2c81f302941b180ff01f1019e04e808300cd0716000822b06c20882004c009038906460c2819086b3074c5c981d686af2d443768bd10dd50d565ad845d176e1162067cb5b08be2e7422c40cb8196033a1a8c45d16b50d2e22a8b5a8693117c5ad4347876a2d621a2c6e916a10cfe3738b50800f001c3ca433980021e9219bc9cf16b10cd64eb8b58866727345ac4331817a1322057c0af16990cbe4608b52864f23845aa4325917a2d4a08bc603022d02160d88b4901090c8e0008220863f22fc5a9431d814a03e205ac0b506b50c3e0548618861b027403340b381662d32055c0ab169902b60568b4c816302c45a6402b813600aa185c3ab16ad0c261d38b56860f0e945ab4305876e2d62181c3bf16b10c061de8b5885ff0eec5ac40b7816e10ea17ec0a50ba90856003821485f726bc5ab42f993622d5a17bc0bd16590bd64728b5485e7237c5aa42f1956e2d6a177c009166d0bb63728b5085d7269c5ab42e995722d6a064c0c9169d0b9e22b8b5a85cb02742a242e38b4e2d3a170c00909a5093e1e683d316c9053e3108656826b2d5c1278246824b053c09a8d051a0e33f467d8cd7169a03746738ced19b633140924135826a335c66d8cc502490b7e0fe81dc85bb0cb449a831485b735ec3498d7c836b06d45ab40cd819a2d3a08ec68b02390a8e1518c72846b08d47df42d9846a3ef209ac13519e50a7614e8c9e85270a4c65642d7885e10845b242d596a60cb43dc88c285573a441558e9285a7372c3908dcc85a33b8c47a8ee4859f381c1038e04859b37646e58b9f1b990b2e74888651d2505ce0558b4c807705cc01d42c989720772160c31717560c4215fc8f111da2d9a0ccc19916b50af62a88b4d01662dec05741a78ad2069a15dc7fd0573141c41842b78c4e18b404b4207840e1e245a742ad83c6074a154c18f031a025214fc6010cfd0a561dc8b5881eb026c28040f38c6e18c404b40f1853e0a5418840eb8fde20e2062c5f90e361c3a005c8871106025a001c0eb0552031407880fb1a5603d40018cc501e6333466b8cde8007335c0018ce119ea002c68642a9818e3552075cd671aca0aa40758d56855303ec693815902c605460638d5281f70544154813519ea03ec0018ce28553342c09a8cf119ce33a46848cfd170e33ea09ac0fb19ae337a092c0d31991) (ReplayFast.packedGroup 6 0x39e5a880e705d9124e5a887690bd2039c24940cf95f62bbc067835f16b513661a1831a834700d401686af03450dfe1bf83aa848b09145ac44d796aa0b445a944d5969e03345bf820c89a73bb40efc4af1dfe0762009cb4f00a2077a008c0130022038c5a644259db610940b4420f8392083c5ac42b39d222ec474942af855e0acc5b244d192aa147c42944cf8c76261c518419b8fa2066a266c71117c21c3a1ecc3d916a104365ac83c9021a0a52134c12d02620252073cbef04d1038620180e101ce092a265cdb705a636fc6ea414b969a335c0a540098f160022234c68b0bea1a1a203cb510e360d12127c88d1122025a06cc0d901b6093c0bf42cd880e11a213dcddb059a36dc6df421d805602520becf711ee609ec10e417b82f605f45b244c9895a3d52263c113052913162c7858d012d13060d882f2897f253417940cb808a032a258c7cd067109364a6824c893f043c00b80c8892f0b2c74d44018156006c05643e188020f8222fc0d901b62d920a5c0d30296123c67344058a360f021dac3b51f36117a1dacb571f363dac1da849f080910fe7cd843e87533e6c202437f86fe0ea20ecc37f03b10e16081838484bb10ec12e4005820610ec07780051d0d057621d815c82bf10ec0af439588760e52095c10302550496081812481f7040c07d436781de040c21d836686a7040c0778352853b040c077829c82af03bc21d810302ad031e0778103018d0a8e08180ef0545056e08180ef02b5052e08180ef0295034e08180ef01a508d608180ef046a37021c3c003070d04be081843b01de04ba1c0cf9b070108667cd821887073e6c1c142939f360a4a0f2cf9b03c90eb624b83ac8757125c1d5416986fe05a20b5c37f1e1205aa257c4971e8112b624b8f4289571eec5a944a9826e04ec04a41438286051404a42a5854a02d45b2431f864a2fdc18f44a78a3e213a0d4c1a916a1128e12d82610129128609682ac893f3dec7be82451ebe3d9a153c1fd03ad054e077810302a60b6c11242a5854a0a9c5b2449d929a24ba155c2ab1d0a39a4738410181720b640ed810089371c345f7870a89331ad45a844958fde28da0b1c7b1048d000e0818163093235a40b7849500051266095800282df05bc6ab44979e6e0de479c410382062d4221dc43b16a504067ec8100892b049407d42e58b0a158c172448b8262122a213c133084e0ffa249c1e902920bb2248c13d027e28ca1e9c3d316ad123e67e80dd19f5011e5ab85e70f5e091a020c0470082025a246c5850b12025a0a7c621029d068e04b82290bfe068a245c04b005d121e5778afb069100be017802a890b010401f82e285d32d6c57782e888fb10a41ff43bb96a21c6c1dd428196a21c6c2f3828088ef147c42744738c42046a180c09701e617bc1804471847a0c8a230c46308c111be0f1813303a911b634585f50d0d11ae031868880ff120c230406980fe01a2234c40116c911965aa8aef0ad20bca22fcf6b076a101422ecf7b1efa07247ae8f6688b73d9c7bb434596a20cfc5ee834481a7335c06944598a1602aa0a4c5e916a103be0a4850b01dd115e7388e8488ab3dc45008f72886706f428583f682df35ec0b78d7c860303f4219429596b20a545d483008873178c352865887eb0fd421c845516a607a41f28b5088ab0d640eb81fd0c422d3c28f8262889f3d447b344118822195a1fac3f516a20fb45778b54889b368c6d5444b84020752178c2b705e111164c7844480b31c4402c870a88932d442f187650501111e3dc82f8888b1eb419c444383d2078c08d418384da099c04a41818302060c04a444183c6049c0ea443596a21c6c21a443f96b23d7c0e483af1ed23dec202437f9e160dfc786443b9c5e1eec718443988720fd45aa8aef08760ba2201c3c5080510f63dc89b2836b2d5c4bb85e7036910ee5a98acb16a10bc62eb82fc834f2bbc2b481a700b21c42174c2e9183a0bc221ccb5507ea06145a88aef07d90f3638d83cc81d71ee4075427f83d209fc5a84437835202aa21acb5103d2178c14040e399fa33ec07180e90131017e02f8280885b10b45a74433812e176417e442d84020322215cedb1de101a6034830c884b3bc4781441f840204f40e84129809a04a220ec3290626098412d82a887eb2d4420f83f506962d5457d86210839107e1fa8b5306b207a45a883e487eb2d545ad83f516a110761f68199023a2d620a7c14f08232f7432a440f9ed23dea206c7d110b110161c081e501720b640a881db02b1100e1e18b648487078c12143db830a0fb45eb83da87fb09b413382a887f70c5c5d6831287f336ac6df43f790662fdc41a41b78a3e06da1fac18507ea0fb21f8cb4f12b20fc21facbd707b50fc65a785690a3e0b8a17cc24700be0be21f7c1d11722075a1f6c5f50e361c4a1f5c06500b61c4a1f2c5e30e360d5a1f1cb530f722b6c12443e1883e0ffa1efc1e103ea067a09acb570f7217a409a43dd83c207cc0eb43db8bea06421eccadf16a50f4e2f38a0105d50f362fc87128783141c07a437993262d6c1bc898916b10efe31a8a30877b2d4c2a58adb06e72d4c3dc83728777179c19f4129805e04a401543b986ee0dd404a423f847e2d621dbc58305c90dfe4a08b5284e709c4139809486fb1acc5a8437b8f920ce21b9cb53126a0922097c12f1db10dc675e8ed286d3))) (q (ReplayFast.packedGroup 6 0xe5205cc0b902a10e7e2a6839e8a4f153476345058a9a3b12095c12b0aa103ee07d855082ab37bc0aa436b9b0e153a185c30b06d50c06282830086f721ec1bd44b7830a12da252c4830a4d07be27781ee85cb221c17241ed894a07b226dc6af09b503de28480f6888b222422241058a120412027c043009d14a6114852885bf061416f449d926a127219ccb4f08be0332065cb4f01ae032a11bc237064506260c4818b09450c6612a832906322edc19c433386662d622c3cecd1dad0b260c281fd0591091e5ab87b9048d10364a6840c8abb25442ae458380c60cda188c4b9031a0ff40c983108a5314a425880968b032534286457f83fa06141f7457d8a3219fa2bdcaf50ad21e04300849a895b132425642df84d20b7a292c2d31ba910663c0852486631c6c38840e38152038a185cb5706162e24183424987b209220f6c41908ce0cac0f68330883700e420d832909460a2a2bcc1b102fe03322bbc26903a5154e5ad8185097210ea27ac4f51ed1125e24b85528aeb3a142b740ed99fa03b467d45258bf61492072c0e501c1122e136848a8ae737b40aa45719b0a153a172c54b05c915be74d855285cb1ac417242a392de0a8c5f68a36844b08946d6456d9ce63a120d2c0f3034915ae1a683628acb3a6c2a98ec0820313247d78100829b37a40a641019ed23dec0f28100854725bc51d425d85460972207c1a904910fa61d784c9081e0ea21f3c3e707d202622b1c96f04e915861bc827486d31ee41b441658bb217cc0b2455f8bc60d5a2aec9350ff224ba2adc097076f15941db455996ae1ee456d824686d3179c4d942a185420da2258c7ad09610106329804101cd155e3d685558d5e1ac404b429796a22b6c14b453b8fde28f217ec5fb05f914e610381d08a672d4456d85e901cd031e6b480c689b718c42fd84da86671f4419940c7818e14ca27bc4e10a3a13da0f9c1f303b90dee3d8837a8a670b6c112451392ba0bba23dc47b08c10d9e1b3836885b32d543e882d886932d6c231847906910b665aa89590ad22bd419341db85b2076a1aac355087f118c2338b64876b14ec27a83b5087e144a077c5390a66331407741538a6633140a944ad8a7610fa1d4c53b07510da629c8368800b14cc66284ad00090e7e29c839e83f314e40fc4367998a14cc1b34353998a14cc1a9429d998a14cc14e41578a7214cc66284ad02ad031e66280c68547331429982a282b73314299815a81a7331406942258a66089211ac533198a08d21c3c533070d000e29980031b3e36d2097c5390a663314256812e817314ec05c41db8a76076a2a9c5391d6115462998d9c8a9f14cc6cd454d8a723aca2a4c635163225dc3f78a3c8a8f1f4419a454596b60d245cd82e68a870d0c188433395ea0cca080c53b070604022a0c51f04c514fe4c18a3886c30d840a6453d8f720762159c2b31cf914ee7e084f11f8514e65a98ea716aa2204754427b9b8a09ea29bc60309e2272c14a405f80ca017a29ac35b10b114ce6c884991b2510ee5ad843b06950c6619483188a6313247b4452f8ffe201404b4197832e088a1b1c36304b912de0fe813303c612dc0ee433986860c5218cc3430631093e04b824f067114b61638310829733140a5452b895e3a22294c7f70ffa025a21dcbbd04ad07665a989350445059631d82fc827304e40a0819282270cec1908314820705346ea8de881f3044c07c40ef895a0764081843b01de0594780414d895a053212ec4ad04b905562568154872712b41c94109895a04221b3c4ad06cd0126024802a8a4f2d5457d811e8a4b00f401a851f09ed136e4bd84da8a470b44767444d9bb209ec169844c8a2f1cc45a845158a3e1dec13145139e8e3d42288c0630cb10fc61f88781169d143e45788ab05d51436402851d109d14262f58b50853f146414f408181021352282c6bd0d82025a281c5e30e361a2c187450196b210c408a449395b6124a025cb4f0686012c01580a3021d12b66fb84ef1be903ee25680fb09fe35c207dc0fb1b1113fe6bd8d7d172e35a202acb570bd21ee41758c15048d013e0278055012d13f63e4851b012d13ee18d832b06422d9211cc239064504565ac848302290c9e5aa82f3181a0c9a27cc1e3042f085c0ea400b8f5a002c19c44f781e619fa1f2c20703f61c421c6c7d316a90cce5ac860106650a7e3c0829e87130e341c48dcb1b9a370c5cf8db6875b061415343ab87ca2d420b5c16b075905760b583aa829b05340ae412b82563622256c0fb1b150eb625683ac89eb12b47ab416783b23ba4780415f82be10ec0b38e7a89e7057c73b44af82be39d20ecc1d9095d05a6782816881ef142c07b44f195f62d52277c76916a1138612884e087b712641ed411f823e2d620f4c1e303d2052432c44ed83c607a40a48652888b1fdc222441d973a10721dbc6b90a960eda23ac3d908e90c7e18f8b5280eb06a45a2807480ef06a403b42cf870a0b3a275c2070eee067a274c7b91061105e1ad894d062d104e20b841316c9087e10f8b5489cf3c0c0b444e58a3e19fa271c37913060b9a026c04d0055138604b80f30bf61abc26d42e985d22d6a26fc50b0161137628e826285d321f456586b305d1136e2f082fc86db2d6c25c825685ef2b6417b40cf95ea033c5ac436b860e17ac329407f830a01fa0d1c1a3012d0bb61b5836d0129) (q (ReplayFast.packedGroup 6 0xa742dc438f9cfa3a1424b42e19e920e8c1bf84250959043e087835b098109c612f8194800f1d94003423989120b82040cb4f03fa0202032c05b00ca1c52113c35d04e2089c11c4323871e0c8a2a8c32909b114065ac823d0a0112d64b78a3687ff03ec0a583848303097c25a83fe81f3060407c80948a1b13bc3af81d6842f04cc10b43339ad20b6c1994503889a15ca265c06300b61a1225fc32d07f5031e063834c878f1f44286427f84fe3b8a1cdcb550fa212fa070cb5904760f1c070439987320e6c1598e8888fb3684226429b82960a6a22fc05106860322188c343062105366f084cb02990cce6b8857084470dbc199415589960552055cb5304462504055407f86be01fa195c32b0b5911665a9887904450bce4a687c905e501ce3c0856900e511263c0856909350f566e18dd8879f27d44fd8b66879317d42814351818e15aa19fce7d059615d2192c5f70af90b562a88b5a851f200c192427f8b9e3b9211bc40908f906fe1138236833b13c4577835081ff1a841e440f5901a03d206cc0d9079e0f5422f40738e2a0394386407189e22bac21d406d8d661fbc5648b4d00da2504038806d159203fc4bb87b90bd226cc037806513f61124147407187ee01c456487b90bd225dc4d9806480e3142c2f4827f086e0cfa036cac901fe1ee42f48977136616dc41c80650f722b242f489771366171403881a9169a01cc0ce806d05a9067613f845880e72b2403987b90bd225dc4d989fb00de2d9c564844881ff25dc58781be80e702f403980fe80e301bc46286ef00e201b40ce45c590fa2d522dec5070b6d14e62e385390935094e4c28252801f00c400741a196aa15a457a81a0899706145a88da10995093e04b87c9049d16be09884f8845b08b45aa44118c421a2c20842fb96ae17a415b82fa8b27081c3ba81d48a7b24d42db4325963e0efa055c325035202aa057cb4d015e02c428584ec87532d64241835f02190e9e7608edd074e0dfc1d785d307510dee5a782070ad20b8a02ec4ef03c601721b0c80106f5095e5ad859304ad04ae0958d7b01f604946ab8b951af9065e0cb8b5285e30d845a8423584aa14f201ac03505e1056e0ad8234801f003c2e2459982b617222bbcbb70aed157643c855c86d32b6c1b443eb80b60faa24ec879093915362de8b4c86df0dbc2d744b18a9a2d32129c87b0961071612981c4884f16643894393840e109a1abc35716a504a61368128865f1e1c197437586ea0e4a1dbc87f076d002e019800a8b7f188451b44ad96ae3d24256458b8a1602aa0ecc1d916a5099e133826d0302099c0c1826901f10d2e31081cc85cf12641ec8a9d05cd0a362df828c82d305a47768eef05a23ae41b840e5893216fc554834a81c32d641818b8f05fd037e07080e501be092a142cb510d660a1438d440b969e0d0c028849e86cb0d7425e826b08150bc62f882f083e321e42c541ef86f20d9424a407983de01e40f841c5847a07122e9cf7b1ed2132427385871de50a5e14b8b508ba33b9477187650ece173e47d890316cd131e5ac8483098d17362df8aef0695172e2a583448b872d642e18098806f2d3401b80d70159172611a814c8983130410641b9929a06e2126c24d16a906864a881a08b8f1ddc24d4197857e065a120c1e304810bf635782fc8b8b12a4026444d9b563714226439583c60e52292c94d10061f44427423582960e146b885711b5a08d42928b508b4b187408d4361853a0d82150ce690541091e1bc835f048d0ef65a9888707790ac615880b6865b0cb45a6453396a2152c29942f596aa254417a442783621694064440b8816109a02ac05516ad170e125823b060512763f6849c8a5305dc29445c182fe06c426a421b8fde086a2dfcafb16a9163e0fc83a08a7b0ca40c984d887d701942cc83ea852f152c14b435790f22b44478853c84df2d5c5a885e904de144202acadb00a901865a885e30cb201841ab42fb8a220bea1ebc13d097a0ffa1e8c3d707a22d9215cc7fb0571116e5ac8f5f0392116a0b9cb510bc62d443af8b5102e50e3e1c783028ab705dc2ad43c98d460afa15dc2bb04a102065a780d50101042e5ac810b07920a52257c4af0b1d16f601c8329015916ee74f839e876b3b5c1da45b986c60b4c5a8435396a20d4c16983628b6f1ee441845b5831e0fba150ce7d05960a822d8c329062516be1bc8274867b0c8419e83168b5b0c8420145618ac20d2a2d5c20707dd16a61bc834a8b4f0534265cdab09950bd62b482f485df253c579878305dd0e4e1338392845b0bd45fe822c8b172c7c2c5855c8a8b0f6456585448b471dd435683ec836f25640db44a78fa22564253436185a60d822d0ceed02d115f63bd857c8b3f13cc744459d9dde05a20c5c18b00cd0fb62fa871b07d905b60b680968b332f5c38a42818136064a0b9c6ad0e360d5a0acc281077613bc0d48172817302e40ac43b59de23bb427383b487db1c545eb83ec8b2f132c0a645958d2a1a5c5b34593977e0b9a1bdc97906f51646069829a8b1f3a242c6ce9f0a0915de16182c50aed15460c981988a9f12341f8454d80720ca4055451382d205aa1dac1df076911163e48444865f2bcc28941d9926a07645e8832e872b09a40cf4393858611c2025c26d0095002e3fa803d001505964c386b702c9057e1c9815e821304240af41518212) (ReplayFast.packedGroup 6 0x76c0f28f7b0a62168476b8ec119ae125a065c173169e08045a98adb0196067c0e884990869032e0b9813b026e2d4c7c18ce9169e090c6ab808f07fe378425882cf1b4211342b9827f1b5639f42478b551d9a0b44065813f03d21a2a065c3ad06b236dc2cb82d30b3e335c0a583631ce60e3c13080cb07423adc76081df16aa21e41688ecd1aae023c25882cf089a15cc73e8dab0b2e167c6db814b05a60d8c739838f019610ac75b8ec11dae16840b58f8308b221e41688d57011e12c4167844d0ae639f46d585970b3e36dc0a582d306c639cc1c780cb08563adc7608ed70b423e0c7af8b5903920ebc1c080b903b607947bd84f502ce11e41b844599e8e135c23c837083bf3b342158ed70b4205ac7af8b591df2064c0ef845d08b1130e0ef84d31e8e13d40e484c288f3355c0a5836305422b6c1b98121082111760e48f4688b33be420e84e7054205ac76183af1dae0e042698458856b2d64125823f08fe11e4159841308460ad20efcecd1ebe3b5c1d284e70a620ecc0ef845c89af3d7c2ce853107660e0405c81db03ca3df47b38f5109ae059a24bc08f1b5636dc2cb82d30296125a261c3af0991116627a84c283bf3d7c7be8f6703bd0cfe7a4845880eb01d419f41019e922d5c5ac8f5f03920402222c253088913ce22d84f288bb0e0422e44ff83b602e2279c29303b511667a8845889930e04261cf7b08bb117405c40ff8bc603fc32c41018762040222ec1e503b511667a48b5708b211740f281db0172086422fc3b3076207247ae43a79ea2116213fce7d05960e720abc27f074d03be0ab8eef01dd059e7768166876313241d8445989923daa1d2cedd1de50e2e76d83a482a7054c1c5400380060e2a1c3c38707150e260a98388882b000c1c443cd870e0e221c0cfaf07010e0e7d7838283b73ebc0ed436b86d62d5a1dec3cd16a90ed64768526863f11645a942f3863e2d4a048c6210a75006e04f801a80fb024403e400f85e62d52006c00d001d0aae155847c82172d64218810a86332bd41da425f9f5e3be412f83191f063b3422f84c281570afc055420987463ebc1048eb6865b0cb419485bc84ff1a8413f40cd9cd20ef2050c0a101990fae288850e82e72d4c0b9436b8bce0fac175433f96b20ee42808094809b0b140c9818300990ac620a82b085c30b2c73e852b0b763d7c5ab81c91e923ebc738833f01960dac1688ecd05c112be7348e7d059612ba1dece71067d0e7e5ab83bd16a61ee456d825105f10ad615a80b686a7335c1a940cb870a032c1cf44c386ba130c23ece7d0b3e11f2262ca25109d125e1b18e731d0a125a261c1f905c10d9e1658366894f373428b8dca88fb0b2c2c643cd95de01621dac3cd072603120aac2cf08fa0552182c3eb06d1082676682091d823b6c18283b487d33ebc1f44459926a1162252caf50ace13ca22fcda10b4d0c7e2a5887f063d111658f84c50939102656d87b905f104e61af8139030310a4204818082df35c40b743cd95ea0f3219ac74f0e9228d208fc0570b05016e5ac87d1066a016c08f4015969e0d0c00a8182884b15bc1cf4015802a032220bc2511465042e08585c28557167c15543bf9ce20822033c067032909fe351827e84130d3410443a78bc619621b5ceb9074d0c165aa8ecd05a23b5c7788eed0a25077e0ef8f5085571634155845e856711fc23c8b64854f2d542228b5284cb1d7c2d24143831e050a11bc2070eee07420a0c265028208da147cb59060a2efc17f4277884a2d3212fc25f0b6109862dd80cb073108262c6845f01970acc7424079969e0d0c0654075969e020c028817f0411007e00780948037006c00f807900e9084e277875f03a5034e069857106d613fc14d418996aa15a4281416d84020742033c4b900ce2d6424182610326097c0c487f30c4205b413b85a90b7d05b612f87f3031212e4130819300ce2d642418b57069610ea033c4a304c2064c12a81890652019c12f821316ae25bc251809d04c2064c12a87f306520efc14784c3062e0d6c5aa819b0a3a2d4c5a8836102d9019e25c806716a9084e25284b9094609840c9825503120ca45aa80678fe6105c253819b169e148415380670106027c10944a584c2095419484a50a5e129412a835b16aa14740cd452f96aa064c3e8858109720c5a252c25f094609840c9809d03121fcc1148a3b09862c64297843b094a016a297c4c3163210ec5aa84f10906151a0efc1df09ae3bb20b7c57102de023a293c8f10b2914162aa870e8a072d544ac832689e72d54448839a846723b415f82330d420c3a047c08f0ae20dac27f8590898312c41994489870e1222084c153059e0e24084445f9d4214121cfcea10a4d0e66750839e870b3a7c293435d89e60e621a6c4f31d1504ae0958dae85e304ac6d840038256000a07dc0fb1b5d0b3e07d8db082a703ec001414b82a60d32069c14b059d024e0a58384811f034c167407d811e01f404981bd0fda20e207cc26901f108de1ae8236849f14bc127415b82b60bc21bdc2550aa10bce44682f284b3117c5a7403d84020dea007c259001d00d601e803484a71fdc12944898712130210bc1e3042d04260848da10a050ffe1ff8de1091236c408485731b421132260c50302110126018813b04c20122258c0d3070912b66db82d307a912260018db1071110960f184b0853b)))) (q (q (ReplayFast.packedGroup 6 0xadc5aa88790bd215a40b983590a1a13b40f480550a22155424280570d461bf411982f4804f3d7c5ac8ecd055610ac273816b1d823b5c26140218f020fb200bcb5516a60d8456d85e90976004c0b9806116a605cc19484bb003604fc0938137172604ec03381950326128c160841d06b214340f38493035202bc1868021002e0214044808b02460d3c0e7802708fe01d421d828480eb09bc23a8379183a06b2030c05303a20ab4109802d0a661554030405386522b6c5aa8499031a10740c9803100a613bc0f1807080a710dc38d834480a31c6c1f2404f96220cba020c9590b12146c01e403387720fd2016c959005a00cc28d862d008200f200dc01300360b645a9401b8972006a011c555012e014c38a401b82e608045a9801b033e13bc0e884990091006e0b98201003604ec0c9804f16ae05cc09d80130402006c5a9802316b20d7c028813f0a1a012435986af03ae079c1728b5510f215a407282e70876062400782f508fe0e3427e8555091a23d419480f50bc6039c0d4828709be12a406c832902e608040eb81e10a1a2d5c1af801303520c3405d80c301620c6c285827d050609e41858309016a10fc07b842302ea02da028c1bb0552064c5aa84990ad201d40c782bd0182014203ac287071a140c146840680a30ca4028404f96a6008c5aa887902e604fc009856904022d6412189590bd20d8402781730486080409d801b0026063c0dd81930652128c18d80c1015a142c208404f83ae14340f381e10926013c03881a90a220ca42aa80af0a3602a421c80d501ba035c06d85b302fe1bf40c482f5071a143c1af82b480a3128c18d402382e604ec5aa801305a2090c6ab81250402368407d83cd00363784011819500ce064c0eb84a3095a0b042b980c302be0c340d48eb70926034c12f8acb0d6610d200dc137031a0742009c4b90025005649b876705ed004e0b9801b169e080400a8b4f02e601d41d68173169e004c03a835909322d5400d805106860c6200ac19f002a074203acb55002604fc5a9825309de0eac025c05d0a0e1552009c4b902e62d3c00d8201009605cc00d80a70ff204fc009813d1469012e0cf801503a1004e04f81730036029c5a9804b02e62d3c00d8201019605cc00d80a316aa25345a987f9027604dc03a813f16b20d7c5a7843104020d0c12c840b125a004c0d880d701521c6c125810b02fe13c411d8327001e0a3c426860307821412065c19f002a0742025cb5700961022053cb4f0402028c0cf80cb03a1012e4bc87b915b624d415c82bb0e3615542e54015831a2d3c02882010686012c0c980150026029c26c40cb969e012c18840a3827604dc5a7820106220d0c0c981d7062e029c009409f8972027a03acb5906be10c407083a900e9027e0b9801b001a2d3c100809f169e006c006818d0469027e0e881370469006e25c801a809f0d8402a86af009e17a456d8361008101c61b08055852e018200dc173169e08045a9801b027a107c0cf849909de012200dcb5302e62d3c100807101962d4c00d813f0fde073200dc055027604dc0c9801a80e3067c0e884ef0932012638d855e8047063420e80490325006e0b9813f01963e0c5a98b5505a23b346748b4f0486355c04783ff1bc212c416782011b4211342b9827f1b5639f43f784b51e92006c0658173169e090c09f87ef096a3d2409d8f8316aa2d4c1688ecd19d2355c04783ff1bc212c41678da1089a15cc13f8e7d09320534154859f071e0e8457a802316aa000420e84a5129a0f1c0d14023819a06cc130842b02ba070476b85a1067e134c77c8925081a2c2458883ab049a217c430876503bd006e0eb850d087601c40f381e101a2032c21d819b02e62d3c10081d703c2032c5aa807104861fbc09b87d116a6118c00d8525081a21e4290839b0152043c0d8817f01b6027c05180a7085a08bc432830d004612a4209825b0515066e5aa807104ae138c02d40d19cd20b2c0d9852b0b760e8475b84af08560574068887916122c4407f824c81a33d2477c833d09ce0cfc2698ed71d8203342cb848309023d740be83e88037079c5aa87d1058216c41ad819b09460c9c29081b1061a006c06841df91e22d9a0e0cec11d6d032e0e08b5301962b2c0b98b4f0402077c0cf86b30869077e065813f0fde0732065c0cb0381018615b8060838305cc5a78201027a067c277841f09322d4c1d540cb96a62d541688ecd19d205cc5a782431aae023c1ff8de109620b3c1008da1089a15cc13f8dab03be07042cb8e7d0b3e0e3c1d08b5901962d5c0e48f491f063d7c2478eb708fa10ac0ae83af070202e40ed81e51ef614c42d08ed71d82335c24b426185960e120efcb5316aa0b447668ce902e62d3c1218d57011e0ffc6f084b1059e3684226857304fe36ac73e81df075a165c2cf838f07422d540b98de119d22d3c1218d57011e12c41678da1089a15cc7c180cb03be36ac1d6859716a60b447668b5916ae07247a48f5f091e3adc23e842b02ba0ebc1c080b903b607947bd85310b423b5c1308ec0871f0b2c2dd42619b4239f46ab8cd7092d077e0b9813b026e2d4c0658b571e923e0c6748b4f0486355c04783ff1bc2368413f848f0376064c0a5cb5505a23b345ac81c906be3d7c6ab808f09620b3c22685731b5639f40cc85971d6e07e423e83a1085605741d783810172) (q (ReplayFast.packedGroup 6 0x2d4c1688e7d00220b2c73481731bc2355c0928da101f60e240a8839d09723be47af8ecd030a12b42b9852b0b760e841bf83af002e006c09e813f0365005e030887d01a6053406682610856139c75b801680432d4c5aa801302e612e400d87ef15b617a40168b5300221fbc2f48b5915b6091c03687b916aa004c0b984b91aae12640c2818d031e00f40b984b91aae04f47c18020807b009c440887f00423e0c139831312820cb415d803502ed00b61ac84ef0a6600f40e8802d002900f609e813f09da141c20b401b96aa00445a9801b126a12ec0b9803d024e0844120820700260ab424c8b111612012c57280490eca193c10d403d80222d4c00d817316aa12ec5ac801305ca01945ab835f007a006c5a9871b1ebe2d645aa801100260b940328b5703920b4476682cb1cfa39a40b98de105a6355c09281851b6e054c0a8839d1b4203ec25685730a5616ec1d08f4909320124069814d019a0984215815d075e1d942778569126a1fbc5888b09162e12ec0208b5505a23b3409e8f83070202e40ed81e51ef614c42d08ed71d823ada020c19f09d601640208ae5037a20e43d68023012e00d201ec35909de0124357817316aa21e425d835909de004c1728b1116122564496803d0fde2d5409f8137027610140c985cd006100f60e88041007a155427e821f0016288407f4065926a1fbc1b087b90b7a094412785550069012e5aa85690661006e5ac801b16ae07247a48b5516a60b440b98da11df212ec7af8011059639a40098e7d1d9a37841698569009608446db838702a20e74032804b16aa004c03381e309d60f6a033c173031e063473e8011059639a46f082d31b4212ec02582111b6e0e1c0a8839d07be2d6400d8b5706be3d245a98ef916aa355c09280fb095a15cc030887d11020d24033849909de0122033c44b033e339c101808f029a0b847c1842904e60c4c1eb8321059901960b682ad046e339c6ab84b1011e3adc07d844d1b5607e42b98597074212bc066837f08563b041d784e71dae14c42698f7b1ea2116c149805506fa0ef2030cf5f16b2072477c8b5505a23b3400882cb1cfa39a40b98de105a636841088db7070e05441ce8d57024a03ec25685730a5616ec1d0837f075e12641af8013009213bc27583f501a6053475b80cd095e3b042158ed709ce134c2988f511ef6116c149845300ab0e0c27f404b96b2006c5ab835f16aa2d4c0b98ef90976004409e813f024e04dc5c9813b0326012c73e82cb1cd237846ab81251b4203ec1c48151073a3e0c5aa84bb16b21fbc0c284ad0ae6034c0a682e1183a28da025c3590a1a1734015cb55002606243e4804b0755006e5a98adb02e612ec5aa8013003601545a9801100da05cc00884bb003608445a980130056078c275805280ab0ab41ac81d1029213bc016801480a72d541ed402b89322d542b48adb0976355c2f480211f06288c21e843509d60192013c49915b606345aa856906c201c438d84ef068a13ac2a583f5060a064c04d802280372d540088b5315b60b440b98da11df212ec5ac82cb1cd239f47668de1027a049c09b813b1f06355c03685e9024a091c07d80d3091211346d5839d0ae614ac2dd83a100420b542cb8eb7003500865aa82d1059639f46d0812501f637840698489073a39a422685730a5616ec77c814d019a39c41308208803739f406680268023004c5a982d90021005e2988ec11ef63b5c1c184d301723d4427940118022014c0098b55005605cc4018959097208440e88041004215543e48476802b0d842aa80708023006c5a980170056014c00a8f4916ae2e4c25c80110a1a1acc02440159726049c0098b55009e25641b0801509720152029c18509322d5400980208057005c5aa801316b22d4c168801b19ce12c473e8ecd02e6378477c84b91b4203ec015835909de078c6ab808f091211346d5857304fe014c25c8017027a04fc09b813b032a1fcc51a40538422074411b85970b3e0e3c1d080530972004c2f48adb06c214cc01682b704a2025c51c826f014a0504138405396ae3d241af837f03023adc7c182ab0856139c080837d034d00ae00d8b5309722d541688ce71d9a00ac029403196aa15a400785550091005e00d801716aa24b41f840118036339c2588b5902e637840938d57011e042409e8f8302762e4c09b813f00262d545a9835f03260d642868da10b9a079c0f0818904fe0e340a58cfd19f6004407680e301d210e415a401796b2005c5ab835f03923d2425d8b5500263d7c5a982d10036339c2588e7d1d9a05cc6f08ef91b4203ec015835903c6355c0478489089a36ac2b9827f0062006c67384b102e6368407d8de109763b345aa8b5305a2005c015835903c6355c0478489089a15cc13f8dab1df22d645ab81c91e923d7c73e813d027e04dc09d8f8300ce165c3f7859f071e0e841bf83af1d6e0aac21584e70a623dec0f282190172076c60e8a368063060410882371f06165c2cf838f07420dfc1d78eb7055610ac27385311ef6079410c80b903b60df40d3402b896205cc6d080fb079a3be45ac8b5703923d247af8de1030a06340c7841d095a128c2298193027215cc09d803100563adc7c1815f04fe07e41d0837f075e0e0405c81db03ca3dec29884e7085611f40a6808f1aae0584220401796b2005c00d8b55125a0fc202ac01305ca) (ReplayFast.packedGroup 6 0x10bc0ff801480c31304258816e801b3df4006405f9ef60e0a02ecf7b00190166739834c80af3e0c1c040558b760e2a029c399071501461cc83a2809f089413d404d8ade3b0a025c7750b55012658882ee801325740044043891209fa020c36109ed00f676680ee806b017c19b4033961206f200fc3430725004600f8010806327841b4402d8b0e0e92015c0f3053d00a629081a4804f06dc67440239cfa0d9a010c541169d007e0e482448037024c199401790ca2162003c00716a60ba45aa4015868212cc11c400995ce0022009c5d102ad003e2988f83099100367c181e4800f001c5a982d90025002e5aa888d0341001e25c8173001a005c0e88201040e2d4c005801305ca2d542b48951055a0d6400a8017001a05cc1ac8b5300162d545ac800706be003c27885cd033a05e416182c50036064c026801f0136142c49a87f9086a155c418400f82e600341ac81e7002e07440fa8203040207ec1038b55002615a40058b5310f225440038b59086214e419382f50c060e3447a828f078a0f0c19580df08060cec15280b5055e1fe449a83f71072003c2428556802b2d5c56d85e9002a25e40b1401b96b2044418e83910529005e5a9800b001a04fc0938137172604ec00d813b026e2d4c005801316aa21e40068951000e2d64218835f002e04541c6846505a9005e5ac800d026e04ec1af8b55002e064c2e6401b96ae17a45aa8879002605cc0c983590a1a09bc24983790b9a0bd41f5401782e600341ac8b93024e14345a98b55002615a40058951064e21e417a813f05ca1fe41d585e300ba1abc32c8507012e015c035849b09221e1c58480fe802b0adc5ab84ef09da121412882fa801f2d542b48050801b002c0068b5300260b945aa8007002a15a4007818d126a1fe424c8193009a026c28588310f5a0eac04b84ef0be213ac0c8400f8026002c24c8173001a2d64003801516a62d54172801706be15a41fe83df001e2bbc14684870692119c21a81d509d6080c00d84030a6e0642007c173002a2d4c0098499001e067c27783aa803700a419d84fa802f24d45ab84090f720aea007cb550ad20142006c18d16b2001c0c7801f001a2d5c16181c4801b002c5ac818d031e001c00f800d002a061424c801316a62b6c000819306ea0ca40e284ab001e078c01c84370775003e56d82e516aa0adc2f482eb0a2213bc0074015831e12a40008b5902760ee45aa8013030a15a40c684990016001c0c983750956005c5ac8007031e12a41ba84ab0002004c24c800b002a2d4c172893505720aec01a8096802f2d5c0e28b530ff221e4172893503b20ae4418883911e2025c38d83ab0bc600d42f887650ece1914011870f061e1e1c146806f032d005609385e916b2001c0c784a906ea12ac0c6813b032606ec09f8499038a2d4c56d82eb0776018c090865680233d1c227400b800e05cc5a984b916b210c45aa801300220d640f0801b042207440b68207040615a400a82c707f6005c0c48539071a002c301828f06562d5a00acb55000e05cc5a982d11d9a3adc6f08da1097200441ac81e31aae049407d801b042212b42b983cd02be05b4673808f1b56165c1ae81f907420744101820716b207840f384ef00263be47af801516aa004c0b984b9003615a400881d104060d640f081e7000e2d4c5ac8431001a09541948113032a0c541bb8111063a0a6428482ff068e100c1e884f116ae08b42878492802b39a41df842b09ce05ac0058b571e920d7c0e4853100920ec47bd86b300aa07947c1826b07c2044c15983548017078c2b484ef12b2002c00a401b802205cc25c8359026e04ec0c98b5309de04fc5aa802b002f12e42788aef0b9a0db421d8379026900465aa8013000e05cc25c8b59086206141fe801107be006c5ab835f002e0b1c29683fb06820a64195823f05fe13c43018448802f2d6400d8b5706be05cc25c80070022005c3f78b55002615a40c6849916a6012427787650ece0754275805107ea2b9457984330099006e25c8b59000e004400b87ef030a0ff40c7818d09322d4c2188b5500262b6c3dc801b058e14b407884bf053220c4075850b1082179c21a821d0312091c275837509e20dac1cb8302803705cc25c8007031e063424c8b530026006c0f1812909d6064c019401b95b6061425c85e9048e009a00bc3fd031a12e400681948023001c1fe818f031a2d4c25c8b5908622d54009813b095206540c983b9047a0dd43f784bf095620e4420818909e20a34243830306460f4a007c4eb06d5002e28d850705c6010c276400780262d540db8173000e12e409382ad0882081c0294007802e004400d8b5916aa004c4ac8173009e003c5a98935017a0b9424e84b90e3601942c4835916ae13bc1af8031009213c437e855502f21f243d6831f001601f415f80ff0d42001c2cd84c4801f004c5aa8017009e006c3f78499030a2d4c05e849d00921c6c3b2800f15ca06f4268400f96aa15a4007870f0be2123200bce7d00220b2c73481731bc2355c0928da101f60e240a8839d09723be47af8b5916aa004c766856916a60b440108b571e92072400b802d003604f409f81b2805b05b4108823719ce12b475b808f0ae607e42578dab074210ac2cb837f09ce03341d785311d823dec76b84d31ea2116c14980550d660ef200bcb5900422d5c0e48f4916aa))) (q (q (ReplayFast.packedGroup 6 0x2d4c0018b570696168c31a855309e2120c02d8b5906f217dc3e883350a8a047c01a87370d0d004631a8185059207741038020801b062c04180a08007072c09987ef0c6a003415181710ac10006310800f000a078c00082c505862d54134808e8003003c5aa802316aa003c00883db00222d545a982d11d6e0b2c0008ef91d9a007c0038d6900260b4c6db80031bc2003c73e800503c60a440eb8561004a005c0088b5516a6001c00d887f008217d200dcb5316aa0d84008800707ea01f4131401796ae3d240f68da102560f542b9815f04fe163c1bf8027067a07dc0be801b00020b0400b401b9cd212bc21584e700ea0ec426980571dae02e42b281db08ae0174081853107f2006c7af4027800e2d3c28f82628037009c260401196aa2d4c1688eb70596000477c8ecd003e004c1698db71bc2003c0038e7d000a35a41038781009611bc5a78ce9083a368424784b109820184734815500860534257858f08ae10ac2b284e71dae05ac26980750ac63d7c66b83510021005e00281e3000e005c05f854c802f00ac5a7400196aa000443c8b5280032d540078023002e004c5aa83ed002e001c009800f000a126417380e5055a1284098801b0002155426e401b812a2d4c49a85f509ba126c2aa81b10f5a103c186401796aa005c43c8b52802f003c5aa80230026001c3b7800f040e00142378b5500de02c42da804b031a0b2c6db801b1b4237841698d6905e20f542b98e7d029a167c3c08ce907fe09fc3f7848f00923b3400f80171cd2115c212805516a63adc168856508563b5c2d0816b005a2d4c49a8a3506ae00cc075402d80ea059c1b882a106c6335c063402386f2088a00bc94d0fde00140f1832900722d4c49a843707c62d5c143822b08360e3400b401f8fde0d2c00780050266078c5aa808e803b114c2bb4013801e00140c280070afe2d3c0338621169e147c131400f96a60ba45aa400d8a92003431c84f8801b25dc2a4821704e900165aa8007079209943108443000a0034007801308e600745a78343003e047411082070a4202bc286401f800a001c00683c904ca1884221800f002600745a78343011e1c6c0548b5906be0f2c0118499031a063c1ed81c30996148400f849f019213342788295022e04640468086804718840eb820708d100762fa868b0c4208c2009c185075a075c5a781af035601b45ac835f07960a52007cb5505d22d4a006cb550d16053c05d8b5b001e06142398507001a0f245ab89f509b6142c3b287670c42110c2fa871b084e1e0c5a98adb0f7205dc055400f96aa0994310844303ae081c239868b029e141c00685f50e36109c1328b570c42110c0eb808b16b202ec5ad83c9140200142f1848303560a541bc855916a500365ab86b10da215541288046800b2d54003868b029e141c3108097088611b42c980130bea142c04f87ef040e0f24265852100a2017c16d8b4f091e355c6b48cd704ca37846748599024a0ccc178829b009e15cc73e859f094e36840c28db704ba01940118783093202240af827f08e61d943b3871b0bc60014003868b029e188404b844308da164c00980a90a16027c1e4801d00a22d3c0c781ef09320ca401d80370126100404c83e7080e08bc1ec89a1060e0414083807b00ed0016734800500e21f4418c81bd0a6900165a7848f05b6129c66b81851b6e33a46d080050596013409783a503de083c5ac8f5f001a061400e8b4f093202a40a281430326089c0bf820d016606c40d484cd051a101a006c49513363d2400682d100a60574007400d800a013409783a51d7200b402c803d02d6003202fc499054e0c041448407152e2a64048405196aa0ba45a94013800e09946f08d691aae049419982f105b6335c14d804f0ae639f4310809f169e123c67485990b3e0f24221846d0b261e0c04b8499059602240af827f0d16053c28384730eca1d9c38d84a716ae3d1c05d808b08aa27d450089fb079e2d6c0de81851b6e028c6d080230ada01940268013000e188404b868b029e2d5c24c850b0652056456d8b52802739a409783a516aa2d6c3108b5906de3d7c3f78013129201442d0885902ba0ec4298838d0f92017c27080b90ace076c266805d09e20fcc18140638d661c6c05483ed00c62bbc1038b4f099a0d0c2bc40bb836a2d4a05bc1e103e501be5a7841900dd02d60c2819880c72bbc359856900c502be24c831880df2d3c1f8806f0a3e24ac0dc4097823602bc23640358bee00d2049c1a90b1501be2a78b4e8057147c3c0826280170b9400580f30056025c049806e816316d41ca40af840e1432056c10d0b85028e16d8b4f19d2123c051408f8b26023a053c39f05d618dc01f84ca806325bc01840a39b6e35a46ab835280c71e04031409f8f0211b2036c62100d9024e172829f0451023e1ed81d2811727841e4408985e21052030c06105e100b6766804d005a3b5c0b440659cfa15b4032405380a2148c0294085840e0f6a03ec51d0aa901d65ab8f49001901c639789eb061d01be2ec82fc801b0e9c22f80570172076c02e800d03923d74227406d84422f2c08e406b95b608140bc4067840e1dec1f7406585961092031c71b0bea1c5a02ccecd00a5003e1d785a1001d004602c858d0856139c0b5856d0aca3b5c26984f50766015c05c81db00ba0044006400582b60a747398004802b) (ReplayFast.packedGroup 5 0x1ac0048b55000a0b0c0f182c505be2d3c1db800116ae1ee422383d306f20944263828080172d5400485a300162d4c000801104a600240038635000600140068165064a156a006c3fb03c62d3c1a182c903fa150c096800c80172d5400485a30006004c0008005000e002431a800b0a29004e5aa8b590012168c5a98b5715b6000c0da80b506f2111a008cb550012168c5a9800903e22d3c0088b1f0ff2000c00284b7099e1112008c005000200240088b5906ca2c7c0e3401180122d4c0078635000a00445aa400b830a2d3c0fe800a801f1dd4004400d801a060a005c1ed169e122c0f182c9025a064c1a1807901022d641d48483002a0d7c2e1809908f6108419c808305be099c0df4009800600140f18b550036063c00482c304d2023a004c003003600041fe8b5500260014000800f0006006c0c783fd002e001c5aa8b53003a122c15482ed037e0024005801e8013000c000801b07fa00745aa8b53002e003c0c7800509160bb415481bf09b20c841a1893510f212640f6800903c62d641a480190f020f6a00cc0a90e3605fc1f68b5908e212ac11e81bf040e164c5f0820b09aa01140d880990e1e006427880cf0646092416b8187028e0852009c5430025007e57a80030002126404280a90b82031200ecb550006006c5a7878107b5006e0038005009618842364017800a000c007800903c6001c0c2857f0c42075c2bb843b169e081c2418b5909ca17da007cb55000600140f1800f031e005c1618269011d005e5aa8b5716a61ee40018001001e0ff456d8005000e004c24583430fde0dec18882dd09d2179c053401380062d3c3c083da801f003c5a98b5715b62d540018001000a078c31084a10aee012c3dc8011097e0fec194801316ae2b6c001857b16b2179c38d85f5048e01ca009cb4f0a860be40c1809d057500465ab87b915b6001c43c87f906e606a413b853d073e179c2fa803f08d60baa007cb5316ae0024001800503c606142bb800f16b200c2007cb570f722b6c05a837905f100265aa8003000200140f1801d16a600243598063011e0fb4098804b055206d41fe8451037d00265658003000a078c00e8001000e06142bf85af042e18840eb83dd169e081c0ff8009036a003c3108b170aba16242c280fd1471003e1fd800f0bee094c131853f0462146458283b505e60c02007c32103da2d64007807f0656118c21f82d702f60ac2007c32103da06145ac848306be0cac23082d7015a0c0c034823d01f1000e5aa82e916a500060008b550b460014007800305860b1413480070002078c00840038fde001c0008635001e00140f18b550a2a168c5a782c9096e)) (q (ReplayFast.packedGroup 2 0x3c00380090c6a00040f182df169e0edc00682530022064c05283250a510046136809b005200ba006c00503c6000c00582c3058a09a40c281dd03fe0b7c5a780b716a62d540078007001218d40008b59090607c400681ed06be099c07c8113005e100c29082950c0619fa006cb590006002c5a981850906) (ReplayFast.packedGroup 1 0x5a88b4d000212e45ad84bd03d500060048b550b460014001800b05860b141348b5316aa)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x58000000a0000080a2001001000000000000085000000810000004000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x58000000a0000080a2001001000000000000085000000810000004000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x58000000a0000080a2001001000000000000085000000810000004000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [26, 52, 59, 84, 86, 91, 144, 156, 169, 173, 175, 183, 205, 207, 235, 236, 238] 0x58000000a0000080a2001001000000000000085000000810000004000000 hsat ?_ (by rfl)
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
  · change Q7.OrbitH7.ext p d 84 ≠ false
    have hv : Q7.OrbitH7.ext p d 84 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 19) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j16.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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

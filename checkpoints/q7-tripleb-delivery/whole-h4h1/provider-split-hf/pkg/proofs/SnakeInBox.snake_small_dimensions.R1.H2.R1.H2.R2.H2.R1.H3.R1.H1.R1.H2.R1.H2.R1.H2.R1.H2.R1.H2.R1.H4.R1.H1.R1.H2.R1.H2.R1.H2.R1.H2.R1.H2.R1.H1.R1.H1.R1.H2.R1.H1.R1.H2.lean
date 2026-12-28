import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1d6334658c3)) (.fork (leaf 0x1d21c434867) (leaf 0x12789e))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x13e26c4781f) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x2023846c8d1)) (.fork (leaf 0x20220438841) (leaf 0x13583a))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1822c4568a9) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x1ba3646a895)) (.fork (leaf 0x1e61ec39833) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xb613425843) (leaf 0x15222414809)) (.fork (leaf 0x1d62b45588b) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1da3ac7186b)) (.fork (leaf 0x1aa2d44a893) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x1021842e821) (leaf 0xc6d8623e)) (leaf 0x17a2ec5689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10210d) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xda1942682d) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x16a2b452825) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x13e2444788b) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xb6565234)) (leaf 0x2f85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1c23646b8d5)) (.fork (leaf 0xfe1dc2b837) (leaf 0x1328b4))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xbe15c27847)) (.fork (leaf 0x15e2ac5388f) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x13e2744d88b) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xd5da4246)) (leaf 0x1ca324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(inc h 6 4 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 0 (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 1 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 10 6 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1da3346284d)) (.fork (leaf 0x1d61bc3584b) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1c22844e891) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1e639c718c3)) (.fork (leaf 0x15623c45883) (leaf 0x117e2844e))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x1ee3cc6b8d3)) (leaf 0x3d05e0b816a2c84a034)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x2e83d03e0780ea1c82a034) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1da2f4568a5) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13f84e))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0xce595242)) (leaf 0x1fe2fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1a233448851)) (.fork (leaf 0x1de1bc3382f) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x6a054)) (.fork (leaf 0x1622a453889) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ee39c63867)) (.fork (leaf 0x16228448889) (leaf 0x126e46274))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0xbf57723a)) (leaf 0x1f22e45a839)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x1c23746689d)) (.fork (leaf 0x102a03) (leaf 0x10d613424))) (.fork (.fork (leaf 0xea1742a815) (leaf 0x2023f44087d)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x7e0e41b833) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1422744681d) (leaf 0x14167b284))) (.fork (.fork (leaf 0x1ce1dc33827) (leaf 0xdc5b1360)) (leaf 0x1ce35c678c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 29 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(low h 58 [57, 60, 62, 42, 26, 122] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 86 [82, 94, 118] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(inc h 8 5 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(inc h 4 3 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 10] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 31] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 51 [59, 19, 115] (by decide)),(prev h 12 5 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ba344668c5)) (.fork (leaf 0x1d21e434865) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1ea3545a875)) (.fork (leaf 0x14227c4e821) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1d6394718c3)) (.fork (leaf 0x15224444809) (leaf 0x11562326a))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x1ea3946a8c5)) (leaf 0x17a2e45a895)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xf21d439865) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x2943283504e09812c2100a) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1d62ec558a3) (leaf 0x1686c9590)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x13e2644b893) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xca58d240)) (leaf 0x1822fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1c2344678cd)) (.fork (leaf 0xde1ac3384f) (leaf 0xf15db256))) (.fork (.fork (leaf 0x109145) (leaf 0x85)) (.fork (leaf 0x16e2bc538a3) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1d239c63867)) (.fork (leaf 0x19e2bc4780f) (leaf 0x13a844))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xba56d236)) (leaf 0x1722dc4c839)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1c23646a899)) (.fork (leaf 0x1021e434859) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x1b235c2c857)) (.fork (leaf 0x1de2fc5788f) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1fe3bc678af)) (.fork (leaf 0x3343684f09c1362484501a) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xde1a433827) (leaf 0xd95ab248)) (leaf 0x1ca33462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 53, 5, 101] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 7 4 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 2 7 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(up h 87 [95, 71, 119] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(low h 77 [78, 79, 73, 69, 109, 13] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(inc h 11 6 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xe21b435865) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1161e3)) (.fork (leaf 0x15a2744888d) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xba16c2581b) (leaf 0xb255d2b8)) (leaf 0x1ee2e45b837)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1be35c69857)) (.fork (leaf 0xfe1dc39867) (leaf 0x105603262))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0x620bc1682b)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1da3946686d)) (.fork (leaf 0x1b22644b889) (leaf 0x13866927e))) (.fork (.fork (leaf 0xda1a432845) (leaf 0xd1d9c336)) (leaf 0x3045f0bc1702c050040))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x3a43c86d0d61a630849052)) (.fork (leaf 0x1e61dc3a873) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xb212422809) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1a625c49883) (leaf 0x13c848))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0xc357f23c)) (leaf 0x2f85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1c237c6789f)) (.fork (leaf 0x1021f42e83d) (leaf 0x110619268))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1822c4578a9) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1be2844f89b) (leaf 0x1438d6))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0xdf5b724c)) (leaf 0x1b234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(bitC h 48 1 4 (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 13] (by decide)),(prev h 0 5 (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 107 [105, 111, 43] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(prev h 9 5 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(low h 105 [107, 109, 97, 121, 73, 41] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(inc h 5 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 79 [80, 77, 111] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 13 4 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1d633c6584b)) (.fork (leaf 0x1d21a433849) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1be27c4b81f) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1e639c728e3)) (.fork (leaf 0x14624c41803) (leaf 0x11462126a))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x17e2ec578ab)) (leaf 0x1622b448831)))) (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1d62ec578ab) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1d638c5586b)) (.fork (leaf 0x1aa2d44c895) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xc8589310)) (leaf 0x1fa2f45a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xe21bc35867) (leaf 0x12b826))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x15e27c4788b) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xb8569236)) (leaf 0x1722dc5a899)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x1b235c6a859)) (.fork (leaf 0x106a0b) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xe214427811) (leaf 0xbe16c2784b)) (.fork (leaf 0x1de2fc578a7) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1762744d81b) (leaf 0x13be704de))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x124898)) (leaf 0x1aa334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(prev h 6 7 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 2 3 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 87 [83, 95, 119] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1d61ac3182b) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1c629451883) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1e63ac71863)) (.fork (leaf 0x19a2444688b) (leaf 0x1378be))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x1ee3cc738e3)) (leaf 0x17e2e45b897)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1b235c4b857)) (.fork (leaf 0xf21dc39857) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x15a29416825)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x1da3ac6686d)) (.fork (leaf 0x111197) (leaf 0x13766727e))) (.fork (.fork (leaf 0x1c619c31823) (leaf 0x122894)) (leaf 0x17e2dc5783f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1e6354698c3)) (.fork (leaf 0x1021c43786d) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x2102202402803004)) (.fork (leaf 0x1722a452889) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1d239c728c9)) (.fork (leaf 0x12e25449883) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xc157b2f4)) (leaf 0x3e85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1021f43d83d) (leaf 0x10e615428))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1822c4578ad) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1e638c69873)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x14267d284))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0xdd5b3364)) (leaf 0x1a232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(bitC h 10 1 2 (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 17, 113] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(prev h 4 7 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 12 7 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ba3446688d)) (.fork (leaf 0x1d61ec3686b) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1822844e899) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1e63ac738e3)) (.fork (leaf 0x1922a444809) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x1da3ac668cb)) (leaf 0x17a2d452895)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1b235c698c7)) (.fork (leaf 0xf21d432855) (leaf 0x130830))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x4207c0e81b)) (.fork (leaf 0x15a2ac4682d) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1ae27c4c897) (leaf 0x13466127c))) (.fork (.fork (leaf 0xe619431823) (leaf 0x121812)) (leaf 0x17e2ec5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x1a233c64851)) (.fork (leaf 0xde1ac2782f) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x5602c)) (.fork (leaf 0x16e2bc53827) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ce38c63867)) (.fork (leaf 0x1a224447889) (leaf 0x125643484))) (.fork (.fork (leaf 0x2b83703e0600ba1502601c) (leaf 0xbd5732e4)) (leaf 0x1f22e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1f23646a899)) (.fork (leaf 0xfa1ec3585b) (leaf 0x10c611266))) (.fork (.fork (leaf 0xb215422815) (leaf 0xde1ac33863)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x2023c4748d1)) (.fork (leaf 0x1422744d895) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0xdb5af24a)) (leaf 0x1ce33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(low h 46 [48, 42, 38, 62, 14, 110] (by decide)),(prev h 3 6 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(inc h 12 3 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1de3446788f)) (.fork (leaf 0xfa1b43582d) (leaf 0x12a824))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x2023e47b8e9)) (.fork (leaf 0x16a2b4548a5) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1da3a472865)) (.fork (leaf 0x19a2744680d) (leaf 0x11de34270))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xb4561234)) (leaf 0x3d85f0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1ae34c4b857)) (.fork (leaf 0x1ee1dc39867) (leaf 0x106e06262))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x1722dc1c837)) (.fork (leaf 0x17e2c4578a7) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1b22844c889) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x123896)) (leaf 0x1a632c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ba35469855)) (.fork (leaf 0xf61dc39833) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xd216424809) (leaf 0x14620c11803)) (.fork (leaf 0x1762b4558a3) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1d239464869)) (.fork (leaf 0x16a2644a893) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0xc4d82302)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x11161b268))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1822c457831) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1be2844f81f) (leaf 0x145683286))) (.fork (.fork (leaf 0xd219c32829) (leaf 0xe05b924c)) (leaf 0x19e334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 1 2 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(prev h 5 7 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(inc h 13 6 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1d633c658c3)) (.fork (leaf 0xf21a433829) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x13e25c4781f) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x14622c41803) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x17a2ec568ab)) (.fork (leaf 0x1822c456891) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1ea3746a855)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1d62bc558a3) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1de3ac7186b)) (.fork (leaf 0x16a2744c895) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x10218428821) (leaf 0xc758730c)) (leaf 0x1822f45a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x10616d) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xca15424845) (leaf 0x110a1f)) (.fork (leaf 0x15e2a4538a3) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x19e27c4888f) (leaf 0x1398c2))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x11b806)) (leaf 0x1822e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1ee1dc33857) (leaf 0x10960b264))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xee19c2b847)) (.fork (leaf 0x1de2bc5582f) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1de3ac738af)) (.fork (leaf 0x1762744d893) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0xd65a5348)) (leaf 0x1ca334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(prev h 6 5 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(bitC h 53 0 2 (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 10 7 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1da3746684d)) (.fork (leaf 0x1d61ec35863) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1822844e821) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1e63ac718c3)) (.fork (leaf 0x19626c45883) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x1da3ac728e3)) (leaf 0x2f05c0b51642904a034)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ee3646b897)) (.fork (leaf 0x10a175) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x14227c1081f)) (.fork (leaf 0x17a2b44682d) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xcf597242)) (leaf 0x1fe2fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x10616f) (leaf 0x12d82a))) (.fork (.fork (leaf 0x18e19c23843) (leaf 0x72064)) (.fork (leaf 0x1d22a453889) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ce31c53867)) (.fork (leaf 0x1a22c448889) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0xc05792f0)) (leaf 0x17e2ec5589b)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1ba3546689d)) (.fork (leaf 0x1021f43d86d) (leaf 0x10de14426))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x1ba3344e88d)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x720dc19817) (leaf 0x1ee3cc71873)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xdcdb2362)) (leaf 0x1151c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(bitC h 57 0 4 (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 8 7 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 51, 99] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(prev h 4 5 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 11] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 12 6 (by decide))⟩,(bitC h 34 1 4 (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1a23346288d)) (.fork (leaf 0x1d21a432829) (leaf 0x128820))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1c22844f899) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1e6394718c3)) (.fork (leaf 0x15226444809) (leaf 0x13683c))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x1de39c678c7)) (leaf 0x1722d452895)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xea1cc32855) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0x13e25c0f817)) (.fork (leaf 0x1d62ec5582b) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1ae2644b893) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xd619431823) (leaf 0xcb58f240)) (leaf 0x1822fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x1a233c66891)) (.fork (leaf 0x1de1bc35867) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xae12423843) (leaf 0x87)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ee39c71867)) (.fork (leaf 0x14224447889) (leaf 0x124e42274))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xbc5712e0)) (leaf 0x1822e45a899)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1f23646a8c9)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x133836))) (.fork (.fork (leaf 0xba1642a815) (leaf 0xd219c32863)) (.fork (leaf 0x1de2fc5782f) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x114a27)) (.fork (leaf 0x10f19b) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xd219c23827) (leaf 0x12581a)) (leaf 0x1ce324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 7 6 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 3 4 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(conC h 9 (by decide))⟩,⟨(bitC h 12 1 1 (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 35, 19] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1a233c6588f)) (.fork (leaf 0xda1ac3284d) (leaf 0xeadce252))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1ea394718c5)) (.fork (leaf 0x19a2b44888d) (leaf 0x138840))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xb355f2bc)) (leaf 0x16e29c4b837)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1ae34c63857)) (.fork (leaf 0xee1cc33857) (leaf 0x105e04406))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x1622bc1882f)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1da3345686d)) (.fork (leaf 0x1b22644a889) (leaf 0x140850))) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0xd2d9e33a)) (leaf 0x1c631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1b235469895)) (.fork (leaf 0x1e61ec3a873) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xb214424809) (leaf 0x11620c05803)) (.fork (leaf 0x1762bc568ab) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1f23a4728c9)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x12be50278))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xc3d802fe)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1be35c6789f)) (.fork (leaf 0x1021fc3d86f) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1622bc54831) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1be2844f897) (leaf 0x144e82286))) (.fork (.fork (leaf 0xf21a433865) (leaf 0xdfdb824c)) (leaf 0x1d236464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(prev h 0 7 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(prev h 9 7 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(prev h 5 5 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(inc h 13 5 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x19a32c6288d)) (.fork (leaf 0x1d21c434865) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x14227c4e899) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ce394718a3)) (.fork (leaf 0x18628c41803) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x1ba354668c5)) (leaf 0x1101b1)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xba1540e815)) (.fork (leaf 0x1d62bc5588b) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x16a2744a815) (leaf 0x13e84c))) (.fork (.fork (leaf 0xce19431843) (leaf 0x120890)) (leaf 0x1fa2f45a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xe21bc3382f) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x102145) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1d239c718a7)) (.fork (leaf 0x19e2bc4788b) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xb956b236)) (leaf 0x1722dc5a839)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1f23646b899)) (.fork (leaf 0x1021e43a859) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1a233c2884f)) (.fork (leaf 0x15e29c4782f) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x17627c4d88b) (leaf 0x13d673282))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0xd85a9248)) (leaf 0x1ca354668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(bitC h 23 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 2 5 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(inc h 11 4 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1d61ac2582b) (leaf 0x1298a2))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x10f1e3)) (.fork (leaf 0x19a2744688b) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0xb155b2b4)) (leaf 0x1ee2e45b8a7)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0xf21dc33837) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xde19c17827)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1422644b889) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xd159b244)) (leaf 0x2023045f8b9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1e635c698c3)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xb212423809) (leaf 0x2402803004003004)) (.fork (leaf 0x1722c454889) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1d239c72869)) (.fork (leaf 0x1a625449883) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0x11e88c)) (leaf 0x3e85f0bc1762c84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1021f43a85d) (leaf 0x1348b8))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x17a2d44e895)) (.fork (leaf 0x1e22c4578ad) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0xee0e41b817) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x12689c)) (leaf 0x1a232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(bitC h 48 1 1 (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(prev h 0 3 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 9 4 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 11, 59] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1da3446684d)) (.fork (leaf 0x1d61b43582b) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1422744c821) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1d639c718a3)) (.fork (leaf 0x13623445883) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x1b235c6a8d3)) (leaf 0x3d05e0b51642904a034)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1be3646b897)) (.fork (leaf 0x1ea1d432855) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x13a26c0e81b)) (.fork (leaf 0x17a2c45682d) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1e23b4758ad)) (.fork (leaf 0x16e27c4b893) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xcd593242)) (leaf 0x1fe2fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1a233c48851)) (.fork (leaf 0xfe1bc3382f) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x5b036)) (.fork (leaf 0x1161a7) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1ee3bc73867)) (.fork (leaf 0x16224446889) (leaf 0x125e44486))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x11d80a)) (leaf 0x1f22e45a899)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1b23544c859)) (.fork (leaf 0xfe1ec3585b) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xba15422815) (leaf 0x2023c440871)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x2642c81d0360680cc11012) (leaf 0x1ee3d479873)) (.fork (leaf 0x13a26c4a88d) (leaf 0x1428d4))) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0xdbdb035e)) (leaf 0x1ce33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 8 3 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(filled h 26 (by decide))⟩,⟨(bitC h 18 1 4 (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 33 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 25 [26, 27, 29, 17, 9, 89] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(prev h 12 4 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1be33c4784f)) (.fork (leaf 0xe21b43282d) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xca13422843) (leaf 0x2023e4748d9)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1da39452865)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xb5563234)) (leaf 0x3d85f0b816e2c84b036)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1be35c4b857)) (.fork (leaf 0xfe1dc33857) (leaf 0x10760740c))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xda19426845)) (.fork (leaf 0x17e2c45788f) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1e23bc738cf)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0xd4da2246)) (leaf 0x388690ca18c31061842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1aa34c62855)) (.fork (leaf 0xf61cc31833) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x12222408809)) (.fork (leaf 0x1762b45588b) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1de3b47586b)) (.fork (leaf 0x16a2744a893) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1021842f851) (leaf 0x11f88e)) (leaf 0x1fa2f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x116a2b)) (.fork (leaf 0x2022043e841) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1622bc48831) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1be27c4d897) (leaf 0x145e84286))) (.fork (.fork (leaf 0xe21a433849) (leaf 0xe0dba24c)) (leaf 0x19e3346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 1 4 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(inc h 10 4 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(inc h 13 7 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1d63346588b)) (.fork (leaf 0xf21a433849) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1be27c4d81f) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x202384688a1)) (.fork (leaf 0x12622c41803) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x1622bc568ab)) (.fork (leaf 0x1e22c4568a9) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1b235462895)) (.fork (leaf 0x1e61cc31833) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x19222424809)) (.fork (leaf 0x1762bc558a3) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1da3ac5586b)) (.fork (leaf 0x16a25449815) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1021842c851) (leaf 0xc758723e)) (leaf 0x1fa2f45d8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x2d83b03e0700da1a83204c) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xca13424845) (leaf 0x10ea1b)) (.fork (leaf 0x1ca2d452825) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x15e27c4888f) (leaf 0x139842))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xb6d66234)) (leaf 0x3d85f0b816e2c853096)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xee19c2b837) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xe214427849) (leaf 0xde19c27847)) (.fork (leaf 0x15e2ac4782f) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1de3ac738cf)) (.fork (leaf 0x17627c4e89b) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0xd5da4346)) (leaf 0x1aa334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(inc h 6 5 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h 54 [53, 56, 50, 62, 38, 118] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 1 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 10 6 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1da3746688d)) (.fork (leaf 0x1d61bc3582b) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x14227448821) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1e639c718a3)) (.fork (leaf 0x15626c45883) (leaf 0x11862926c))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x1d239c728e3)) (leaf 0x3d05e0b816a2c852034)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1b235c63857)) (.fork (leaf 0x105175) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x1422741081d)) (.fork (leaf 0x15a2944682d) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x7e0bc15827) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x13666527e))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xced96242)) (leaf 0x17e2ec5783f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1ae354698c3)) (.fork (leaf 0x2dc3b83f0700de1a82702e) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x6d05a)) (.fork (leaf 0x1722a453889) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ee39c53867)) (.fork (leaf 0x1a228448889) (leaf 0x13b846))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0xbfd782ee)) (leaf 0x17a2ec5589b)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1021f43d875) (leaf 0x10de14266))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x2023fc4087f)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x720dc19827) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x1ba2744a81d) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0xdcdb224a)) (leaf 0x38c3986b0c818e30843046))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(bitC h 57 0 2 (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 31] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 8 6 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(low h 55 [56, 53, 63, 39, 23, 119] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(filled h 44 (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(prev h 4 4 (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 19] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(inc h 12 6 (by decide))⟩,(low h 99 [100, 97, 107, 115, 67, 35] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1da344668c5)) (.fork (leaf 0x1d21a432849) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1822844f899) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1d6394718a3)) (.fork (leaf 0x19224444809) (leaf 0x115623444))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x1be35c678c7)) (leaf 0x1ea2f45c8b5)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xfa1d439865) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x10914b) (leaf 0xbe15c0f817)) (.fork (leaf 0x1d62ec5588b) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x16e2644b893) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xd619431843) (leaf 0xcad8e240)) (leaf 0x1822fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1e2344678cd)) (.fork (leaf 0xde1ac3382f) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x7)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ee39c718c7)) (.fork (leaf 0x12223c46889) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xbbd702de)) (leaf 0x1822e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1c23646a859)) (.fork (leaf 0x1021e42c839) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x20238440861)) (.fork (leaf 0x17e2bc4782f) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1de33c5786f)) (.fork (leaf 0x10d19b) (leaf 0x13e675282))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0xd9dac248)) (leaf 0x19e324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(bitC h 36 0 4 (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 7 5 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(prev h 3 3 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(bitC h 12 1 0 (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(inc h 11 7 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xe21b43582d) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x16a2b4528a3) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1da39471865)) (.fork (leaf 0x19a2744888d) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0xb2d5e2ba)) (leaf 0x1ee2fc5b837)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ee35c698c7)) (.fork (leaf 0xfe1dc39857) (leaf 0x105e04262))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x1622b41882d)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1722644a889) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xea1a432825) (leaf 0xd259d338)) (leaf 0x1a631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1141d3)) (.fork (leaf 0xf61d439833) (leaf 0x12e82c))) (.fork (.fork (leaf 0xd212422809) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x15e2b4558a3) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1a626c49883) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0xc357f2fc)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x110619430))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x14227c4e89b)) (.fork (leaf 0x1e22c4578a9) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0xee0dc19827) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x14227c4d81f) (leaf 0x144681286))) (.fork (.fork (leaf 0xe21a433865) (leaf 0xdf5b736c)) (leaf 0x1d234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(prev h 0 6 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(prev h 9 6 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(bitC h 40 1 3 (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(prev h 5 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 59] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 79 [80, 77, 15] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(prev h 13 4 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1ba334658c5)) (.fork (leaf 0x1d21a433829) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1ce394718c3)) (.fork (leaf 0x18624c41803) (leaf 0x114621440))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x1de3ac578ab)) (leaf 0x3603c0600b11582a048030)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1762bc5582b) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1d632c5586b)) (.fork (leaf 0x1aa2d44e895) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x120810)) (leaf 0x17a2d45683d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xe21bc3384f) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x2023fc7b8df)) (.fork (leaf 0x16e2bc548a7) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x19e27c4788b) (leaf 0x12263d272))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xb8d6a236)) (leaf 0x1f22e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x1c23646b899)) (.fork (leaf 0x1021e43a869) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xf61ac2d84b)) (.fork (leaf 0x17e2bc5382f) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1de3ac678af)) (.fork (leaf 0x17627c4d893) (leaf 0x141852))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0xd7da8248)) (leaf 0x1ca334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,(low h 88 [86, 84, 96, 72, 120, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 2 4 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 11 3 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1d61ec3582b) (leaf 0x129822))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1c629c51883) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x3c43c8730e41c630851062)) (.fork (leaf 0x15a2744688b) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0xb0d5a2b2)) (leaf 0x1ee2fc5c8b7)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1be35c698c7)) (.fork (leaf 0xf21dc33857) (leaf 0x103e00260))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x7e0dc17827)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x1e23b4668ad)) (.fork (leaf 0x13225c4a889) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xd0d9a244)) (leaf 0x1fe2fc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1e635469893)) (.fork (leaf 0x1021c437869) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x610a212422843084)) (.fork (leaf 0x1d22a452889) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1d239c728a9)) (.fork (leaf 0x13625449883) (leaf 0x12964b276))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x11e80c)) (leaf 0x3e85f0bc1762a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1fa3746689d)) (.fork (leaf 0x1021f43a86d) (leaf 0x134838))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1de33c5788f)) (.fork (leaf 0x1622bc56891) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x12681c)) (leaf 0x1b232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(low h 113 [114, 115, 121, 97, 81, 49] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(prev h 0 2 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 9 3 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1da3446688d)) (.fork (leaf 0x1d61b43584b) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1c22844e899) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1d639c718c3)) (.fork (leaf 0x11e23445883) (leaf 0x11762726c))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x1de3ac678cb)) (leaf 0x3d05e0b816a2904a034)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xfa1d432855) (leaf 0x1308b0))) (.fork (.fork (leaf 0x19a17426845) (leaf 0xba16c0e81b)) (.fork (leaf 0x1da2b45582d) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x121892)) (leaf 0x17e2ec5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1e234467891)) (.fork (leaf 0xfe1bc3384f) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x5a034)) (.fork (leaf 0x34c3985b0a814e28843026) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ce38c53867)) (.fork (leaf 0x14224446889) (leaf 0x125e44274))) (.fork (.fork (leaf 0x10615d) (leaf 0xbdd742e6)) (leaf 0x1722d454839)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1f23646a859)) (.fork (leaf 0xfe1ec3985b) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xea1642a815) (leaf 0xee1cc33863)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1ee3d4798e3)) (.fork (leaf 0x1422744d88d) (leaf 0x142854))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0xdbdb024a)) (leaf 0x1ae33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(filled h 25 (by decide))⟩,⟨(low h 83 [84, 81, 91, 67, 115, 19] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(bitC h 45 0 2 (by decide)),(prev h 3 7 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 121 [122, 123, 113] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(inc h 12 4 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1a233c4784f)) (.fork (leaf 0xda1ac2682d) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xca12422843) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1d239452865)) (.fork (leaf 0x19a2b44680d) (leaf 0x11e635270))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xb4d62234)) (leaf 0x3d85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ee37c6b857)) (.fork (leaf 0xee1cc2b837) (leaf 0x107607262))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x20230440841)) (.fork (leaf 0x1622bc5388f) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1e23bc758af)) (.fork (leaf 0x1b22e44c889) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xea19422825) (leaf 0xd45a1246)) (leaf 0x1c634c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1aa34c62895)) (.fork (leaf 0x1e61dc39833) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x18620c21803)) (.fork (leaf 0x1d62b4558a3) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1d239454869)) (.fork (leaf 0x1aa2644a893) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1021842f859) (leaf 0x11f80e)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1fe37c6789f)) (.fork (leaf 0x2022043f841) (leaf 0x11161b434))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0x1da394568a5)) (.fork (leaf 0x1e22c457891) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x13e26c4b88f) (leaf 0x145683504))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0xe05b9370)) (leaf 0x1d633c668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 1 3 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 18] (by decide)),(inc h 10 3 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(prev h 13 6 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1d633c6588b)) (.fork (leaf 0x1d21e434867) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x17e27c4b81f) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1d639c728e3)) (.fork (leaf 0x18622c41803) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x1da3ac568ab)) (leaf 0x1e22c456891)))) (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600a804) (leaf 0x1ea35462855)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x12f82e))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x13a2340e80d)) (.fork (leaf 0x1762bc5588b) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1d638c6586b)) (.fork (leaf 0x1aa2744c895) (leaf 0x13065927a))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xc7d8830e)) (leaf 0x17a2d45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x10a16d) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xca15426845) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x16e2a4538a3) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x19e2bc4888f) (leaf 0x12163b272))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xb7d68236)) (leaf 0x1722dc5a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1b235c6a899)) (.fork (leaf 0x1ee1dc33837) (leaf 0x10960b414))) (.fork (.fork (leaf 0xc214427811) (leaf 0xba16c2684b)) (.fork (leaf 0x17e2bc5388f) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1762744d88b) (leaf 0x13be70280))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x124818)) (leaf 0x1ca354628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 10 [12, 14, 2, 26, 42, 74] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 6 6 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(bitC h 53 0 4 (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 2 2 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1da3344684d)) (.fork (leaf 0x1d61ac3184b) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1c22844e821) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1e63ac718a3)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x13783e))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x1de3ac738e3)) (leaf 0x3d05e0b816a2c852094)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ee3646b857)) (.fork (leaf 0xf21dc39867) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0xda19416825)) (.fork (leaf 0x1da2f45682d) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1da3ac668ad)) (.fork (leaf 0x110197) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0x122814)) (leaf 0x17e2dc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1ae35469893)) (.fork (leaf 0x10a16f) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x79072)) (.fork (leaf 0x1622a452889) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x340580a012223846010) (leaf 0x128649276))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0xc0d7a2f2)) (leaf 0x3e85f0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1ba3546685d)) (.fork (leaf 0x1021f43d85d) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x1da3345688d)) (.fork (leaf 0x1622bc568a9) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x16e0e41b833) (leaf 0x1ee3cc69873)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xdd5b324a)) (leaf 0x19231c62889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(prev h 4 6 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 91] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 12 7 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1da374688cd)) (.fork (leaf 0x1d61b435863) (leaf 0x1288a0))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1f23dc798b7)) (.fork (leaf 0x14227c4c821) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1e6394718a3)) (.fork (leaf 0x19226444809) (leaf 0x1368bc))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x1a233c668cb)) (leaf 0x1ea2e45a8a5)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1be3646b8d3)) (.fork (leaf 0x1ea1d439865) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x19a13425845) (leaf 0xee15c1b817)) (.fork (leaf 0x1da2b4558a5) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x16e27c4c897) (leaf 0x133e604be))) (.fork (.fork (leaf 0xe619431843) (leaf 0xcbd9031e)) (leaf 0x1822fc5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x1a233c66851)) (.fork (leaf 0xfe1bc3582f) (leaf 0x12c828))) (.fork (.fork (leaf 0xce12423843) (leaf 0x4e01c)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1ce38c638a7)) (.fork (leaf 0x16224447889) (leaf 0x125643274))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xbcd722e2)) (leaf 0x1822e45a839)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1b235464859)) (.fork (leaf 0xfa1ec3985b) (leaf 0x1338b6))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xea1cc32863)) (.fork (leaf 0x1de2bc4782f) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x2023c4778e9)) (.fork (leaf 0x11219b) (leaf 0x13f677282))) (.fork (.fork (leaf 0x1ce1a433847) (leaf 0x12589a)) (leaf 0x1ae33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(prev h 7 7 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(prev h 3 5 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(bitC h 12 1 2 (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 35, 115] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1de344678c7)) (.fork (leaf 0xda1ac3282d) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x112a23)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1ca38c628a5)) (.fork (leaf 0x19a2b44e88d) (leaf 0x1388c0))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x11a804)) (leaf 0x1ee2dc53837)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ee35c69857)) (.fork (leaf 0xee1cc33837) (leaf 0x106605262))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xee1cc1b833)) (.fork (leaf 0x1de2c4578ab) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1722844c889) (leaf 0x1408d0))) (.fork (.fork (leaf 0xd219422825) (leaf 0x123816)) (leaf 0x1c631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1ba35469895)) (.fork (leaf 0x1e61d439833) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xd214424809) (leaf 0x12620c09803)) (.fork (leaf 0x1d62bc568ab) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1f23a4728a9)) (.fork (leaf 0x13a2644a893) (leaf 0x12c651278))) (.fork (.fork (leaf 0x10aa13) (leaf 0xc4581300)) (leaf 0x1822f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1be35c6785f)) (.fork (leaf 0x1021fc3783f) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xb215c23817) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1822c457891) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1f23d4798b5)) (.fork (leaf 0x17e2844f88f) (leaf 0x144e82502))) (.fork (.fork (leaf 0xd219c32849) (leaf 0xdfdb836e)) (leaf 0x3a06c0d019231862048))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 87 [88, 85, 119] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 106 [105, 110, 74] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(prev h 5 6 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(prev h 13 5 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x19a32c4684d)) (.fork (leaf 0xf21a432849) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1ea3945a875)) (.fork (leaf 0x14227c4e891) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1e63ac728e3)) (.fork (leaf 0x13224444809) (leaf 0x114e22442))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x1da394668c5)) (leaf 0x17a2e45a8a5)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x13a2540e815)) (.fork (leaf 0x1d62bc5582b) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1aa2d44a815) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xce19431823) (leaf 0xc9d8c240)) (leaf 0x17a2d44e83d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1a233c668c9)) (.fork (leaf 0xfe1bc35867) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x105145) (leaf 0x5)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ee3a473867)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x12363f272))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xb9d6c236)) (leaf 0x1722dc54839)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1c23646a8c9)) (.fork (leaf 0x1021e43a839) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x1b23542c855)) (.fork (leaf 0x1de2bc5382f) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1de39c678af)) (.fork (leaf 0x17626c4581b) (leaf 0x13de74282))) (.fork (.fork (leaf 0xde1a433847) (leaf 0xd8daa248)) (leaf 0x1aa33462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 7 3 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(inc h 2 6 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 77 [69, 93, 13] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(inc h 11 5 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x16a2a4528a3) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1131e3)) (.fork (leaf 0x19a2b44688b) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xf61742d84b) (leaf 0xb1d5c2b6)) (leaf 0x1722dc53837)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1be35c69897)) (.fork (leaf 0xf21dc2b837) (leaf 0x1318b2))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0xee19c1b827)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1da394668ad)) (.fork (leaf 0x1722644b889) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xea1b434865) (leaf 0xd1d9c244)) (leaf 0x2023045e8b9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1e635c69893)) (.fork (leaf 0xf61dc3a873) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xd212423809) (leaf 0x640a813024043084)) (.fork (leaf 0x1d22e454889) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1e23a4738c9)) (.fork (leaf 0x13625c49883) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0xc2d7e23c)) (leaf 0x3e85f0bc1762c85503a)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x1021f43a83d) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1ea3545a895)) (.fork (leaf 0x1622bc56831) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x14227c4d88f) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xdedb624c)) (leaf 0x1b232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(bitC h 48 1 3 (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 61] (by decide)),(prev h 0 4 (by decide))⟩,(up h 91 [92, 83, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(inc h 9 5 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(inc h 5 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 13 3 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1da3346288d)) (.fork (leaf 0x1d61ec3786b) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1822844e891) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1d639c71863)) (.fork (leaf 0x13623c45883) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x1ea3cc6a8d3)) (leaf 0x3d05c0b51642904a034)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1be3646b857)) (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xbe16c0f81b)) (.fork (leaf 0x17a2b45288d) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1ae27c4b893) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xcdd94242)) (leaf 0x17e2ec5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1a233464851)) (.fork (leaf 0xde19c2782f) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x5d03a)) (.fork (leaf 0x15229c52889) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ee39c638a7)) (.fork (leaf 0x1a224446889) (leaf 0x126645274))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x11d88a)) (leaf 0x1722d44c839)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1c23746a8cd)) (.fork (leaf 0xf61cc3585b) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x2023e440879)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x105133) (leaf 0x1ea3cc71873)) (.fork (leaf 0x13a26c4a81d) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x1ce1bc33827) (leaf 0xdc5b124a)) (leaf 0x1ce35c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 8 4 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 24 0 2 (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 51 [55, 19, 115] (by decide)),(inc h 12 5 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302601c02003405004) (leaf 0x1de33c4784f)) (.fork (leaf 0xfa1b43282d) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xca15422843) (leaf 0x2023e4748b9)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x10e18d) (leaf 0x11f637270))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xb5d64234)) (leaf 0x3d85f0b816e2c853036)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1ee35c63857)) (.fork (leaf 0xfe1dc33837) (leaf 0x132834))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xea1942a845)) (.fork (leaf 0x1de2fc588af) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1e23bc678af)) (.fork (leaf 0x13e2744d893) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0xd55a3246)) (leaf 0x19a324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1aa34c4a855)) (.fork (leaf 0x1e61ec39863) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1322240c809)) (.fork (leaf 0x1d62ec568ab) (leaf 0x1646c1298)))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0x1da3ac718ab)) (.fork (leaf 0x1aa2744a893) (leaf 0x13d84a))) (.fork (.fork (leaf 0x1021842e859) (leaf 0xc658523e)) (leaf 0x17a2ec5a83d)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x2023846f8d9)) (.fork (leaf 0x2022043c841) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1e22c457831) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x13e26c4b81f) (leaf 0x145e84506))) (.fork (.fork (leaf 0xe21a433829) (leaf 0xe0dba372)) (leaf 0x19e3346584b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 38, 70] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 1 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 10 5 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(inc h 6 3 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(prev h 13 7 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x212c5758848899720ac58b8828898f3b4c1488ed48973289c256c6570e71128643784a0894b288c53944a383c20992250c86d04c9127e19a8a62893721444298a7289330f1455f83c68903210c58b884088ff297c3b743838706298223ec3eb158a0fb223cca270e7111ae4d384699396111e3fd8990888b0a4426a44438912299a21cc26d07721f5c4244085810a163c530408187820f2404083f704d510ce0aa83e48863299c50089ec8817194c36c440984e618cc31643df862a0c4413543d98ea60ee21ebc845162a21221e8c921124609921dcc855109e09b21d5c809138621021d4c53510aa20ba1d0c38b091d0e1e1cd8385896e12121c0c8c307010e0e127888f0703231c136437f896e12e439e437d8b1e295c079837b821a043c135437990c6219c132424f94c2222c127888e86eb295c1aa82bf80fe03aa15ec2bd057e09aa1b9cef51e090b461688d4e86e30b446a6436f85a2352a1b6c2d11a910dae1688d4681f703ec631436981f631821b3c0fb18bd0d9607d8c5c86c703ec62d429d853a31521b0c29d18a50d7e14e8c5086bb0a74627435b853a3132151c2a3186d0d661518c34869f0a8c6194349854630c21a1c2a3185d0ce616d8bd086670b6c5e7432d85b62f32195c2db17950ca615b8bae85a70b4c5cf42fd85a62e7216ac2d517210b7616a8b8e855f2e0416e82af16e50bee16e8b6e85eb29543f142e594a214f202aca5300a90b86531833485bf1b8c57586e085af1b9c31c86b085a3350c0008d44858730e43208c3a85630d4c19d402181fe008408242a5924a249c13242a3985609cc616429d9892312c32c429998722aa461d40fb98ae09dc62c40f981f23002005c00b1822300414c800b05b20b6c60880fb17822f445f1800b18262fe45f6429997aa2a845eb40fb98022edc54a8bb880170b7c07d82db17a60b645e282d7176a0b4c5d282a3053a0a9415882c30532002c7818f011669002e0058b4285330a645a842c385862d6a158c2b116d10a961528b78853b0a745c442a385a22e5a07dc2db05b20adc16982d517ce2fa45ea8bd717a22f045e18bb717622e7c5c880fb055e0a8c5b88b7316da2d840b18b5e81f72e0407d8b7a85bf2ff45f642dd85ba2d741378b5e85bb0a8c5b042db978e09d45e442d9856e0b5c5d942b785b20b6c15b82af05462e0c5c28b7d16e22dcc5b68b6102c22d7a16dc2d517250b661698ba085af0b5c16a82d117290b5e1698ba285ab2e2c0018b8c85a72e641388b9a85a30a7415b8b86853b0a9414e8b76854b0ac41528b6685630b0c1588b5885870b0c1688f011dfe2cca168c00b16810b0e14c8b4e856f0a741578b74853b0a9414e8b64854b0ac41528b5685630ac415b8eff1dfa2cc215bc00b167d0ac614c8b4c855f0a741518b62853b0a9414e8b54854b0a941578efd1df62cba157c00b16790a9614c8b4a85470a745a982a3054a3be477b8b2a854b002c59c42a385322d1a14ec29d05463bec77c8b2c8547002c59d429d96920a665298b448017293c59b400980122b8c005429380122b84005429180122b7c005427d80122b74005427980122b4c005400780122aec0054005800a2a0c0034277800a2a040034275800a29fc0034003800a29f40034001800229ec0014273800229e40014271800229dc001426f800229d4001426d94aa2944537426b94a6293c536426594a229545354259949e294c534425593ae002a129c8ff001509463f88006849f1fbc003423b8fd6001a11bc7e9000d08d63f3800684671eec00142318f72000a116c7b7000508ae3da800284531ecc00142178cde001a10ac66d000d084e3348006841f199c003420d8cca001a104c663000d081e3308006840b197c00342038c56000a100c5bb000d07ce2da800683e316cc00341ed8b5e001a0f1c5ab000d07862b98002838b15bc00141c38ad6000a0dbc565000d069e2b08006834b157c003419d8aba001a0c4c559000d060e2ab800682ff155400341718aa6001a0b3c5250005059628f800282c7147400141618a36000a0afc0070a3200120aec0070a2e00120adc0070a2600120acc0070a2200120abc0070a1e00120a4c0030a1a000209cc0030a16000209bc0030a12000209ac0030a0e0002099c0030a0a0002098c0030a060002097c0090a02002a090c00909fe002a08cc00909fa002a07ec00909f6002a07ac4f70011039e27a800881cb13b400440e389d20022070c4e700110376271800881b7134c00440d789a20022069c4cd001102ce2658008816311ac00440af88d20022056c383001102ae1bf8008815309e400240a784e20012052c26f0009028e1368004814309ac002408b846e0002044c22b0011021e0b280048103058c002407d82be001203bc15d000901d60ac800480e704e40004071826e0002036c133000101ae098800080d304bc000406781620012032c0ad0009018e054800480c3029c002405f8146001202ec0a10009016e03b8000808b01d4000404180e6000201fc071000100be0358004805b01a4002402980ce0012013c06500090096031800480470184002402180ba001200fc05b000900760028023000d006e0028021000d0066002801f000d005e002801d000d0056002801b000d004e0028019000d004600080150005003e000801300050036000800f0005) (q (ReplayFast.packedGroup 6 0x50409d407984e202d404b807889ab1354533450784e6141a04dc271013601e2292c3f90a4909e613c88d1120900260048a4c89c70024271467589be264216bc2d714b10e1e1c38a668c2f1bd40e68c17182a185c2ee812714ad19ce1838ac506110c1602f8067060919c652d872515de1c8a0b4c27707f2052c0dc814302d116f62c482750eba23642de466f8f5600244e888fb149912262448a6689fb13f40834485890a299a246c48d14cd19b63908a5a8cd71c7c52d46698d662962175c2eb14c1199e00087bc85230a445204665800a1fda279c29309e503be0778a56867f0cfc5314663867a298a330c33b14c5197e3b68a5e8cbb1da452f465b84ea16f2329c89114c1191e4468a608473000411c45a5813e29542d24643911e298231dc279120918d6139813a85db0bb453042f385e62982316c2770ce111b6138807881e703cc52b40eb81d6295a076c0ed14ad03c60788a56805709bc015427b800a09ea13ec27d08d906560ca8a58831f063c52c406f800601ba0c5c18b14b106460c88a588327064c52c422f84e618b2003c007045d18c63588a588c571aac52c46298526291a313c9f314cd18960048a4c8c4727ac53346218ede297a30fc71d14b515d64f88a668a7727b45334487890e299a27cc2710ae9100e3b38a5e87fb002427c434f87fa100c538432d8e8e1d0201ec03d0a76296205dc34f0176307c60b8c15022a295a16acbd517ae03060608a6281770cb452b8bed17e20b545ea80bb17ad187652f8768831b063452c461b94ce289c2b04619818a030c12c46118446013407f460f99321bbc64d4395872a0962306ca570172044c07645fb91a2236453945f9938a17d64ca8b19131916fe2df8b7e892f125c76445f3892e3b1a196c32d181516ce2d98baa8b5716ac5dd45ed94c21f34473888a8bd7296c2c485e88a4f26344c885151036149a2f4ca5b0e921c822f3c45b089629c22f2ca6106a61f3444942c19b6a0b046db45e399d61d3467645e19c0a232470345df804209aa2eec6fd03aa09b4002826a8bb734a415b8d268bb333e46758ced157117266da88571b6d171e4698a728b8b298c19a8a9b067d03a652b80eb153203a22e1c79f0ecd170613383ee8b1f05541f6453f8772163c136445993f627dc539438586762b1c19a43339396154c4c64329918a23045394313870a299a187c24307ee0f1216dc45902de10ba16cc8030a5e20aa165ca430a7d0ade3d18a5e8547195c36c429d88be157214cc26f0a4d03ee17f8df081f31fec4cf88328117296c3928afd0e4101ce039808b04b103de189830f14e1031e6da82cb1b6d002e14c85c101f60a741698c4705460ccc194800b056e0b6416d8c27182a30a45ea8bed01ee2f5460a8ba7018e295a07bcbaf178603e45ea8c1501ee2eda07ccbd1177e2f3c5f28bf901f23032194c32917be2fb45fa433397da0ccc5fc8c0f001630a22e0cc6718e10a666428c830b8231cc14c8c748b830b4c621836106d20d666338c6e85a70d642e0832d181e0b4c1998bfa8b8330941968c091802308c60b8aa518290cb61698bf517d90b561578bda85a70abc1948be0855f0cb42e085c305a60b542df82ae8b8716cc5d645c18b562ef22dfcb7b0aa22df22ddcd35000e34da2dccd71000a35ca2dbcd7f0ffe3602267ce9b13523a7224bc4cf1d8a125c76144cf899e299a2dacee505263b9a19cceed00123bba199c32917ca0ce42d582d917810ca619985b50b660ca22dac5ab177d16ce5d38a5b1752021452b45b19aca09a46b145af8c7e1c722d6c6570f321cfa2d5cbb7013e2ee22cccdaf1b8637146da8db71b522b346d044798cae1e6423c459584da09d4135459394ce27fc4f9458f8f9220ca2c6c8e311be29ca2c5c49713ba12322c3c7490e8e0ee211ec001050208f411c4585932a2c6c4c745838e46296a206ce7b081a39f22bfc8fd0fc915f63fd899f132515ee20582648aef296c500871e880339ec2008e7c8ae7296c10482050e3d15c636e8207036e09b22b7c5690eaa126a2b6c88914c115ae0eb8a70840f1b6410386dc8ad31d643ae83b88acf1e9c32886d88acb3814703831711b629822b1c1d50315158653389eb163e27ca245c48b14cd157e18080a3060d157613383e48ab7244448982648ab31ab452c455786f600dc07645558ef21dfc52b8a59007603b22a9c805100e099229ec3f707f209aa29cc85f10c209b229bca61111e2c44448453391162982298c4950722123a296c8d711ba09b2295c6f714e514960a184988a470fe4290c1430789147e1fc8143078d147652b8003006a09b407980ed151a093a28dc25d07ee14661f78aad07d1133e7618ec5099e280c5304517894227aa28ac91d12360992289cc9f196514462cb873c8a1f297c3b8450d91262982285c38b09cd14263288738894b285c25245078c6a18b2282cead04fa3aba18bce05062e381a281c26d0a031f2444944ff942e288c24d44fd9522040a27dcdd71bd913de4e587fb132113d672082791c8513c64e5899889d73b3c27544ef866a298a276c39b0909131e2638ed889d7131c76b42ef85de2982274ca1f142629ca273c495091913963a3874089c7287c3d28a4c89ab125424444ad866e298a178ca3309590bbe1778abf05e1134e4e5899089a339ec1fd8e7c899f3b0c24e8ec4899b) (ReplayFast.packedGroup 6 0x201e4e282a28fef1bb472a87f10feb398c7398e848fe71f844e1884a8fe31c1434984c70d2e0d6427583688fdf0fcc53847ed8e9209b23f5c65907c91fa66648cde8fcf1f4458987e28fcb269c41647e38a8e272c42347d5905a2c3441747d18a8e272c4224205840a19c23e5c3f3089a0fb22acc7490b361cf20dbc535105a06dc2ac47c18a520a623dec64b0f771d1c39f4503842e083439f41a590560694419438394c20e0c1c085890a051ee621b82da8f6f29843e68a0d0a651ed62c0866a8f671d1c1c0470b94b2000c0ea870a893b284424e8a608f63187c0f885828bdb298450685ec8f5f02f405f82588f5b076c0ec871c8f57193c39f47a9938e18923d2c2a505311e8e1f283010cb2027c3a0479584d222fc180478f9372266c4cb4395892a0e523c6ca59031e2a9c0ca478994c2091418882f28f0f273c151478582e609623c0c7c10fa6199a3bdc0b9068108de4208845046e15c23b8c38f071a09621d3c929074e299a3b7c9cb1319139632784e48edb09b41dc87d910951dae485890d04c91da63e286668ecf165c3a487658e822c0439e4763893a12542ba476192d225ac1364395893a14ea1c9c39307291d7e01a853c8ebb00c405f816d00551d6e13182388a17142c53347598286064a035c06b00d212123abca67097612143aac1db03b209623a9c23f04711cce3ca87750cbd1cc610e865e8e57053c31a4729874a0e8c12c472583162ac40c64723837206f41354721934e161238fc495091d00e652c8039037a064227cc5cb09f10d5e1ab88e714c11c76146828f04b11c6e48a891704c91c5e3ed86668e2b384470983171bf2376c6f2470d94be1de431046a78d4e1882384c3f509560fba383ca5701e62a34076468f8986054c1f245b39cfe16ca346ce5d1cd90dbe7288e2d06dd1a2e7048e1a8d1337846fd46879bc237d2342cdbb1b9d1a0e1958da48d0336446d245bb9b2236aa2dbc5bb0b6d19fe6788d048cfb33c468545dd8aae336a2edccc519b5173e6628ce08a0b14146594343868632422dccc79192116d61a18c8a8b6331e464545a98b521a3c70545a98b521a346fb45a98b521a2c6f145a986d61a246e8436b86be176c6de435f865616e46d3432b8b520cac1af836b1ab116a62d88d928657169c19586871a39169e2d386851a0d169e2ca868319e516562ab868119b9155e2ab867f198d155e282867d196914161b185cf19410d8e1a1836319190d0e1ad834318f50b3e00b801514ae02e42ab42cd859e216442e82cd0b29138637a81cd0bb9133e52f879f0b9a1d9a149c7890526238c4d98a0b148d132651b85a886ef291438642fb948a169a02cc37700b1077e26481de849b138412642af855e301417d85b518390d6e157835b0a0a301a24bc4cf092d1a5634a84968d33133c34c47058d2a1a62381ce791d151c0673b8e8a8ddf39e474446ed9cee3a22374ce571cd11b8e72b8e668dab38942d546d19c06385a364ce011c2d1b1e7018e148d8b380470a46c39bae37ba360cdd91bd91afe6d88dc68d7b36cc6e346bb9b62372235ccdb31b911ade1b68d9c85a3344416846b59a260b42359cce919f91ac66738cfc8d5f33a467f46ad99763342355ccbd19a5002e0058cac8d53002c65542af8d520abc5ee46a997b22fca19ccedd06710da676d833886c33b7477043599db63b8205dc0bb19290bf605d8c92801702ec0058c9685a70bf463e40bb8d520d641b4836101760b4c62246a985fa320234dc2fd18fd0ce676f8338898f3b4426344979d82125a34ccebf092d17ce75e85f28d2f3aec2f944cf9d32133a34ace97099d16fe74a85be8d273a4c2df45b39d2216ca348ce8f0b6516ae71985aa86e338c41b844f59c5e13d471a8e3a89eb13d4723468f9be61a366ef868b9b9a1a266dc85db9b4616e62d88d8e86db35841b643679abe0d9a1b2cd5b06c916de6ab835e8b630dac2db85b91aaa16c46b345b98b7235d22dbc5b71b050b4669282d086bb348c1ae43499a3e0d222ddcd1b06550dae343836b0b7634642ed8d2a8b7716ec69c46879a061a16677868399b21a06661867f996219f664e85cf99120d8e1a18c7686b7306c17d43438b6a173c1b1835b187a30641a145cf98ce31a22dacc030a0b2f645f742dd96da0b721b9cb6b05b90ce61b983390b6a3baa19cc3391de50dce1b985050b6a3ba2282c3391de1133e2828eab099e3a8a282c5051d6916fe2df8ea9099e3a822dfc5051d6516ce2d98ea7099e3a7a2d9c5051d6116ae2d58e351c7d16ae27a8e4a86e30dc471a8e3c86e313d4724436f86de38d471c436f89ea39121b6c36d06de16c46b7436f8b7235f21b6c5b71b150d9e1b3836d0b6235b21b6c5b91af50d9e2db8d8886cb0d941b385b11ad50d9e2dc8d7886cb16dc6c3435f86be0d942d88d6886cb16e46bb435f8b6e3612168c2d106be176c699435f8b7635021aec37106ba176c698435d8b7634fa1a4c36f0692176c69743498b7634f2195c36d0656176c696432b8b7634ea17ec2fd06ce02ec620835e85fb319c63642fb85f60d941ae8349187d0bee6338c6a85bb0cac2d585b305fa0b7417d85be866b298c13785cf04b20a3419a452b918a23042958380827709cc0bb814f0275171e7028e070aca171a2f2c34b0bc919ee53183848cf3269c22345c1896a170233bc273071e))) (q (ReplayFast.packedGroup 6 0x5cc31a43cb82860fe41e544a3948200842af826a82cf059c11884a2949b17246df4251820a13f404880490a79069641981a504a209b2311ca270c45290608680930209018e075806301d927ae64c8c9b039a075413549d9813a0c0203ec18d00fa063a4a2c6590cae0fa2447c111022629c2445c1470c691da6054826a8dc739ac3768705098e39cc74286930d2e13ac4eb46d5822a290230bc27704d916d6531833d159627ca1adc71b0ed10b7612487fd0ccd0b564ec894485a70b0c52b82d5190e0b4c64782dd17da328c6528c99193616c430b835a8a0b0b0c6438a5705ba2fb42da8513139214121b8c9d9111627ac6d786b909f61b1436a86e3111e398c72a83711c4238446fe8de90b3237524a4c9d9111627ac6e28dd51b7e25223fbc9d9111627ac3fb4a4b93b2223a3f8c9d90fe11a564ec86949493222c36a436f93d6222c1b745b393b216ca348c9d90d2113d644584f48d370b0c34d45b7911216da195c2c3111222341958daa86cb22241b2436791120d9a35bc8890d6d0bf616182fc948f0b0c1694343911a0b0c1a140bb858602ea1afc2c3111222341af4683911a0b0c44486828bbb0b0c44685dc8b2b0b0c446859486d72234161888906d6373a522c88d058616d22d3c2c3111a169a521c2c3111a14121b1c2c3111a0d8a520c2c3111a0d6a157c2c3111a0aba2abc2c3111a155c67046ad80161ab2355c00b0d551c164ec8704892f276424b469993b21a622dfc9d90b7d1a4e4ec86928dd327ac3744a3f93d61b8a51ec88b06e116ae4458e270b5528ee4f58e528f9f27ac72a42498f9e092453044bf897e113c11284dd07f928e652b810f006a03ca51bc1530c69107620e89a9132128ae12c82630601288652f84cf0f3e09942e58402943f063401381928b87170c52f4a1184ce0c023eec42d1d19013e08281030132013c12c40f181e22a1407746478fba2282321c647161a190a507c86910d60992191c0b902090bbe53083df05dd0b366da82cd1b6d0c6e18d832314e102160428a5a85030a041428258940b299c51486229407272c0c487e293e7298c1a5833a870b0e14531493b94c2377418b893a93e3223416183630c1e144a19eca6306960cf24a1c9d91cea250c38186990d2627be263869709d6275a05eca6306760cfc05e871c8ffb1fe43fe826493271fec4c949d594c60a0c19bc34d066d1aa64cf899680170b0c35489ef190e27b44ea800a93df0bf400549ed926a31ca4f5ce4d074e393a161cc39187627ac1618a5a93d7051452c49d993963a92446c2dd14ad2226444888d14c1222e4458a5693af3b8c19c49d585a602ea4e8c3e507d203d43f749c98c1e31d24e3c26708a20f924dfc64b0dea1b824bdca67096a142a4bcc97b12f209b2230c46108a626423acc1b90eb102ae0558306936b09a413389b190aa1f8a3c4c9370f1209aa4d5c847040e0ee24d2ca27123227d24d0c25d06220c2a08acc17022a30524cec1c302c609924cac2670615262e027898885c70b8c17480ee931300c4015480b9016298a4c3ca67145215d24c1c9cb0a9e08da4bfc453085d25b652d87470c7a160a11fc23f12cd25a64e5854f1081210e13286451085084e30f82130cd9259e130823892cb00cc01547bb94b615cc3dd49638a7a11f203dc08f00f5257e25486158922123a309c6150c2629ca4a8ca63051217124a7c06d0e39021e1f283ed04ba021c13546e78dce192c16f486d877221b24a4cdd30fef37ac6fe87f690c32184419445588aa2112162c2c504d519a625b848e85af2964373863905ae2b9c334408d811a01ea004ca210011251e373826c928b39d438187f11287134474249419cde3a0249fc14b07f211f23a7cceb0e9e33b249eca5b0e921624288493b9bca37e4706451194b619ac57c866c86e70ee42c38510855f2fb415742dd86e600f416e49399b2a36a2182c0ef01d60c14012826a926f2984041831505dd24d664c81c1193524be70283271c0d24a652c826b0e46245e01a878c922321543f349098986099c1808ad10619210e1528842920b1964481c3e915860fb2480ce5f1cdd23fe04e80fe849729843e78a4f049523f61ac836891ef326437e8c9a91db131425a857491d7330466448e98c961b8410a874091cb192c39f82150dc12386083855f06f5236e49288a08ea333ac3a88cec8a5b38142968e06840308040f88642919b10f413e48cb8e7a082439c4009938e0022464c9a7131d230e28681f30a65229613183e4865b192c19648a18f86199a44ec4ab07ea0fa244dc28b050e0962449c89314b210da44cc8451626211a44bc5451089224e29a89b50fa913de4d384f69123326437a8c9a911f39ac26886ed1ce63a143f8488d9aa209246a9488b9c520d5c71548899aa21f3c6a947ef87ea1fba43fc7cd129521ce1bd80ec90e3195c4e282a303061b823fbc6d10e2a1b5471086e306e21fda437c09f060120be3a2882e90db09b429f87c910c32b9c418450191ae14023d5c7470f55217e3e680f8825b02140754127982e3054093812d04d5216e1318518838f071c13e484384ca18bc117457d8ab615f2417c74b14e51d766fe8e1080f701ec23645719c2238820c4c15b02ae06242b8405180a21d72414c0b114e120461dc826d0fae212a406c2650a9a1b72405c34b09592026315819d0c61) (q (ReplayFast.packedGroup 6 0x2dde2a788f510992dd651e8dac96e7298c1a58b71817219825b7c4df14c5200e400880304c9122e56b848a94d31ca41338a6896bf024c5af46178642235c30b4b6d807a00ec4184b6784d60914040470794ae043c38349d98986276253fca7f07be2d9c1354b6b84ce130c4ec4b69862a024c3394b678a7a09ea5b2c269108d2d8e04e830096c30d2467a8d088d8319f433f83490b6e2af46cb86bd0b321b025afc3270ce52d760308b5696b713d472f4b598a4a2be25abc53d12892be61ef89a1060e024c13546c19baa1b046f486c51bfa2afc7088af90dc52bf60a083c086bb054c33b43498f9e0d22168c7cf0d5e33941688cf90d6e343435f835d09f628f43628dad157e370c3768dd515fa1fc22dbc7cf0b6d2d563e7835c8d6b1f3c35a4b538f9e0b421afc7cf06bd1a0e3e7868286d71f3c1b54b51892a0e2c1e44b4f8aa2211a5a6c267099921ce52b807d10e52d2e5308a010a652d2612c81411691185e30b826a96931dc429e8498968f1e7c36e445588a21152015c0c5009a00aa322c645045e083c3724b4584ce170403b83e48e0f295c01a87069687272c4c647f58f9e333c3578ce305a223ac3fa4b4182aa0fc2030c30b00c20c0259fc4b5098a189a3a8cd951b5e166435c8dd50d8237a43628dfd157e38443768adb0ea21fc2489c54f0db118de489863693af37946ff86d1157e1bb438284c713ae13ac34b86931d0a39cc54a8adb1c221c5459ec5e11be123ae67c85d90bc623aa441ca5b0b0e19c2440c92f0a5a000c29e4535877214fc29a87d483e707cc4418881034924ce4d48933074e0f0236fc5470dbd193632686f10dc12cee4748af111c92ce63cc82650ca21d0259bc54f0f3e081a42ecdb510ba36da59accf7197e176a599c3d31cd50b163d386570e85031e6da8db7018e0b12598c3c1028b051452d4b2f94b6160430f4b2d80ee0fba595c45107e12c8e0aa8a8e963702440824b17843a188258ac7750f2618824ddc99b1376266229ccdb50a7236da3f3c1890fcd2c4632a822e961f127424a8626961b02741804a1b94361d2c39d47cf9a2e087468a40bb8f9e02ec55a8c8e817702ec6534ab59932326c55a8c8696171f6c2a5826486830d041a88b09868a29c215fca5704b21ebc15f425784ae08e2583c26904c22102219c4b7086503a652b8355007603a2582c5cb0b9a0992581c1bf037629c2580ca5b1402144256ac29d08be099c56a83e695fb37a47428dfd1ce62bee7088af995b62a5257acc750b7229646518ca5126a321c2d84af3945e1892567c54f159d2bb627a8ae79c1a383c2f08df10d0d2b464e58998959f1e9c1514ab99d0216fa359c79b08051abe35986af19d633b46718ab919a929262e585cd054928fe060865c8bbf157c2ef4027878a064c0c680270a791ba652486e88b5716ac37443658b5628fa1a4c34906c90bf617e8ca68f9f02ec65446e98f9e1ba21b6c7cf1cc90d9e1b3888906da367a55ec3671b3528f61b38d988f17388c51e46f7862e298429686fb0dee171a10ec78b043a295a3c5ca590f16296a541c55b15a1262e0088ace86b704e41ad423f850e08fa0a3c865150504f609e81468eb31d6452c40b7816e262a323c7f90c8d247e531827f0cc5236e40088da8f2b13143ca47338e66297a27cc58109f1139e48c8a67123e139a3a9c38d04c61d4a2c7c4b70b1d10060268abc83a739ec73e840103a5190e3218a60801323cc004423d871a098c11e45918c6608ba2bcc5910af213e22dcc69b0b712b96048810495c71f344cf882a95c328042ba4adf945215d256ec23904b127f64fe8a6695b7388451e443194ce249c2184ad38a9e1b62568c2650ca218da567c72912cd2b3621e83f30791261e4c38a66846f1e6411b498790ca28044c34ac590ca2b12564c86514cd18de31b822e8dd7246453346df8dd61b7a563ca0b0c512b161528a8394022a0a1cbc39707320962060c0c114ad2b060828a89020d2afe5248a3e957b02dc0b6898895770d8c5218513126a321a51dce0d09eb28ec70e84f4928f1bac4a345718ae228f2558cdb5159a36da345c68b06dd2aae52f8aa98f321882552c54f10892a8e48e898c95431cf454fcaff0e75127624e8a5a953b0fe40a6890281e303c452b41258fde0494095853c953333542f18cdf19e91b5652b8bed0da91fd635b8d0d0d7e0d7427d83670d8a36645248dad147e370c3768dd50e0a37a42638dfd13ae38442758e210d2e28f434987518f9e1fd2052c3e5014a0fb2320c64d139e1b7a1a7c11102260d3c1bd45d999f6176466a8cde8a6312ec29844078e9e1d4413641d3880e29c20e7c1cf03a629c20a2c1450c822962236c09908d92a5e7088e851c4239cc51e8a958f9e398a549c09d060d26b63be89ad0c512a460a98902951f114c1f24a8d88a60fb2545ca61048a0bca080c0ff15320402543c035149d2a0e51489f4950309a418542f394c20bcc54682ec94ff09141354a7794ee297a53ec79b0e7129ee04e830694f3012427e4085810a295a53bc7790cb929d650089f494df289c4fa4a6d80060c841354a6b8092041a534c15107c92996500861e94bb027c04e84788fbf1f7c3334a55934e2662529ca5314bd009601680250321294e3cc870c8eff295c3bc877f14b200d40764a5194b205140c84a4f8ef21dfc0c74147828e) (ReplayFast.packedGroup 6 0x31c604e8223020131be02080ea98db37f427a86d10e2a397c55f8c6b95b62a544a14c6986da39ca56bc5b7184630cc33f43bf878a2b5c1df4c6782860f02526ca4d178131966d48c4698c703042014c618182100a354c9d3121e1fec3544c5f8e460182489c65112250c967028e07063a0c945384c558f16315260fcda10b92307a03ac075120531761a281cf806a073c0c54c5b8252049262cc2a50be9315e56d8c55952a1b8a629c3cf079a0fe43b44c519352265a30bcd0d16a90c9e1938616989f328c5de4b2593222c944c64c4d85021d6a625c6f50d1531262708c9a9317262c12c4c479b7e2f02622ca67140214ea19bc27f066d310e494837b17f131062d88512987f00f401d882a987b37946fc4c3b9c0a381c5e58325063a073a602c099060125ae3fd8c048827104c73e464f8c320e12316c64f12d618f43a3862c88db18642364c398a26332a61bc5f5126626421afcbc106560d7c6e04c358f3e2b4a619c5130bb530c67028e07125e185a30dc61b14cd30be3488c2d8be613aa615cd971b51185e46e86169853176c5c74c279b7e2f046f24c2589d227d2611cc99193627ac13a81a6984337c467188eb1a1a2d5451e8cdf19ea1af46d68d091b860d245dd8d950d86307e6d48948983b37c46f58c0e983739bc6f28e5f183337e451d4c139a120d22608c5131996337a3b4c30b00c21da22b8c6f50ae1303e6fe86d10e2a2afc56d86ed152a39cc742869313dd303612f8238981712a406b830a9813241c35445a798ea29647068ae7125e2f2434289eb0d0210562d385b68187030c04c80fe8827104c20a826a946b28d4603c2690601301648389c30d51300e1c0881104da0ee458987c90cc91b9e3cc86e6978b1244444888f03a202245e2810297ff298c05c89d497fb151c36e49d79bce37e457389d71c192fee52c849111122c0c10c818e97f3024c5604bf7960a09942a5829897eb246452a4b799236191a336c66d0cd608745bc4bdb8f9a267c5ed472b8442040a324c62f0c9208ba2b4c1d90e550f662b483d897e728044d24bef89fa2fbc0804bf1813a04025f7c0f5111d2fae3bc8a5a97d3295c210841f0b892f9e5058a0714e52f9659d838297c7036406a818e83e70d344cf8a0d0bda17942c0880303e52f8658285c28b3f167c27c46838d060dac34282c1858236325efc35114e12f7648c8a2514e92f6e31e894a97b31a0434247df8f861f7a5a7cb4f020508d611d82350a19080652d8589040214425ebc8c70c852f565338a010a752f4e1bd84fc976f154c5db45af94b628342d74bd199d61d34676477b869a1dea52ac7fb14a929b6328822e8fa31f342b647c7990e1f1a0c4c1890fa118de32886368f8f291453647178f8e1c5a37ec6ed152a1bf25e7c5bf13dd2f3655f86ec979724bc1358bc99c0a0c847034ab9933e1fec4cc4a6d8a2627241b748f991f2189237ece731cbe3a147378ab913dd1bd67028e07125e29b429641a78dea1bf4136417f82fe069c36e4bc784ea09b25e2c5510db9093e127820104d91f663ec826c97471a0c3424b79828a064a574c7470cd50dce3d583729577211c574884a9497153436c44a794ce1244253848c93af0c5c6ed488d8d2e13aa444c491092629c202ac55100a91b065d18dcb09a23a342e785db19ea1b0236acb790da91d466e58ba30ea11fd65d189d68f9f372c5d187f48b532e8c1b68a4a86df32bc5bc8aba8587372c5bc8caf0f9e0dbc444888d058616a470d42d19b962e8c16846e397461b8a16acba305a9250e5d189429293372c5d1894886e3372c5d183708a0b2de4657850493e332bc5bc89f08fef2e8c3fb4bc39746292a3f8cba30fe11a166e58684865732bc5bc87cf06551b0e6e586c289f7372c27d434396f20d0a1afcb79195e0d7a341cb79195e1a0a2eecb79195e17722cacb79195e1652522cb791489169e5bc8caf0b4d290e5bc8caf14850d8e5bc8362855f2de41574513995e144a2abccaf16f2155a356ccaf0d59002e657800b1976334a263cba3098d13ae5d184ea9783372c6e94bbf995e32e25deccaf196d2eee6e58dd49773154427e44f1933e243c3fd84f08fb31f643b68ae9108d2ede47a854b108100ce0458032976b299c24884a909192ade24a856f87920f3424643d98ade0f6424d448794ce123455b848696631e7c2a486d88fdb1d1c3f64635828218d2019c66d0ce21274598402b806600aa5d9cb5d0db12b9610f811715c92ec647a89689053186424f43c1878a20a4059c3c101660f121b5ccaf1b962de41af868515620daa4f7cba30d3227ba00fc01f05752ebe2618b228f83153c4e586dc8a8315043e04bad8cfa0d225d5ca5900762e9a30dc9190c352ea64d4898e974f29640a0844103192e964cf890f131d2ac65588da097473b2c2628ecc8d5732bc65c86aa974333942ec4b9f94ce24643134b9d8f3e1dca5cdc7ff0182127a395c1410e552e6653384bb09152df6099854d16f9122e533848b090900b6016826a972f298c1a68b82972b1e7c3104b93952a39ca5c8ca6709761352176c3df05d91e160ba8784971f19fc2db4b8d8a9a211a5c5c7d9108d2e262e28a56970f295c041835501e12e165318663159619825c1ca63170302e43314b7f96f2300408a836296fb154c44c4b7b8daa2de65ea80c117ad2cd66658cdf1669)))) (q (q (ReplayFast.packedGroup 6 0x153c73586d91356196413485c507d20c04140888103ca3634168430594b6297c5318a571952026c11d8aef0b0216243cf87fb14b2274c18289910bea318c4f28a49054a2e743de87310a920a642a08711104600f440f826d0e7a04b404f834b0ce6235c286430598ea291c05d86ab177e32fc66686af14b2296c52f8a6314ae32a404d823b05a62ef46648ba10d6a2a646878b5506ce321c36a85b115de16243cf87fb071612d46f889d31d1a3ae42858ddb0a8612d42858ddb0716121475c85e319aa1e7c54987fb09a2396c6f889d31d1a099c4ca8305060201847038045053e0af46c68513147a176c33e83491b2a3864633875106e2050459983c118a20f122a1cda10b922cdc2a78acf0db226ac32c826907d22204680848885a333ac168423b8716274c11d85f51492170a11dc5430f3e1fec25a8a5b091a142c242849d0c86076c0ec8c67072e153c36c85f5040608ea2a1c79f0ff612d452d859d0a8626442fa8c63054a29242a482991046207c5a589f28a871e7c3fd8a5b091a142c24e8643060a2b3c3d3823a8913386463a8a4701761aac5df8ccd0d5e178c66a8ce319f21ad472d8d0d16aa0d9c35f84fb0d8a2afc5e18a9515b638446fe8de91776370c6d68a3d1b1a0d345b842f595ea2ef211dc5f513222064134822d04760bd4495857f12610c1613389950602102c46b809f11d209b40018543176504de70c867f0b6e365c6d48dbf178237ac6fe86d10e2a2afc56d86ed152a39cc7428693092e131c47e84eb0be61a447408e6f1cbe13d44eb86850d0236341a68b708137295c6548a5f14c60e2c52c89d314b632fc3fd89911352148c09b80850b12160418e8305096a117c0e7851b1c3239ac2e48da1089a08742fa8d0109ae039c746879b0172100c5248eb909ce31e458683cf04c60f0c239809b04b200c40b6812d068a2fea182c9d30ff60c743ba821d0bea340426b80e70f3e133c2e18c610a2a0a9470c879f13a617d42fd86d518ea321c2d88af5177a33244e98991134639ac2de838b14b226a429184b504ce17c4180848903fa124448183f70766314c62e83048bf7153c3d389ab045a2c1209bca5b197e297c5318a5719521fec1c584b514b2274c7468137093a280450583c309123ae459983cf07ee0fe44c88c37135205042fd8c5f0b92386422f8da1063a340425a8a590f3602e427381b103b607dc5278031145517ee63a8d01063a1b5457a8bbd19921dd43fd84d7190e170c2d88e190be312d42de81f706010c763108af70cb9073e4c885f516f22a8c4ac8bf710362aea09bc13714b632fc52f8a6314ae32a43fd8d0109ae039c1c584b514b2274c746879b0daa318431085f51322100c10e87750efa26a42e68a491c32148c28a8eb91cd6073c22f851b1b4217242738b0d04d20f3c55d83c516a221542fe41cf9cd6297c4e985f5149226444cd89a9197e2bd45de8cc90f36295c531838b096a296c63a8c870b6216f42f88a5904ce265418081f703fa13542448903113a190c1d98c53063a073a2f8c7a70a9e2c1436c822d0e6e1cbc39a8969135619bc2f885fa8bfb051459844e798ea291c05d86ab177e33343578b530daa2bd45de8cc9174234345aa83670d7e2a646848349157a36b46e18bbb0d86139c5e08dbf1b5236546c6834d06f615522fdc5fb0cb516f64e985f514923ae41c58a59132226a42918c75148e02ec3558bbf199a1abc5a98ba11a1a2d541b385e3096a3a3466a8a991a120d2455e85bd13a61e9a2decb05045a32b44b48abb166e23ec2f885fd077216f424d4cad84ce2654030829f057a031c6c685130d7a36542ed85990cfe2eec2db86c309ce16ec6234cab9b822f0209bc13702722882654c9d30ff62c92598ca5b0cd6190c2c38b310fd9329e15685c48aab15543104ca3856e1882650c34d017215543cc8620993f0dec5604c9d94ce0a945ea4c97810a03c2649c21f0fdd15ee3f7857a99170e9c1c58bd4982f044c1c58889010130562f18cf496b7298c1a3c3470cc52cc611d8aba866f0cdc53142bd9932326c4f581d106320c7c2f3429f88820d3401d827f0a460af414f496584b20a044b24aa784ba0c2a489c72d0aed20662a78abb191626aa40ac34d00762084412812d0a651e9e3d389128af722241e1411f982e047c60a44f9892e1a4426385f306c213ac19c44e79cb6134460e43c387922a9c1e142d596b60b52243c09d17e21544598440b8b122374321439796f22e640ed84bb0f3e153c20586d9072e153c3cf84f90af2027c64943978af62fdc2738b790f3e153c2058b05166e15ec5fb826f0a82208c40d881f072e1f6424385891929139e1378997072e139c4ab8487157626ac24e8819102a230a64ac49d092a14ca649cc071355319e44d85c496630c04251826904ee0ee44234a93887e124c1a8821b09e50f0632b859d16621452159c1110226319c1bd40d7897602e404e8b0d1526157c15984fd0222044c1bd8143078202bc447888901ae0f0a2b4cb050d6502fe05f8568992300d4646c10f037a01ba2cec59d09f1322e40988171185213e3e4884f106132262e48dbe990b14542fa42fb85f61692641c26502ca1b62640ca0114cd31fe2e48c2098fb265c3c789a3105d15a63d783970ad131ee27a8bcb1c1931e60b5856898ef088c07f407394ce2e643ab81db00e5) (q (ReplayFast.packedGroup 6 0x274c74680e7017e09a41e7825d04c6099c1e18da101ba17243fd89911352148c1e281410f5e04dc159804303ca0adc14f8620817f297c04d8a6714b62f5448c86a91cb60e9c50088ed1d6e295c5318c75148e02ec3558bbf197e33343578df114b2274c05f8c0101720454586830b055e0c0466a8af5013e178c3cc8ce3177a0cb467c8cc90d6a2a646878b5506ce1fec4c889a90a461bd42e48d010c42141410e80d71c3203d214fc09d09fa0874339855105c6102c4d541e59a021e6470c84e680872904251810304d602640218258826f1fec5248abb166e153c40d83b90af21e9207acddb0d81035e38383de817f026c5338a5b17aa249c4928a20813729645318a571952296c1c5809b01ae02fc07a84b509ae11d41e18bf3079e0b4a07aca9308ba113405c84b517e60b4c1e783c30922223c1b940bf81ae296c5008a630136295c05c8ca9071612d452c89d30ff626444d4852301ea2dac586809d04d20f3c12e867309462d441bd840b056e02fc27e40f59952297c52b8a63071629644e980d714b6026c2fa89e501ea1fec4c889a90a4624647358c01055e31d464385b1148e02ec3558bbf197e33343578af5177a33245d086b5022a134472d8df11d1a335454c85e30f32343c4728b550dea0d9c09b83cf04ba099c5a8837b1b42376c65085c90d7e14146c684fb0bb628f4362867d1b5a0d246e18d95177636a46f48dbf1bfa2f047088de506ca37e43768e0d0f162a547398e850d26125c26388fd09d617cc3488e811cde397c70c84f4826f1e642f18cd50bea279450080b9096a296418580610602027c39c873d16ba1d240018017021e09b44f58ca10f92235c2898d8d0bb628f433e83491b2a16646d78bbb0d721b0c09b84950a1a239c3304137896a29642fa8c050bc61fec48c8e6b09a237c47468c370282319c6d085c91a0204da07aca01017212d407384d708ea0f0c1e783f9069e314c58683010f32027c31088cb0e7a0874388877f0e92239c28e40d798ea291c05d86ab177e32fc66686af013630041578af5177a33245d086b514c6295c05c8ca90716296475c80d7089a117407a845f0b92368422e844d01720e2c25a84d71a0234345aa83670d7e0794586809d079e0cac56041e59a02135c22f85c91b42117422680b909a2396c1c584b514b637c47468a991a120d2455e8dad1b862eec36181e509ae117c3fd845d089a02e41c584b514b6274c1e983dd07860c04248809f111e17d44ad895912aa1cec39c8587056e2d3a0f2ce6b05a60f3c1e184950922376c4478de9158237f417b86d11c0a38441b286ed0e0a131c1b0833909d61a5c3498e851ce62a5470c8ada81eb2a4c5da888f06e5035e75c8a630136295c05c8ca914be0e2c25a8a5b14b2274c0f287fb15262ed4246850b093a03d452c8a6314ae32a40f28a93013630041578c75190e16c452f8a4701761aac5df8cbf199a1abc57a8bbd19922e8435a80b909a2396c1c584b514b637c44e98e8d04ce116c4ca80d700c20c0466a8a991a020a7c15e809f0bc61e646878d091b1a144c4748b5506921adc51e8d950bb616646d7867f17761ae42db86c30b7632245e082b11cd638643fb40f581ea02e425a89d307ba2c341858301013e1e6447482b081eb0ebc586809d04d20974339840b090e0adc07a89ab0aa213f45f780af05650ebe65f8c01055e2bd45de8a5b18ea291c05d86ab177e33343578cc917421ad454c8d0f16aa0d9c2f18cd51cd617246d080b909a2396c7468e19070a36346808c20872f256c4aa873886e706d40d9810286570f0c248888e85a7146c22e8aad089a02e4185889d07d2317c4478c53006a011c0378103015a08844e842b1881621c413687c911ae0ac428641e594be298c04d8a5701723004654838b096a32fc52d8a5913a63a3407384d70bea079463a8a4701761aac5df8ccd0d5e30041578af5177a33245d086b51a0234345aa836709ae039c64381151cb60e2c25a8df114b23a34133899501ae018466a8a99053e0af42f18d091b1a0d2451e8d9517da16646d7832b06d62eec35c8c890d862f046f589d71bfa1b4438a83650f162a544a18e5f1c3213d20f2cda10b921fec4c889a90a46079425a83dd12b625545868301013e1e6439c41e59cd60b4c586809d04d20f3c12e867309460f0c5a882b3056e12740f242d398ea291c05d86ab177e333435782af15ea2ef46648ba10d6a34046868b5506ce1afc08a84d11cb6335454c85e31a120d242828abd0bb636b433f8dc30b6e2eec6cb86c31b5232245e08e191839079627e840b017f15444d5409b94be274c04d85f51492170a04dca6303ca295c169838b08ba113404d84b5017e0b4c25a83dd161902fe24281db091a29640d881a106e2216c3ab80bf00621e3410c8661068a22221b8ca59075e0ecc182c193150a0642169ca5f13a61e6c16985f51492100a169c1e508be32a453184b514be295c1c58eb90ff6274c3cd8a5b0b3a38642e48da1197e2964746899118c6073c4d48e6b0a36148c68084e685a325644aa8373157508ee01e87d483cb29645318a571952026c72d8a5f071631d452380bb177e32fc6668a5b0d56274c11d858905a62ef4664830503ca17d44928927144107963cf87fb09a212d46f88e8d1d72142c2428ddb03b607646808e1918ce36841cb85c9166e) (ReplayFast.packedGroup 6 0xca432180850c9a295c30087510ace03c4337835711f1022675c8a59071626a46808c75148e02ec22f8c87191e2dec2d886ab199e332467285d90c2e28f400586af098e112c26b89d301ce0f0c49983cd0282110c70c8a571cb618043a88b47102a13441a583451bb61fbc0e88c990a26173c67a8c131b2a36bc2cc86b90d861b543638abf0dda1c141b08339111a1a4c7428e73152a2b6c7088dff1bca206c5c785db19aa079c0f78006809f201c52f845f13a61fec4c889a9197e296c53187990c42087452c804314ae02e42f18bed0bea112c5618d0109ae0e2c3fb8d8d0bc23a340738751009e11bc24a80891c3211cc6808c75148e02ec22f8c87191e2dec2d886ab199e332467285d90c2e28f400586af098e296408a8c010f8e173c67a8c131b2a36bc35c85990d86188410e844b09ae0e2c0738b330d6a20641a282ad170502260c183bf128a0d5c0a086d9170603bc44d8551007d013e63a8a470176117c6438c8f17da2dec2d886ab199e332467285d90c2e28f452c8a57022a30043e385cf19ea304c6ca85991d722b0c72d80e7078624cc1e68b330282110c70c8815148e02ec6478b7b0b621aac6678cc919ca176430b8a3d00161abc2638daf0d721b0c08a8c0109a20d2c19783451bb608e43f786d50d8e2afc376870506c20ce444686931d0a39cc54a8adb1c2237fc6f2804f03de022466a8c9906bd23f66008dff1c222b6c54a8e731d0a1a4c24b8361067230b43488e811cde397c27a8e0d0d12013c10f808919aa32641b548f98f86143246dca3111f1209e63a8a470176323c5bd85b10d56333c6648ce50bb2185c51e800b0d5e131c6d786b90d86134452c834b068a376c3f786d50d8e2afc376870506c20ce444686931d0a39cc54a8adb1c2237fc6f2881b171e1654411cc9903a2326a40dc5bb0b92311a01fc03f020d20661d98c75148e321c6478b7b0b621aac6648a59022a30043e385cf19ea304c6ca87ef178a32640c58595006a2e3c29e85bb04ea2b946238b3b0a7120565c180ef0082226a0c1c3c3093a11bc2488945111e1b643708551030613f45f2480f8cfe18042b3480793a61fec59247f794be29643fb89d3133e1fec4c847f794c6274c3fd899101ce295c52d80b9069a00ec1c584410a46135c3e787990eae1884087834f043a02045a8849d10291f3e52b80b90f32018c3d4c21d0c411e9651887a88eaf1e642aa4751821a04440878c168e6b2bbc329473198923262397cad70d011ad62688e5b0e2e1ad43638bcc834f32640d38c9a8d6b134475c870506c20ce444686931d0a39cc54a8adb1c2237fc6f284b509aa376a006c00f001a29a2324c91d0c910d9e35a83668e572d4c1b346b78d6a1ada263cb530d6d0d86263836086b3131c1ac46c397761b0a38bcbbb1bd51b565dd8de885fb0bf45df40bb81762efa360cd0f16a91aae6528bbc8d2f002c3e7464f8c9e298a33fc56914bd19f62b48a5e8cdf2f8452f466d98ce298a100c20114c1196e288866c84130824531464d853e297a205c40b14c117f65b88a628bf7270c5fa45f390c61c5a2f8c13116f90c5618a84c3012a099c18642dd8272052416e435b826a0d6a2f6c38902de10dc4bf45bd874e24aa195c32b14c50e661cc8c78871b135c549423f871a08fa09ec39f027916de43488da8a0f243432a85068b43275c49d457f8a2a099454183bf028a2c422bcc0350a93043c0de804700dd150e577850c8a831dfc651407394c6171414580728a3b0d2c2f641378a2a04da27cc54d01631e6440340af815e02c41df44f3911e1cac53844eb90062642207c1110226223c1598889081e0f0a244c88f06450bc62d0879905e1121e0878a7888271e4c32643d392e20a421e7c655075d01ce143807284130d2c3304205841208121d7c5a314f90d2644c855101fd0a1610e865c80570a14015434782da05ac12c432b84fe2e5a015c16d00550b8e2098e7a85a73404609409b94661e6404d42b196e2298a14fc7990805086e1a38a6283cb12741e1419b8fc22eda0c0c827101e264209bc8030fbe0992071c5130b9d02fe54a8e5f1ce639bc7428e810d2613e204dc6570e71010e52f809b14ce1aa452d8bd51232249c49283a7140223b452b8a63017e146c3fd80e3079e098c51080b914b2118402189a906a2086c29183c506f6310c0c080ec8087117423089a90a460f1415981411582010c04982b7033606a41358a870c41038e05f809b14ce296c52f8bd512320e9c50088ed0a36295c5318a590a3204dc52f809b14ce02fc52d8bd51232280447683a70a320fe428d8a5714c629640718a6714b62f5449389250ad1038e16980b906f6038c0708c53006a03b209bc13714ce296c5ea8927124a15a209bc2d3087e0d4410d806118a613cc39180350766062a05fca5f0136299c3548a5b17aa24647358a01074e23b475b8a5714c632fc52c89d31d1a1fec4c889a90a4602fc13483cf04ba098c13383c3078a368409b81410b921ebc1bd8043056e188414f81e4817f297c04d8a670d52296c5ea83a714b2274c52b80bf0ff626444d48523123239ac50088ed1d6e298c65f8df11d1a02e45868301013e1e6419686f50562295c05f8ca6856336842e48d0103ca26846ed8488817f297c04d8a6714b62f5448c8e6b0d520e9c50088ed1d6e295c5318cbf14b2))) (q (q (ReplayFast.packedGroup 6 0xd143f745a794c621ac3ff87fd0eb609cc30c82e0897322c445c88b5116e259c425415b897238340af815b0a590b5663a8a47190e323c5f68b7b0b621aac6648df119aa02ec6678ce311d6002c357861706ce295c6d48c21188e39ac6f28715159e37e456d8c01152a04542d382d493a30d3448f498399aa31d452380bb199e338c475800b0d5e185c1b385c9147a1af42688e5b1be238645318a5914b632fc2f18cc91532304c6ca85990d8606cc623881b1b52077c6d0851308960ab46568823170612ac58449678b0e2a7c231495b93d217d247ecc130fcf332454c46858d0a1f9c52b46858d0a261c52d48199cb61b1c6ff88188df70e0437d83288a17243447e43cd8716125428583cd078525261c58ab690df0a1c4b34819957e256a231c46310311cbe05c8b848d0b2fa402141df99aa077a25cce0d15ce2f24397868487b70f7425c83db10dd1d3e63a8a47191e2dec2d886ab19aa02ec6678ce311d6002c3578a43166a1b041b386bf09f639ac52c8a3d1b5a370c4a486d51b5237f46ca86c9157e2f0c54a8adb1c2224bc5e486f513d61d3c2ee8bac8ce7026433949718efa18821b0c5970e810ce61b083388fcf2fa43f389a913a61fec4c847e794c61f9c52f495b95f62f0a3f3c7fb01721f9c01884ee8fcf2fa402189d305560ab43cc87e714b62434018895b07160ac42b7834b0705256e01883570561256604981069263168c3cd8abb0b0e1cf2495c6ed1bca1fc46ff8a96922f153459c46b587721ad21aec1d906b90c861dc826d0006151c135884706422a02486c79908c523f640a83b91132151c1c083830c860d5c64b48f994b22f2c61d89168adf1274500856e82e3215444c817110610aae5f482aa91b709a43f08b0c904f02142bb48198ab218ea40ac58917ad201e32c8a4a834b230c0d2850c8fef0a34236871c8f670ee43b6854507ad1c9e55e8dac8de7076c03c46f1843a28e235ac547108d118e325874708c518ee1dc88110a8e2262308caf10e8117be25d8a7a8aff1fb433840cb8342063c06580d906e5119e2e78c14839f09942a68799054502d605a81ce88cb1fb43934369842a0e021acc35906d105fe0bf826c88c71d0457887bc87eb2a6460943c18de21bcc539435f855e16c2197cdad063b370c36a42ab93a61fec592429180760d340754239896a12120efca5b197e178c6144031883e00c20eecd8d103507463448aec839f026408341b38e2e303a093cdf118ea291c05d8c8f16f616c43558ccf14b20dbc6658ce50bb2185c55e800b0d5e0d9c6d686b91b861b0c6ca8da9188e1c5c63684b51be231d452c85a10d0a1a045c785951932326c0e68c3b03aa38346fc8de515f2376a048cdff1c210226023853c807f100456e4031807e296c403838b14be274c0218a59006211d41e183fb08ea1fec4c88c371346266c0a287fb12221e6414f862100121dd419481830be22b140e18090806300c424a803f08de127452b8a5b14be1fec1c5804313a626444d1899b024e167c3cd88db063a23d40e787750652190c2c48983036206845d883710111049e52c8807007e1fec4e989911352298c52f8a5714b600c424a8ddb0b9236843fb8d8d1a0231d452380bb001632fc66686af098e1afc27d849108e612745f68b7b0b72178c26b80431d1a039c6008b7f022a0dbc3558ccb19ca17642e7861719ea28f46098dad1b2a370c6d48c47024e00fc2e48da10fee36346808a5b0bc6201c0188cbf14b2295c08a8c7517da30041b78b7b0b722dfc3558ccb0b9e33d46098d951b52311c52380bb199a33942ec8617147a36b46e1838b092a376c00586af098e1afc27d8473008617847468b331c321ad2093c127089a223c52b80b9036a06cc0814127877e05143fd838b0bc2244414f8e190d6a39ac5bc84f90afe070c32187b30cd5042644c81710fa902462bb87490e8e300a044c2690a31016604e8ac08063201c1c58a6314b20f0c1e6844307f62b3475c8a5f14b600fc3fd8e5b0fee363402185e113a617d44c88c371346266c0a080310b3e1e6c2d188db063a23d420187750652060c44c8abb0bde151458587d704061fb43a18a1d03a229ca018ca5707f2135c073834f0212340463a8a470176274c52c8cbf199a2fb45bd85b914ae2dfc35583f907ee049c600836f199633942ec8617147a178c2e78cf5182636542cc80e709ae0d3c05c8b331d1a321c231879908ce1194310805903be087470c882701e21dfc07680410a7a00c40ee809100aa02220e8c58d0c75060e2c3849b140e2874148410994ae02e40da81b3020502260f78108809f1864308403f94b2010c52f880714c6296c5f68a5713a617d42258d0109ae13441c58e5b0fee36342f08e8d01ce178c05c87990c9a188410e8cbf0ff626444d4804f08ea2f7452483c3126639ac1fb83f5028238643a8803f18ea291c05d845f190e323c5bd85b10d56333c6648ce50bb2185c51e800b0d5e131c52c811518021f1c2e78cf5182636546d786b90b321b0c561834b065e0d146ed82390bce1b543638abf0dda23f46f2881b171e176c2ca8cd515ca27aa01fcb8301de0aac01f889a809f297c22f89d30ff626444cd880713521fdc6c68a6314b2010c52d8cbf0f3218843be8775043a193452b80b90bc617d422585e11d1a039c02783c11cd6022424e849511b6) (ReplayFast.packedGroup 6 0x32a155c1e102c6156a0d0ca5b0cbe06c40d08a4e846722d445b893082b702bc22f85c91b42056c52d85e319aa31d452380bb14b232fc6668ce319f2002c358893513a6297c0218a6301722fa41ed8b7b0b72313c6648a990d820d9c35f89491bb613443fd8e191d723a3433d8d8d147a36b41b982ab04663404609437394c6056c057845d017211343a8837289d700ec1a680ec85571e6c3b384eb055623c430488fb09ca0ee455d876518fa254c4ab873885571d9c2d387b3013e18143d58a35090108ce7358dc30daa363427d8da11cb636541198da91be2311c2f08de51031010e52b8a63017202bc5f4844d08ba056c155875108be296452d857b12921fec4e98a5f0716010c2b7850a8b4f13943d9457b82b60aac5318a59071a2fa4057838b0a46296c22e844d0086297c5148bdd0ea202e42bd8a590376086411080070e9a169c3cd85a88af70b3c2bd45a98b461cf22d3c22114b2086405c838b096a040c28d81ad188514e61a28b8489d722dc3f0893082b73adc53389d314b202bc49a8cd518ea291c05d800b14b632fc2f18a01199a1ac46718cf909d6363435b815b08a602ba0adce8d130e132470c80431cd621a422f86a91cb617d426889271a0219f460082af0b72313c664815a89d7297c0578a590882298c11e84eb02d6193a275ca5b14b206843cc862114ae00ec52744c994ce289c5cf446f94ae2fb45bf446393d226321edc9e90be90f3600a8013002e24a21bbcdc30d850c865c785e314b50af66cb85991b521b0c15e81b285ab299c1c584b508850ace52d85dd05650af62e48c468063107c018898700850ace2f18b8e846736342e48d951b861b0c60f415b9b4233546c68c7e824f0a1c60640dd9b4217245ec40af94be1e640578c6114c6295c06e834d123d037606e815b015e114452f8a5b0d0a1e645318403024e134472d85e319aa31d452380bb197e33346718cf91a02185c6438c8f16f616c43558cc91532304c55e8d8d1b2a166400586b106ce36bc35c86c313a617d44ad8eb90c421dd410e84d71c3231845618a5905661e6459d8a57022a134472d8a5b0bc6335463a8a47017632fc6668ce319f2340430b8c87191e2dec2d886ab19922a646098abd1b2a166400586b106ce36bc35c86c30bea08cc1d3895b1d722fb40f08e8d14b212d445c88b701361ce47358651128a099427585bd14420fe40b2899b125a300436e837714861c2c0ef853d1036024c38b830d0fea035c6ed42b388a23a345618df1096a26541808061057a027c289839703be39ac40d81b2824f274c3fd8b24815f1a144e980dd02b6298c26f8a5f17da295c26b8e1901ce29640578e8d1a02321c6c6895b0bea1fec75c8233164a159c72d8c01022a172452d8c75148e323c5bd85b10d5632fc6648a991826178c6d084b9024d02be52d879909be318452b834d0eae00ec3e78621043a0a4404284d70c1a044452d80e713a60e2c3fd8b25132215ec4d488251042049456680af0a460acc5a8849d08de0514002866b0ada1d1c3a48b1d0641056e0ad8a630cf602e452b42cd85061dea0adc15b194e295a0adc7fb14be1e644e9868514b6056c431886708c5056e2e48da11b1a340463a8a47190e323c1ed8a5b16f616c43558cbf19922a6460985e313a6037474682cd1d72296470c82d50b92296c65f86ab19922a646098d951b52311c6f88cd518ea291c05d8ccd19c623ac30b8a3d1b5a370c38b8dfd0e2a002c2f186b1098e1afc36186d11c322b6c2d58a631d1a29644b58a570b520ac41a584f51bb630f40ad42d59cb60f342688ddb18ea291c6438c8f16f616c43558cd50176333c67188eb0c2e2af46d68dc30daa002c35783670d7a1b0c6f88dfd0da22afc6ca82d488c72cec23188b315e222b431d84810e92245a231c4630ab222ac45789ab0e721534328837887b710845c442cf94c60d1433042cd8d0a037452f879913a627a42fa84030182108417040f58992175a06ec0dd0d0a299c52f886910ca37c470c8a631d6e1e644e98c75148e321c6478cd50176002c52c8d0101ea298c3cc8c6114ae0d345c240f58c42159c2208c6114ae2fb410e8c0100760a441a6811516fe290c3fd82cf00c61aac59a8ccb07b61dbc5928ccf19ca17644f186af0d8223941b383a71cb63354291808114b632fc37a82cd05d2178c07a40c7818e09d429c40dd9b1a1a14533886b14be21946f88e1914c63adc3cc89d318ea291c6438c8f19aa02ec0058a590b921d3c06e845115860ab474686a907b61fec72d8c59132213442a689a90db2081c52b85230cb202e45bd86f5113a198c19e85b106a20d146ed86ab0bce333c4118ce30d5e144c4758b350d6e1b0451e86bd09f61b1455f86e3152a2b6c7088dfd0daa16646ca8d011825037652f8a670d0a21ac3a785c91b1a21946f88e191d6e1e644e98c75148e321c6478cd5017629646d085a701ce13c43fd841f18c2316472d8e8d132213e42a684d1135239ac1038a570a462dec37a85b10d5634043108697043a376c5b4870716ce03744c145678a9e159c33f474f93a60e9c56c899316321dba2d3cda10b9236343428a6710d6297c43488651be23adc3cc89d314b2169c27884031cb6295c5f680c109a20b842108e8d132231644d4813309f2148c3a78ddb16e51d3e6438a211802386408a874e8eb7)) (q (ReplayFast.packedGroup 6 0x298a106c20d042d0af615e8a5e89d713ac52b45398a72298a148c29114ad205640a8a60847308e4533497192e2297a14fc29f14bd1f7e43187de90df21945ee43a5874a076451b453b94ce189c590853a8eb31d6452c46118c221cfa303c2b70c0d15be4d9856e80a30a2c02841818302297a0d9c86903650e8e1d1886e8b3f219c2cf433b86a60cea28bc1350292299c512851694d3005c00981ea94cb007400c81ea94ab0e2c2c74a4b903a363251ac03b0e49276642b827c8983130c28d42ab93860aaa257c4c1095e2c0a459c2690fb62762319c633116528c622c8c2494172c5452f494d921e25324a0c09d00411c963928a588b1713142c547c78f8e25020d0c1a114cd281e5ca8a5e8997092426549f99d023adc5e749eb87de2abc1f549d78f4200224cbc28912b51ee61c887b88d67298c05c8b84830f09141e1412594be03043594123824a316c091853c830b061c0c280ea932729841a5807f05d5263e2a689cb0901066e4e1819a9307088408b800692cf0dec108888e905320a44c8495b86962e0a33ac9c30ce92566417876492af37fc3688abf0dda1c1419c888d0d26254e7428e73152a2b6c18b8e108b5f16bc52d494d933e263a4a4cc4f0c1e0bd24a0cc8714b231cc3078c4092632cb41f240f7844e03da496c4b71521248608981048e07137c531467f8cfe09aa346c26b048602022d9c68d0b6500de52b8037021e03b205fcdf10e2a2b6c7358e5b152a39cc38184d1017d0e7e1cf8c1291671de4459491f8dda02fa48bc0850c3d103e135853d081d23ae70784f49173088c1b948b394ca296a456c1550446082a455c5511081020e04180f08eb305bc3ac489d886e2bf242ec10d12b1155e0dc81bd0e4609742ab485987ca0fbc03b87688e37296c5068b2f0e3520a6593898e80cf019402e830680bf019c02f83069033332467288ea8f9f087432e47b384c60c2a3c8c0c1093d1d6621b8758861b130c186406184ce018234fc145043a00f434f818c8aaf1da428c439f96f61a6c6478c4f1996155c60a8a5a873b0e7c1ce87ae8f07098c1ce8bae8ee7098c4ec475794c602e41a68b848e9f3a1434989ee8e6b137c2b041a591ce0d2c0d243318e3a0cc4385c09915810cfe5318b85067e0a3430c46c1821a2fe235dc09718ed0c161828a588c47300408a8a4481bb363406e435386a6295a0f5c9eb0c1e29620f4c1eb03d203fa303c09f0c0e03fa03ec62314cd00b63c6807d00590f7e3fd89c30d750bce1ef82f2895b12b453146bb8fc223d442046a98ee2146234bc53d0fde011c110811b02051a1632c826907c919fe29e825b07dd197e02587688c9f0a9452a413786f204da318cca3020518a63cd87728c1b0d343d7891e8bcf13ec3624503844e0ff210bc2170c22140a2b7c7830add12b63d784ac8b5f16042d744658b1211922eeca010705085652d86390c62085433845d98c7215fa2ebc6550b2116f65338a01034116a656f8a668b4f0554546456f91c615ba2bdcae114cd15be4fc86288a170adc58b44e7994603fa1b4c6710c6220241b444c99cd613444a0417987060e0439a417782f205da25cc7790c41119e25a8b4488c7014c1118bf0889b1e44310440f82962a32203c82914c50f3e53182890b890f262598a70877f12d44e3400d896a00321b9c10d16350cbe0a583f9120502fe6f885a10e2a13d43c580be82ef05dc12c42d180a6215c15d42bd8ef20602155c7fb133e241c4cc4233997e33242338a5a8367248432341a18aea2ca429d41838172088c04e84a28303197457b862081f7368435f86bb1b6a36dc42e8dad10b228f420380af99ea1b02018c7fb015e117c01840e7989a0962021c3a7131900c652b8043083e00c44e989a9132100c60c0804314c6135c4e98a5f14b6107c01880e7015e29640d08df1163a08cc45b88b5117222c4592884b090226444c680b90b0e15444d183a70e7a1cec15b87910f3a196408181010306103c07d894d0f95068602189d3083e2c9452d85e319aa31d452380bb197e33346718cf90302010c5318d010c2e2964057893516f616e46278cc91532304c55e8da10b92002c35883670d7e38644e98a5f0062107c2318eb91d1a12d41c585230342077c28984b90f321dbc6308bed16fe0b44735851b09cd06862688e5b1b5a370c3618a5b1b2e0af46d48b33188e2d441df83c90e2e376c0a2849d1bfa379436887151bf22afc56d8a951286397c27a8e0d1c0e1bd443a8ae8830302bc22f8a570b92274c52f803114ce2c7c2648043083e21ac4348b2509a2396c7358e8d1b4221946f88e191d6e2964057893519aa31d452380bb0016296c65f85e3199a1ac46718cf90366296c2f18cd518ea291c05d8cbf199a338c67c800b0d6217244e9841f164a134472d898d124e3a3452c893503022fdc6008115055e16e46278cc915321b041b386bf17da0dbc2ed8bad157a06820d9cd8d0d6e1afc0d989d3006221a4021841f131a249c33f41b39802045415785b9189e332454c86c1147a36b46e186c30366311c6d48d95175a176c1b78bec83430af468081de8063010c0188a5a80871fec021415b94660f3a021c9d300862fa44d48990819728f4197404394ae274c52f8be9008629640ad8a630ff602bc05c82b10cf60d4c3e6899f132e132c61f82ab01961e6c0d040cb8362) (ReplayFast.packedGroup 6 0x13f202fc09300be2b02340cc4719562ac4340496188b60ff205ec353017a295a3b6c26d0f9219941c088d70ce511b63ff828907720f5c4e785470ed9004614184df085d003e008800f08d90efe1cd83be90c728d452c480d8ca22bfc406462b94b226bc297862a90831de452f480f8182100a402c9b7133626623f3c0b90d811f1e3ff86628f6b38144698e068e9f299c432857a8d7b196461a46b983ae0c6a305ca950e9d08de2a782368c13321c3078b328c0b206430b45b194c60d4c330459784462a62294c3df11560402044c3f707f20dec0818a410111144e3aa8312889311242278a708a0b0e2429144738f8e176a211c52910590eae3b483ee86df1ed452d42c59802295c08a850484c3096c1fb89ea8467181430483aa83ef1ae435e8ab11b5907be25a8af8836332fc40c417d83de07dc07f417b8b9614520bac9cf159d02de52b80b714b205ec0ba81b082f704540bd80b718ea29645f68b7b05ea08cc52f836f13961e6460081b102da05f20facb7b0b6106c65f68b7b05ea08cc05b8a59022a31d41b78c011a02304c0d8817b00e20e2c59c87fb0fce00440fb81f511ea28aa0fac4b70a9e272c4b48b0711b607d20d8c0b704c2300415782f5046606c452b81150a0909864e9817b016e29642118261016e06c452f89d3169d098659c816d14be1e7c0bec80f100a2d420bdc17b05ea2dea0bdca5714c602e452d8a5f016e2dec6808c130fce07dc0ed823314ae0454038838b18ea2964531889b02f6298c0ed84b700e205b4029845f044625843aa810b09ae136c130834f168105ee64385b10a263264448882302f605f43cc828b14c22dac5c185c506a20d1423984db08062ba4282863718022c1443181f285172cbc531423791ea182a05bcb7b05ea08cc16280b71802295c08a8504816f0bd452f823318ea0b1464385b10a26296452d89cb0716298c05b87ff0b2e1ffc14582368b2f0b4c1438236816f297c5a58799169e0b4c201880f0c02172c301814914ae02dc1998805108108de3cc8ad30a9e29a411b88f5096a2d74134825d16a626aa11bc79915a6153c5528969046e161c13482750b2e0dfc5ab4b5382ba308a5a8c403101e2634301822d12d121061168840969f1e64000880f901e100a5a6c4d709b629c25a5ca631696298c5a680b914ad2d3653184df09dd0b1617a82c51a021f9c6094b4b851a0a3c16940278492009a4b0ca631136127a422c7fb10210f7e0298100858b0bd40fb823314b224d42898a5f13960e2c63a8a5717da2dfc52b8a630f3e07640ed84b714b22d2c30085ff0c060f7c0f380b914b6088c0aa81d903b612dc52c87ff11362114420858704d205a416283e903ea0fdc0da837b02150f7e200875500022c1432886e503820f7c134826109010f7e52c803f161a25845a0851908be0f7a5a5c79f080525861d883b706090b164b082c483eb12dc0fa83e4968f0bd45bd4b4586f60d3c12e851885e7007400b82f314c12ce61698b7b05e92cd6531871d0b890b4e59a82d281430284053830a966b1d543f34b33991e313a598cd010c2d2a6654c82d2846708cc6808c12932f265c531488b871e222a597c89b042d2cb600d801d002e12545124b29869e2b02593c9190bf12c864e984530db91cbe3978a628eb70d443ad4b1d843e122258dcb85059e2f7a016c0ed00c600b248bc77f122e03c2006c45f001925de6718cf892e725cc4bb8a728dff36842e48c648df3326464d86f90dfe29ca569c9cb15a513b62768a66950f051439245458a8a2a1a3a1c26d0fda166c3a148cb8f36168c4654b19874e105c5d44ab7956e299a50ac9f7142a15d258ac9c51319222e09f888a9623116429d4b0b893a125429d45af892a12ec2474405893a23b21ffca5b0ef216ba1a7c34f07fe1014447417f966e05fa584c703079e295a57ec14d07d92bee5c785e28e9f39cc377874e9457130c5154af588920fcc4f54af18a4a061c00d808295df09ac28d4aed88a20e6c2e043a1896a0e82276c4b509d907b639f81ed0e712ba61c587ef078d2b860a8847c95bf297c3bc8aaa8fbf246c3ef4add94be1e6c25c4ad994be2fac0c047e794b632fc3f343c582820e3c1e24ab7921e2ada56bca57021a2e1a177ca6106960bba566c28d0f212b0e2ac83b8956f27fc29d4ab38ab220422adc55b15712abe1a58082952f0a3c1468a970e39061e29281868b53127424a85a8955b0a945334a9f8712114c49f851b081e0dec54ec04702052a5e0a8839295270a3c2004a91893a27842464a8790aa0f5a31aca63051213ba1c9c259072618d244bc855112d2a0e1348b4c92c70e244b14953896e0e2c54e48a18ffa22823f8cde51bfe1b4455f86ed12a61fc253ec9191386263253dc2b901fd29e627a8a43862e383251bc2b70805164e533890f0b2528961c5818784d614f40c349cd8cb2055439c450f8f32143a254c9cd0951138e21b85248107295c1bd808304d512a647d84e2879312a41e449f194b2050c0dc83049367299c5078bd48d1f099c34747c796f61f1a4adc9f106de296217ec2fd193202ec5238c7518e62acc64d45d181821742172ca57007a0b920d2c34d034907ce0f98a6082f305e4530439f94860e7a10ac21514b118363068a62836f06dc52c46b582b21ad22bfc57f14b5066e5068bda826304c40cd421792b6))))) (q (q (q (ReplayFast.packedGroup 6 0x6fe4d388288377137c166419394a631d452380bb1a022dec17a80a3199e1cac30b8cbf103104f6357813c82a71fec3b7414f8e5632fc302414d8c2e1caa09ec6050e5503ee157869a81a7333c6658ba0817f055456a40b399aa178c4bb40a38016333c357405f980204541a14057987607240e5832480ab015c381814d14ae298c10283db00aa015c3818a5f10ca279c4f48b1f0e5e1e64059805f14c608141ed805500ae297c4328799017216d46ed8a4116120a0c2e4886b10d2363421b83911b42154c63a8a470176002c60082af05ea333c35789e71c3237c423d8477016e1eb46ca8a5b197e335468084031b52332440c8cdf098e185c16280ab188e03ec51e81df09f6166406e86d51bfa1b4438a8adb0b56028c05f851f0fba128c4e5809f01322a8439c871d0e922034034813c8167034c0598a63051e0a3404f80990e7205cc32c8392829b171452b413d89c20c12059cb3f0172041425180d10165034e05c84bb013a041425180d1016704f43fb40a393d2272c55c406782c6283a02fc05f163e27a459f405f80ce120c02b870300aa219453183db029e08140b7855300be01a452b80b91482171420d83050aae06ec0df872305560284059405f90ca0f6c02a805700ce154c52f8a6300be02e452b405f89061c0c53184ef00be1c7421080990bbe1d6449f80ab0f9d019e02b870300aa298c1ed820514be154c435806704e6283c3fe80a314ae02e429c872f06a2290438183ad029e05bc20d80d301562a7a069c28501a600f40c6814081a70a642a8814112be0e62051c5c514ad019e53183db00ae1c0c19f806706621fdc0688a5680cf015c38185c514ad015e4f487fb1685015602a89e90ff61dba02aca5f056e154c1ed886514c608144f389e9163e1c0c5848403018202ac3c88acd14ae19ec330853916e60d4425a839b00aa297c3818865056e100c055839b096a298c1ed87910ffe0304330867b14ae188410e81f11612154c4f38b1f028a106c210842d0326287c0c6869f01aa037c4278a5b0e321c3c02b87ad074a1fda02bc73f0e7a1eec3d18659013e09a40438ac114062f1a02ac43701460adc52b8621043a100c06081f100ce196414787ff056e035406f80550f5a01e43504055806a00f432c84b500aa027c049873d14b6161c41882490062258a02ac0350cb22b04180855f020e09a42a8805500ae09341258031139618544b140678842295c32c839b096a0a3c1f283ed014a09a41fd83f914b60dec1be80f30cd615cc03387490b0e09ac001876d04b21e140a08a1e814708bc50781650c5e18d410f82230bde2c3425f848f0f5a112416f80a301a605340a983d516360cd40eb808d0c6609f231ac4b50e72027c2af863502de2b04105463593961b62319c02304d518be4e984530db111261cd84b5043e17bc25f848f01a6112453883ed07e5185613a89aa87b70f6c2678a0e87b7170c30a870313960f6a30aca5f0aa6219430a89e90c5d18c610e81808c5f2e6c52b8af7018209cc25a8a630a9e272c3b78645073618d431780c1084213ba317c62f085a1c74318851b127e281c10e892904ea023c1dc8c07108d18c64e587a68c5f0304277461594be02ac2e145d782a219da2a9ca5314b508164f48a59040a1c0c3904409843a18c2102ca5914be08145cd85a514b5081652f855314b227a452d8633081216943bc858910ee0814060867b134e14d22a9ca5913d221ac2a989a715a10c862ca83208b5b36846d48a4c8b4b1de432e4529844614a22c8ca5706ae03ba298c49b14e626f4425448f8f5a19a223ccb7314c102ce38180b3163505ce0b98b3488db0594424445780a61aea21ec9d114c50f4638189508793089c25984db07f90e6652c8b0309e610f4182427f94c609fc5ad41cf839e2982055c0ab12321fec58a41f186a619820f1c1e303e21cf2188c34b01e1082e4f8837a815702ac52b42018b3622f442240ab8156298438180c113e5073e1888a8a829f115c1fe40f591ce0ac452b40ab94b6280405581e1134902ae2fd80c10156295c2e68b85036604cc0e7816514b210dc0b789c314b229743cc86570dca2b040e08be281cb1a2457340ab8156296c07288650366099452b8703018213bc53182730e3a19541e885d7144e08bc0a2862f01ea298c0608b8506a20b3c52c8437013213bc0b789f1060a06f40dd81bf0792157c13582750fce180c23640f58b5a11e40ba87490b4a03d42e840e594b60f445008a6e81571c0c0608a6309de12ec5c287ad14b602741c88615029e09cc49186550b221fdc52c8085086e0804381848f01ca296c500816f10de22b425f80ab0e9a2c0c32d4201939e1e6456782a30aa2041c0688a56829f0e445318703018213bc3d68531050606cc5c2835309760a343ff828f14b6280404e8b0514ae0804111805901a21fdc1cc814f108229620a7ca5b029e04ec10581450e9a160a100c1cf139e195c13881e1040209643c281530725073e4e781ce8403296c5308a590ef21b7c10082d710d91a863c283928c8f0d2c2fe45b38b6630b2319c63314b50e5610e81450d42218a115ca0d0fa108a6115822911421f1453083951139157625a855c886b26a421a88328be737745308689148508c648585f30462191a3b3c79b0ecd14c638185308fcb200c3f2410990aa0422011c023005e) (q (ReplayFast.packedGroup 6 0xe9c214898c865b0e9c20b89a90b090c464d4844685db1e7c3868c7506490b762b0805513e90b5e73584490d3637f418b86c71c222afc56d860a849b112434d42298a16040a0ffce5b01ca1a2427a8e131cbe31aa0fdc5e11be237e20f1c5dd14c1068652c843713e10676229896282ef15d40d084c5153d05260d6847c82730e2c28d40ff9932326c41186b903d5012e0de804b00dd03160598cc1103101c653184070c321c2c44d406d9b2a0eb2034c5510bad01060fd81ff01fd00964e08a2d0c49003e042859080031b54012849514c21f0c02a849d00f61fe4381800101ea230c286800f0e0603d43e1805514b612d43fc839b02722794453824d16be09a43e988b30f2a027c52f89cb0f320cb41dc826d1062000c2a38040801f003c45985b6801f296c52b870308ee127424a8a6101ea01544618c95010a003c0348a5f13961e1428684b50f321ef41dc8553051e1fdc350888b0cb2169404f88a90602158c5b2406994b221841dc82d714bd01060ce853d128a1b6a012c5f3096a0e6c3818001074203140bb8a5b0082279c4f289dd1452294c52c8437004a10dc1cd83f907960b741348c05129e0fa2012c06d00e209a45408c0508161c743c28af900d21b0c012821d0bd2187452b808501820c42038c7f90272052433382dd049a08a438e899314ad01b652d839b14a629644f289e714be1e643fc8139029201c45148a5b096a0e6c13487d30f2a301404f871d065a01b413683c707d101c633382dd049a08a438e899314ad010652f879914b61c3400081770e060e8452f879914b2078c1fb83f905da09d413580710e3a1864020840e85db17cc0f183f914b212d438183a1018a05dc1f28a5b0736297c3cc87bd06b60bb438185f3074205dc06284b50ff20f9452b8479124a199a1e3c0030ed10bb612487c30f7e2274530826d0e3a000c02082ec86b71fe41ad847914ad078e52c89cb0e0617cc1d0817714b6031425a839b14be1e643de87f907ca10dc21781e3077201ec10f826d000a1fe455d839b14be1e643818001135615441e389150f0211e452b43c78a3e0f1c034871d0c320114083837b14ad10be4ef89e113fe0b741e141e383c6296c3a4866b028a295c1e3847906b5103e31086f080e301c403486c3043a18821f2ca5b073609a43ed87d3180a0c0438e809f00da2a841f283e90fda000c62942c58efa1dd427f41778e06171452b40c58e060e841cd8001059a1d5406284ee80f717cc09a81391396193c52c8a5b02de0e6c229893f096a146c0bb8a5902de1c0c2f6839b096a146c0008477040a0b1452b87af14be01ec3cc840f0e46188401a86ac82ef297c3cc8a570c42087449484350e060e840bb8045085d10d6530834b126d10be02a813502720a942db8a750f2905de52b84b5073600040bb83530b6e09a454781510e3a12b20bbc00102ee1f0c1cd8453096a1fe43818135027216dc1348a8f02a21c742f6842f14b210d441b864e8dbf24dc318892885af29643bc82d68dab1c0c52b80b913a916ee6cb85ba8be717cc52b447980aa11e22f9c70303662dcc53040e581ca17ca256ca6309be12b2368c9cf17191b2e2298b4084af095c12c46c394b210dc50f401188760042319c4b500c118261bb804908f5158e2a8854f017223822a9c4750b89123e192860918e90c6e13384c316c50c562dd881b091e3794070430d990e154a070ce6b12ae1a6a04ac31d091e01265588da880430274010402384ce0e2431980950a7a11440118a5f0712130c4e38659017e1e7c56940238092008c1448a6280470aec0118a630172295a014ca59086e158a00fc029003d02565318289012a0c5453384df0f22170a04aca63097e0a2404a838904ce2bd418680e10172295a070cae5093e198c070831a862b297c26180bf0a9e0e244e386590f3e1b644c2831514b6280452b83d10a76018218aca6106291aee39e86cb0e751ad6152876e8d57043c54e453f8ffe2322211c3b9084614fa192c325189e1aac55a81f48d5b08743c6469b9bb6298473587f48cef296c5b085e28cab0874543464594c2091c24a899289d3313c4f682ae88b3116427486268c6b30cc4f6833e8217088c04e80b9021518ce22889ea8c5f26bc43f46158e462a9c2efc72306320c7c58145db89c20b7a2ebc0530db1173e25a8a108b7323141e086fa8b4b1e6439c4599871602022b9ccdf015d10763fd841c80b7016c63742af855e313c3558ab506bd154e07d8c8f0d56182463a835e8a270cd461c860f18e904f6356813c829f0e4c1cc86af029d05361c983990d5e02cc0a64229849208a225cc91714b50d0e07d8342891f371436a44839b8a1c5a23dcdc50d8511266e1871683ef2af40fb43db957a36ba1eaca3d03ed0eb651e8dae85fb0bf466643a585fa333a005c2fd001502ee05d8ccc873302ec66743938176002a1bec95b0b9d0cfe4ad85da866b256c665432596f616e217acb7b0d350abe15785b883e70d2c0f941c9935e0722166cacb091d0b160b78a968557144c5334299965e298a142c4b914bd09360a488a0845708ac530424b941226b210fc1570d6908160b585d683bf169452f41d790021f7a098c1330261072e2898a6681a70d342fe40a39a022dec34d80bb1802017c08a894901461cac30b80d312b6294c63a41c98c7e1d843e68a0d1295) (ReplayFast.packedGroup 6 0xe640598da11d1a37c46808617005629846ee83170072243c3fd876e8073396c2688cbf19920fd40fb872707fe13ec6fe86c51c220d9401c81030ef211fc355808900fd040e53083171be237745f682f514ae017c60084e9073202cc30b8193197e33241fa81f709f61b146d0872707fe37f47088365047a13442f18cd51d1a296463a8935068e11bc32283e50b5a3adc49d8c548073134472d8a57017229843608e8d00721de423f86ab011201fe70c8b5b15b62a543718eb703de191409f4039847a295c03f8017008e12e424e803880573404015856314a6134472d8a0117da0bd452b805f180213a41cc80b30c2e298c05c86c1069a064c08a8da10bc633547468df114b231d40818335013232fc0e783f5067e07dc3938b8f1b2e16b43048da9090637f4364871506ca0bac02a8e191d6e315a175ca0101721b044768c8b0352157c117c1ad045d073e52b86ab021e18ba015ca011a02298c0c98e8d0056295c53180b9069a243c33187ff0edd00ae52984d11cb62fb417a8a5700be300427483990166185c05c86c1022a36842f18cd51be231d419a8cbf0b920fd4015833f0d7e1c9c25a8b8f06ee3adc6cb85ad039d08be49f826a839f386416b402b94b200ac25c825d07ee3014354412d8b922e8a064c775089900e652b8a59088227c45308247047a0d2c17581cf0f12264c07b8039019205044b2410184ba0fdc1f3407d8a9e01f207bc23d14b2295c1a6803b08822eac3d7802c80fb01f45318a570852298448c80b906961f1c58a407d80fa269c3fd86d7132101f607b8a6300fa154452b8c7101720d2c3e38101146e078409641018202027c11789e30c4908be36b898c825b059415286d7131903de07b890f133e161207bce5b00fa298c2a88a5718e204b460080fb18ea0abc1cc855114ae31c405983930d5e296449a846f1872335466f85e3015e0d9c05c84d114c2015475b886b1bb638647358e8d056e165c310840303ee059427d8a0f054a16142b089a901ee36342fa84ad1b2a10bc3fa412d8202027c3fd86d7131a278c312410394b208f40158441068e09643b884b902820c3a07bc21d14b20e541a6803b045e04b4489407f94c229640158441169227c403f82ee80fb03dc48c855114c6295c63880b9144e269403e80ab08ee100c3898607154103de07b87790aa2295c51f8a6308fe040c17987790aa2295c23f8a3f020628044768c8b0a360dec49f89d30cf10bce530834b05e60dec33187ff134e2324204c461074e24fa09fc7ff05020e3c09f893f093226a423042298b5a0cac0ee40f7980203ec63a82af0732295c08a8bed066a2e84237822907261abc52c89350aa23a346f884d1081229846ee831714c631c405c8cd505e6178c66f80af06ce150468083f507ca07dc1ed8609012a1b146fe8e111c320cf456d87ff0b562e9472d8a950dc63adc25a838b09ae03da2a0ca570812298453182f3069602e452c8551067a1ffc288837b01061504081451193e226a458c8461127d0bce530824513421014179440994ae29642a88a01191623b428d8a63017206a442e86bb06f61024494422994c6295c05c8229085227cc530422994ae298c05c855110ba08a43bc847f0d561b545008c8b11da146c135893f13a61fec28846d593e62982114c55114ae298c05c8a59045206a44f98a608453295c53180b90daa295c53180b90aa221745008c8b11da146c35d892906f608a236ac9f314c111fe15b847e81ef02e4366834710b61ecc04483f3044203da0d4c0b91402322c476851b0d9a0d1c42d80890352068c45246cd817202640618c9f035224fa35dc9f1127e274c18844b994b21c8c52b80b9069a00ec2208a5113e2082c25c462f856e155221dca61070218721fdc62f07f60e242d343ff8b920c721cec43b050627541ce897e87cb0f946cb41c9941a1de431f83ff0f6207220d8c39903622cc20b0c4fb095a1b1c55f892a8053298c52b80b905621fec4f984ef06a60d345308ae310be058401e858710721aec2ad841b0b0200a21fec8cb1565065e53183ad08a60e6c25a838d0bda10dc25383b5077a0a34546830502a2065c3d783fd0a722c0a336c00d0cd90d863a483608d7720d441c8b248d730cd45298c74811b023439146ad81a6298a340c45300230e6c00841c98ed60722333c59b0e921aea32ac3b90cc9193e19a8c750ef22aaa25cc4b904d5189636685a48c3b16044338642802305bc00840e381c619da2eec7fb0bb918663408de48c17323c27445f394661eaa2eeca6714f904ee0a0813a87cb0f945c7442f907220fc217431394ce0e6c26f83128baf0a2426f87b8862b0f6c18a42db85120b6a2dbc9c31909158e3fd8ba48aa7311c24141e394c221940f14511934e2642285c32f0cfd140e65f8818885f36dc21743a18962140a1aaca6106aa01fc1d044ad9b2a025223ccc3901c511de055865c817f130c05f44478c9209b221ac53d023a1a5a214c4290c3510be6d08c64885301545f94417896a0e2c246409587b60252203ca67141e16f21f7ca6309be13ba1f2ccbf18650f2e5308ddd0fe10f1e4e18aa2875b299c25a839b09190e865308247092a0baa045c4b50e520fba014ca5b141a022c28886550cd5005652c80350052296401a8017002a004c494872502de26a42c2402982a61e7c01487c086b7))) (q (ReplayFast.packedGroup 6 0x5453387fb14b200bc25d8c710306088c04e88db0172154402683231242211c08888570372299c2f784bb161a0e2c1fc81690ee60f7406d82ab119a2d32066c01514ce00bc52c8a6314ae033425d87fb02da2c34301826912d105b600a8a67005e29645318a570b8603361c5838d0976060c111809d02d20334191402f805e05b44e18678838f0ee45c5826c82db071c63a816d002a00bc52c8935062e37c42e48da11a0233542f18a4707261ac46c684c70d7e0c941cc80b30c2e2dd41bb86c512d6396c75c8cbf19920fd46ca8da9188e120c6fe8e1106ca25ac72d87fb1a02178c7468df11c322b6c54a89431cbe13d42d080dd171e30cc0ca846e839f386427a41c782da29645318a5701722b5c00a8a67048e1254220803b005e25ac10d82950a9216620d6c34d020106a61e68a59125e2f245e58c310e4627c442a878d135208ea0b6c02f02da1fec0ca419387821bda0b6cdf11bb631d452383251a0205341cc80b30c2e05b46c683d509f636845ba85c9063a37f4364802f12d6396c52c893508de30e41fa8d951b52311c38a83651bca178c66a80151d723a3470c81ff01ba2e3c65f8c3282db1fec6ed816d032600bc0cac3c70ede246c33741939c32396c6f88c75148e0c941cc80b31a02185c0a68a57197e33241fa81f709f605246fe86c9157e2964220803b14c60d3449a80150bc6335475c8e8d08de02e46198b8f1b2e08a43cc8de50e2a073c3108df915b6087454a87251286050c63d8e5e82db25ac017415f9c0a381c46b89f114a2293c5e580030afd04ae3bc815902be1762017c02f14a504a62208ad7030d016e15b86ab04d500be63a8a47064a0e640598cd50bc60e4c358801514ce12d46d08eb91d1a37c40178d8d0b921adc35f805b1cb60e2c268812909aa02dc0d887271b2a0ddc6d48c471c320b5a094cda119aa178c63a8a4707261ac41928399016600bc6c686b70b921afc6ed84fb00b6134472d80151d723a34680861716ea0c7470c869b188e36a46ca80f787ea32fc664405b8ff6272c592402f94c6295c05c801514ce296425a834d007604e41c58441047a05b43cd86310aaa018c07b8725068e050c02d826b09160b54095802f0252136c1d983bb1112071c018835482db08f452c844114ae0d3405c87e7039e09ac4f8893f068e06b436641499b421c9c1ff407980c214f200ac07906360052080cb8114c501e63fd807912322c5203ec0b9193d01e603e82bd00f2005426181010026006457c4101802a1fec5d2810114b201f452b863100f2298c1a584c3019e05b40b5814913a60d6c20e852504d600d415f82631619052652c87fb14ae01f431880150202033c0b5816d00f2298c1a584c302aa05241d388a507da1d7c15f41498ff61dba080c4c302aa040426089d3074e17d2067c511125101f603c801509860554111807d16d2033c06081de819f25043fd853d134e1c8423083a707d901f600a80790986295c531834b18e202e40c187c700fa0e9c3b7407d8a2206b449f407980f20af403c8a5714c6005426181830ff6269c204872080f3298403c8015013a130c03e830104d21e6c500803f0c42100c16e86030ff60b1442440cd898605543e584c106f6259c22e893e80f3298c00a809d04462964261815514ae31c419180b90112013425181b9028605a406681e7013a081403c8a2a819b033c0668725032a0cb40a441918172088c044809d0646296426181551916017c26087cb08fa082c64f845d087e05a41088488827f0e3c570401594a6005448c85f881170e2c2e0402b84ce301405c805308be00341e487290116226c4988c0b0ed20aec35582c7059208845a68340802b00540a98927124a288200ac02b14ae04fc53180151bba29640c88eb7022a0c5c2688c75148e2fb419283990166340430b814d126a178c66a8e8d1be23004237801f0c9e13141fa859303ee0f9472d84fb012a1b146fe8e1106ca1b8c54a8e1915b500560c9803f0029064e5008b6914b2014c133845f003e2cfc10b83a7054224fc6488a7e8323014c133845f001a0e2c25a8467180a2da433f8035191a0a84200875304b104fe52b813f005629845318ddb032200fc00a41918056295c05c81151d6e28042688c75148e2fb419283990166340430b814d08be3a346f88c010c9e0fd40fb84fb1c3210f46c684ad1bfa1b2400f84c5167e164c1d38e5b127e2afc3718a950f321ef42b8403f924e24942b4401594b20144500826708be2cfc56a8c0500c2052c0a8889b0d521dc433f803f076e18c400a401f80a602e442e8a5900a2099c22f8ad5180a052c0a8889b0d521dc433f801f007e0edc04485570762068c0c8413f80562964531826708be00341c584b508ce170403085570ed2197c52c8035096a0e34028826708be30141e48c8d11360b1c4c587ef07620edc10c818a805700ac4e189190ff62632081c13904d500ae0158153124e2494510407f90d6167202fc0b90d8228044768c8b0352146c023822e8057294c01585c91b42178c66a8bed05ea0e4c3588a5700be300427483990166363435b86bf1a02185c5ba837700fe134472d81151cd63a346f88c75066a0fd46ca8da9188e120c6fe86c90e2a0d9470c891f01ba2e3c65f833e80ff1fec4a640399b2e36a4526402b94ae298c05c819317da0bd402f8c0109d2) (q (ReplayFast.packedGroup 6 0x21ac5c28b3f000a0d5c15281b705b21fb443d8b00803f298c00384370712005452b80b9134e1fec5c283570055005600a800714b2295c00f816f0159007e531801f14c2295c00a802e808f09ac12e83aa803f007c0088047007e1e6c3e68a0105ba288c50b80c9157225c427f89b90b1a03e200fcd010bc6335463a8a4707261ac46c684c70022011c17683990166185c1ea801514ae280401f87fb167e0b743cd804d1cd6001c52c816f1be2396c1c484d1086e146c16d8e191b4217245ba8377003e001c1c4801514b210dc16d8011008e295c0b7804d140201fc01f8b3f0a3617b43fd82dd026a1e6c03d8265019218c4201897104e613fc067871d011e1804301804a803f3adc5ea8125019218c44b884ff0352007c3628ddb157e0c746fe8e1115b61bf427a8e0d1bf2379437f8d9507ea32fc664404b8f2a2122023c01109e2001c2e48d010bc6335463a8a4707261ac46c684c718020abc1cc80b30c2e0f5452b8011009a005450080611b422dd41bb80b90d8204547358df11cb613440258a59086e05bc0d0838901721b0422984b5071a0f245778b450c2a011c05a830502822cd2025ceb7017a055c70c802f0d8a376c5f68abf063a1ae46fe83f51c22365456d86ff1bca012a030c0b905120b8200aca63002a001c52b8283035900b63068151053900560038a6314ae0054530834b0e5d0056008801500fe28040038a6309b2137470c8d0118ea291c176814d073202cc30b8d8d07aa1e6c3818eb7009a39ac52c816f14ae37c420c8425007e04d439a8bd5167e285c511851b024a13440d080c90c6225c447c892900c236842e487fb09fe2dd41bb86c5003e376c18e8dfd1c222b6c01685ab07ea365437f8de51bf2383427a86fd1cb6217c2ad89b90b1900b665f8cc8803f29641a5887d10f22db40164015800e295c00a8a63050606b200acd0118ea291c60082af029a0e6405986171b1a0f5452b8a630172001c565833d1bb613ec0088a61140217243608e19022a1c0c75b804d1cd637c426880150ff628042298267003e0b4459f88ed1302249c14f80670fa900566d08b75063a37f436480bd170a0d5c0648bed066a0fd46ca86ff002a379456d8df902ae16ac70684f50dfa396c2c9824b09fe217a0abc7fb14b205bc0d08e0703521bd443a821d042502f652c816f03420e24476817715de0adc58b83cc815b0e74531404d815a0134530802f14ad02b60268a6114ae001c5318acb06960402026c011085100ce0558a76802300440198a57000e298c05c89d4802300cc0088a61005e295a008c00700660eb4008849d0ef217ac09580f50ff6269c29a4033800e299c26f8a62805704ac3bc853502ae05742c487490afe00cc35184ca8023299c0038a590056114c0088a6280572964026802b000e17b453180a994ce1eb45cc402f94c602e44f9402b94ce001c52c816f009a02a43fd839b096a114c52b897b086e29840178a63075a00ac0cb8029077a0ed43b389c3060a070431683b910be211c05e8269015900ae6c68a67009a001c52c816f015213b405b8d9518ea291c2f1832503620f6c37f80151a020e4c66a86b1098e36842e486bf12f6376c27d817b14c2386456d85ab1be237946fc839b096a10dc26887fb1d72295c72d8a950dde057c533804d000e02a4017839b094e0eb4531879b14ae1d9c52c816f138617b4146828f071a1fec1cd84b508a61cbc1d0802b068a2c0c1b8854f07e209a44da823309ca071a0afce6b0a3639cc74289ef0b7e132472f84f51c1a24bc0d48723150a057a056c15107e100be026800714ce0e6c52b8a63094e00ba054c04d000e254452b404d800e299c26f8a628097306437e40458d820c64054831f0bbe09f4279402f94b20e3421b80b909be05bc39785c5059e10841e48b03060a05045f18330805705441f083e3180a0962003ca53000e2dac01740159be2064a003c01514ce05ac25a802f04ce117c015879b0716022c56a832f0e1219645318995009a0c043b4809f0e821d340228a59037a0fcc26d8a57024600d402580ad14e208641e681a3000d011611c80450cda295a0c9c715009237f20bdcdf10d921b146fe83171bb612b20b6c3630c6901262248049090504d609981350cf9006600d80190026295c05c8aae82d700ac2fc85c3099e05ea093c45f086a022a04ac5650f6a064a026ca6709ae124c20b402b8056270c63a8a4718020abc680814d073202cc30b85e319aa296449a80151d723a346f8846f18720fd40fb804d14c2377418b83e50ff613ec04a86c51bfa38440938a57065600ba093cc091cb60d9465f8c33171e077449d878b152a250c0e78e5e809b005453384b5005e29640158a5714c6014c05c87fb138603244c6899106220e9c4d1899b009a05ac3cc8657035618841ef80c3013e0d1c14585a50eca286c12f8127145e1c4c41787110b1a0c2c12488d30ad9013652b802f00a627c4470809f0f320e5a015c02f14b200545338a5714c612d4028802a805f01343fd89a71052013400a8195005e1de40c08a6714ae1c841d389a70ff611842c7809d0cba03040b68a62832b013456c802f009a0054027c155134e1fec53384bb0e4211841d388a5090a0aac53181d9009d05b626d84d71651036e4e58b24809f027402740cd95f60372026c0cd14c61fec0ca89c314ae) (ReplayFast.packedGroup 6 0x1ac40068d01098e00ac05283990166185c1ea8da116ea0ddc0038125022a31d452c805b07ea365437f80490ff6137c746813f171e03746f380e11d72219402f87990f52033a038c2c70af1016e5f683348057298c14282b7134e0e2c05c87fb08c21b0425a893f0d56040a006ca6301720034167845300550036531805b14b20e3405c808f015a1714143800d0d82049c038408f997e335460080fb0726178c35880451b1a016c63a82af073202cc35b85c91b421afc0178ddb09f600a474684d11cd6045400381250bc2386472d8cc900f6023c00f8d950d8e1bfc55f8de50dda2fb42378dff0c6a384456d8a951ce63a143498497067230b434884c91cbe13d407280dd1a022e3a02dc9a70ef20e2c53180b90ff6118402d408188be142a015ca6307420e2c05c82b10d8213bc25a83510d2e00aa02dc6c1096a24fc23f86ab15dd0116003812514c600a402d8a590882050426d81ad052e0a54018857901721b041c6838b0a46020429e826b0922097413d85df05f2011413e8a8909110506531834d056104fe0b68bec80b71fec531805b037606fa02dc9a707161fec2308a6301721b0425a893f050a04e402d413586961fec00c81348277225c1fe4135965a0e2c24a86310e0e020c578853d029605a44d4874d08c20dfc1f6412594c604d426f812500520e2c5308495069602e43cc89cb0c420c4410e870715e104d65318a6106960ac2092ca6314b2049426f846a824b2984531834b0561042652c87790c721d1c2c140f98686313a068c7790301032e3bc8180818713ec36340b58552198a014c0290ff6036a052cc750649025e58286288053298c014800709be2ada044c8971021019e3d6871e809723d42404029800e2adc1cd85c500ce02d453182230172001c144804b00521f84044871d012e1bcc05289c30901029647a86b301a20412025ca63051a02d40338a930172114c0aa84b70b1e029402587ff0196298c061899f016a1de431f81090a5e220c3ea40c380ce030c531406780ce2adc00340678722032c03380cb016a03e2033ca590c7e1de431589af00cd03e652c89af0ef218fc4048453086609a45068a550f9a001c3d8821506d203e44bc865482131eb431f8a0d096e0e1c38d83fa81f320243d8821504d9032e531864714c1030e0038681156d02d65318007016a137c55b40b5879e001c06180b514ce28a43a740b5800e298c06180b50052032c3f080b9120e1a043fd899f138604244238b7301f2231c2c4833b045503e63b0819b0771032e00380b50186298c52c87790c7e141c118862b04ca0de42c0851d056102d600380c3005e02d4463858901ea08aa05aca630196001c0618a0d0f9a05bc4cf80b501f21df409288510eea0ee431e81351296243c0cb4135841a1e744b941258d021fec41980b9067503e60618a0d01f2030c506896c81f317ac53180c301961f3434087fb133e0ee407a8832816b001c53180cb0d0200a44cf87fb01861f3450687790c7e0ea405a80f9018604aa07cc53508720ee41c0826d162623cc44c866504aa25d4064858c8197298c05c80cb0ffe0fba065c0c30196001c0148a59052626bc3e6863f0ef228341d480b501f214d421c83b9070209b446f8b1311e622643328255105e19c207cc0c302562962065c1bb14c5030e0178a60817b28cc2f98ac2816b057423240ad8962089c4b0408f9a020fd2046ca1d0ab102260ec813a80ff1fec3c78b1080131e74004407b99aa178c2b9407994ce0e2c6c68079016e08e203cc5c91b422dd41bb8e6b09a2396c75c8d950dfe01241e585e102c225ec6ed404d94c60a3424f4015934e24f429a401182aa114c26180a50b4e29643c180b90bda0a3c0254007800e295c00a801114c6130c1c485a7017200cc05f8b2304d21fec2e1860312d1012e1c48a5902de05543aa86690d4202341b8403384460222008c0330bf60042019c033000e00540258a5700f201345314079800e295c52c816f03420054261818314c501365308a5902de06841a586de80970e24261825d07ee1b2a019c00714ae29640b781a1086e0e2400a8155002228040258011000e295c52c816f071200540aa84c30e0600cc31883cd009a099c03c8b2a809717b448c87ff05ba257403d8a6305b60a34147804d0eaa1a8405580550b5e09c4025407b802a130c52b818314c5019e40481c880c3002c3578cbf05f901362548a010ff6270c48c8b9f1426060440287750efa163422c849b11e20f5c2a2854b080e19243ec861304f1012e500891905ba284c39981b30952060420188050efa28c42c6849b11e20f5c55d85450a9617dc11a826504f2111a019c223013a298c05c8921020a29640b781a10e5e060c1a880d901aa12bc3c64015802a298a00fcd8d1b4217240654015800e00545308a5706961cba00ac015057a007a015c351127e04fc5a28330803f007c0038a5717fe298c0158a5701721b0400f8015000e0044500877908a617ec23f86ab011205dc54f819d027e21ac5c282e1095612f459f871d03e20a941a883310836249c061852f111e1f940cc89d88057001c52b80b90d8200540088779096a00cc23f8a9e803f007c0038a5714c60a0c0d6401f802a0af45318015134e295c05c86c1003e001c1c480110e060054500877908a617ec23f87fb127e1aac0bb8a9f04d6)))) (q (q (ReplayFast.packedGroup 6 0x40e0038a5e820300345b040e181c20c9207cce8d0d2503562df807101a903de3ce87a481cb02e424340e193da2cca06cc05f0671035602f835881a70abc4f680f881a301ec1ac40cf89a202d2056ce5f0159032e6d085c90d7d02fe1b68e74816b2a5437740ad952a39d2054cdff1c25025e6fe86c8811f37f4709400b80161ac2040c3930d5d01fe00586ae80fb3adc382407b9d6e223203cceb90e0901c675c869880bf3ae4446405b918216e202cc39b0599014e2878a5e80a306b4531404985da297a020c61d14c100fe3ce8af2805b105c533402b886e0c42014c12b14b500361be8009864a0cd2003c009001a299c003874f000e28a2004c009001a299c0148a490b8500a6014802b006a1fec00481bd0ede05bc21b8a4f030100ae004800d14ce00ac52485c28057002415e802914c21fec531834b000e2c2c3b7816f03421e22014c00901a22962004c00d000e299c0048a6310de29841a587fb0e5e29f2008c28104ad0026008800d000e261c530800914c602e424384571172014c0208081071e0a62004c00d14c6001c4c38a6106961cbc003800d130e00b45318a61002200a400483a713960c44292802a8013299c3fd8007001214ec50289fb13ee03242fa807f09361b5c47788b5109100b60068a63000e261c530834b0e5e00345338007130e00fc5314011801a299c0038a2900221e6c2d1873d005a2e7c48c851702b61c4c04b402d800e00340088a671452168c3cd873d0e9a0af452c8169005a0ebc32c898714c2298c00c8a630172014422f8a6106962e0c05a82a10af209ac29e824507d60e9c3b88b0b132500b600680110ff6001c5338a290f3623d41d786cf02750046008800d000e298c4c38a610696177435940118052134453180b9022a3004003800d130e29841a58ddd1d6e386472d89370e5e0404746801104fe363401680530172001c3bc853f08fe139c1d386ab009100b663a8cbf00b100462e48da114c6001c006898714c20d2c3978e8d005213447358c0101f604546ee85e319aa3adc70c8e5b1a02294c0168c750732053402d80b30d7e01ec1fa84fb0292255c0088de480b3178c66a80fb07261ac4157839910321adc664807b07aa13ec680813f07ea2e3c6ca831480930bfc040403f94c21fec05c834b000e29643bc89a703be232423f8461074e249c355893f0f120bbc24e85a9010a042445a88b1094217a41dc846c805b294c05240118dfe365c5c78cbf027d00365318125001a004401684df007e001c2cf80cb14b201443fd88f513861f842db85cd0a96149c426402d80220494003886f005a12ec24581db03b22cd40168011000e0494006886f00e600fe003859f0262270c6424011805a02fc5318049001a00443fd84db000e2ec41348a6314b20e341c584b70866146409181b5021500462e4804918ea291c531802d005232fc05d838b00223a3468080bf1b42003400381251c3200fc0528503029e2cc435f86ad00f101260068ad8805b001c092800d005a1e6c0ad81d7160a100a022c77d13462b1a016ca63017212d41c58007001a168c3cd802d053a19644e683610c2222fc3a387fb0772013a016ca6300920bd4680800d05da05340168d8d073202cc30b83d50052001c092803f01ee36541ed86091d72137c74684d11c32396c02c8a63001a011400385a30f3600a409a40598dfe1724126404f93962dda024c4b514c60e2c022838d000e00342d1879b0ff6013c22f8267053a08242d8808b0e1219644e68611116e162c3a3874d0706000c04083c90091013e3cd800711ea272c5d888bf027500fe01f814680930b3c58187ef0432260a016ca63001a01141c6838b096a012400384db047a02e4016834d0f3606b43ff8bb10aaa09a41a785188093298c05c8384808b003456e8a58806724f4436402591e61e84012402b813a130403e400d801a118c019800d14c6137c01587fb000e04943f089c3044602e402480590716298c022834b005600cc26f80491352270c05c804e80b3027429483491162227c40b88130a86194a027c029092a1fec0038b2d0a3e2bc41bd85790efe188442b86d3113101263fd8828806700340158a63024a001c43780b9006600340248a6301720ac4638805901b203540d7819f0f19012601587fb037d011652c89a714c600ac3fd8675000e0494437800d017200cc0158a590ff606fa019ca63015213ba015c00d0446298c05c838b096e00ac2438373010100ae531800d071612dc0aa87cb00560e3401984db00bd00ce0068a63000e0114092803310ca0642022c00d005600a40228d8d14c634042e48da10716300407d8393000e38640248cbf1d1a02ec35784c70d7e01c41c5800d14c600ac024804e80e331d403c82af0c09017e05c809d0982016464f896702d100ce3fd838b0172269c23080330b1d012654985ed051a072a022c0d314c500ae006838b14b2269c3fd84610b1e298c05c8032801b00ac022800714c600342eb87e113861fec178809b0f320a7c64288bd017a05944264045800e00344e187fb013624344888200805700340228a59134e04940038a3314c61fec33a80f50256199c29a400d94c602e400684d709b600ac52c804908be1b04045853d00e21a5a024ccbf005212d409c8a6301721b042688e5b1c3217240228d8d19aa300407d83930bc6) (q (ReplayFast.packedGroup 6 0x127a023c7fb14be011c06087990805011e278804714c2295c4f28a630ede0d2c38185fc808f279452b804714c61dbc1a587030bf9011e4f2815314be1e6431080470efa296a023ca5f008e1dd452d404793ca13fc115897d14c628a410d89dd13ca1c0c1108437093e0a3410e8a2714ae27541118a5f0f3200041c589e7098a19841a982271062213c124852317d2296c08180470c9a297c3cc8a270716086c4ee89e51452021438c858114da09940b2840f108e09a41064047845215442a3854f031621743f68099008e15dc3c281450d8508ae4e589988453211c34286d8844f207c2998a5f0f32100c4ce8a6d0e32296a111ca5f0f3215bc55586a70eee1a9427f87d4844329645298a5a8437279452b83d1139617d2003c00714bd017e5c9805e80cf0e4453184df00ce202a10cca59006a07543c641e98172044e38381118a4a125410b40a788960ae448184fd03d2116c08981110ea2223c44480a6842f00645124049861a012460041bf837e073a038ca1907a5017e038890100bd0856038805f8332017a109cb210fd5052e56d808f8296023a108c76f124a28820ddca5f0f3e100c33785cb037506e62f381b880f3030c0488abf15b61bb45c98079032e017e02f833883b30d7c069893903b1083e52f8007190e188c08a8c011a0232fc069408f9272023a106cb3f10b107ee0da82c1184d03b6021802b03f503ae07580ed05d20b9c09183c28253179c18e8128801f29841c0826d0c8600141bd800e84171404530420985520ab41f54095933602520f9c63703e5078e29686f717f9068e53081e30a5a37c404781a2840b09dc10388e90aa2027c470414d936209b204ac14d15fe0252100c9cb12320a94403847c812b053404a864b0dba151c29641fb8a4a2da45ac840516cd05464e58151040d03462f380d08113205404440bd87f22bf204dca61139e195c51987e10136184405e8141043e1d143a584cd0e86300c47788f3115e25bc5f3858d070507765308055140220541dc88990a8e0cec0f141c794c21624463856c831715442a788e0819b033459e8a3a828709b40e380050aa22f4a066c8eb0d0e0332045c38b0116157429e865900d101d60a183f900ea062a063c1151802321c0ee8b61095a05ec55f80c703dd04a655f875d03f503a6074870705d204a20ffcabf03f72b6c0f7ce6b09a201ea0dbc31d036d06c614d824310e500360068b6082370e2c28f852304923252054cdf91cb605ec0548abf0361003608a800c811f37c46ed811b011d079e41e878683cb3814703852d11ae083c2bf40c795b61d74047892f179237e40f582b3036901de7358df11b1a14b451d8c6901aa1a2c34380dd17b20efc5768077018d06de0d68c27027606da0efc10f021a061a046c731011a1be20a3c127190e29140a341dd98020c346438623028f051c4e48c1083b7045423941578ca6055c321406990ba01a452041d98b92309a0e7c09103f602a201bc0370d1904ae6fc812a83971d74047892f179237e40f581ca8257321c63a812b14b1072e6138415185504ae51d88eb1c0a381c497868711ba1cc4095407f85fa01fa0e4c3a500fd070607083a4833b06741d241bf864200e20dec4790ced067e56d819e81f3240456d8c69157e03e208bc53d0fde045c1284081997e02020ddc91b066506e63ae81b6833f16ac0cf40d1957e03420d1cdf915b628ec0d141b7957e2b6c03d415b82b6299a0dac5bb0c3106c656d80ce82db05b459e818080f72e4c05a807a819f02b4067807903620ce20d9c6f911b2069a01ccda1007101f672d81b280f701f40cb807a81a31d743768adb00fa2e4c0cb80d0836702b4067807906b206c602f84d1032d06be4e58b36835724e46238c1a827f2b6c09f81a39726240407cce810e0203e40d540d98aa6309c0d1813b01b106b618b816c835706440c183388353060c0c8835883333a040cc41a3862e030a0d0ccbf1031036655f8adb01b1067e634870100f20ce402f819709a103665c980b500e2065c06c40e185ea0384093419d861a03ec305419b9d0e125a07cce8701f1066674385be80e33a1403841979d0a03e20cace611cdd064e6cb83da83233a3461740799d1a01e203ece8d00f9060e7468694812f0ddc04b418188f6025a0bdc4fb012d05de1bb86c482df0ddc363416d88f61b1a004c009174105566238de682571a0c09540e3916a0552069c0d301c50046120801082d718d423940c98192297a01fc9c1007d034e069851281970d9c0654169827a032a06ace6b1cc239bc74384c901a9029e053844482c3326464d88230ad5057e50a8a6682bb0514499415b90d63112069c0d3024d03de47980f682af09240f240158ff600520aac8ff116222aa0a8c54d1085053e2338046829b02542e387970dc1052e6f883170eb9047e6008a69023d051e0048cde82031e643de40e381c6183c5e88c75020105062cd8749154104fe3448a7882770c5c048411d8ffe127a08dcdf90b92309a05dce7b1cfa1034171841102360472040c0bb010104e628a85f8826b21945b541318f421e4c2e3411d823a29c2034c2b700d1036e3fd80da807300e46f2411f823e0c82092ce85024904b66008320817f398405f412b9b4204b2093c2f5091d049605a89f88217376c00f408991ea0222084cc01022a003203dc07b0671) (ReplayFast.packedGroup 6 0xce40c88e81120228ec6fc8df1102a003a036c0dd00da0d2c0f4813b035a077c10e8abf01e204fc0428ddd0c3e0b9c0ae406d94c2376c0b681cf03a203e2032c0370b92363401e8da11a0232fc52d8007190e0bf4000805d09ee012440c861716ea018c63a846f1802295c08a8bed01a624e42a9813d0d7e016448784d11cb627944f48e6b1c3211d43b18a611bb605b40ec8abf039e1bb456d8b93032e06a4740890103a2037419088f7112203d40d1405d8002054a02cc001164d015625b826107ee029a01eca5b007a006c00b800114be2c9c1c583f702a6018c12d8927124a1e640768067003a009c25a89cb128a240c33f805903fa07e453d403d80fe297c013800114b6294c52c8b2701da1e641c5815313962494493802b007a0fe44a9851f00b211c4482403d8002298c52f807f14b6001c1c580670f32188410e815300c6295c5298a59139600ac0898a610ff6134c4cd89df13d225c4013837b007a0214321805513961e64032805d020e154415a82070dba0c2407b852a80ab09ac00180e5025e1dfc472809f06ae093c550403d8002295c52d8007006e298c52f815300c60dec6c68d0114a6029465f8c87074a206430b85e318ea2fb40848b6100da01fc1c580670f32188410e8b2714b2272c01581131bb6056c5308115027a0f5460084d11cd6396c3fd8e19147203cc2c880ef04d600f4497884f0186308c55f83210dda06d40488adb1726065c0c1833903223a0448081d106d6015466a407f8002036a031ca5f1492170a02ac001074e298c5938b6b14ae03941a58a61140201541a2835106ae019c04e89090082190c2868ac5010a092413786f307460964496868f08b6045a02cc0071906071439c40378002295c531846b14b200ec0338059069a054c2788469074e27a403182910882208441280850236325401b406794c602e452b4059843a297c3108798800300040038a5a8003297c3818a5712a2016453180011396159a02cc0ab0e0613c452b8a5b12a217246d08d8d1a02016466a8c87197e0bf42f189770c2e2dd43cc870d00921fa45b089390aa6296403f84c707aa386401387bd09a2396c600802f14c2376c02a8a0102da309c53a8abf039e2b6c5f680b503b62e3c06e8689019a019c4d28e6a80cf13c472d80ad14ae1c0c0178a611402015453180b912a21fec6ed84371c32134448089cb1302066474081dd00ce066c6f8824906721a1c2828c4b0b6502ae5318a570e060a0c3bd406794c60ac43fd81a480b3298c02c8a570e060a242e2405980b2296c0c7870d14b101665f48a6302ee295c52f81a701820fbc02c870305620d4404e84bf0a7202ac0c784b70736019c3018121017a272c444875b15ea11f412e865906f62ee436c406794c605dc52b8a5b034e03041f787ad051e1c0c08e806714c203d402682b1140201540c789cb083610b40c4870d0c420d7410e80010fee096404280df04e206340a88145049e209a033ca57034e030425b8066834f100c0c7ca5f0f3105de0038a5a825f043c5354121825e048458e41179926045a010c2b70f3e0082085c5c91b4236346f88b7502ee025c18b810a808f011c0c788d50df1063e02381b2830309b44a3854704260b7a0a5c14b14cd056e2e4831c8297009c313412594ae296c081c103074e243c5298a5909c614944d484688207265c0a94007800e295a076ca5f0f32100a073ce19087a05240dc40959cb62dd46f889390aa6060455f814b03dd011e46788d1034d009e52d8a530ff6296c65f8a2714ae001c0d58c8700fe340430b83670bc6297c3cc809517da31d452c8125180200340fb8a631452188410e8971019213fc3268c611c32011c6f88a23142e131427889cb1cb603b452c89cb144e295c52d84f10056298c10e879918c2001c02384c5159616d4212841f0856298450081030aa2151c2a6885d1312009c138815b1302039c10e8a5914b6001c3cc803d0d3e063c1b787490e5a176a073c7d500762e9c0d880e6804f295c0238a23142e174415285d3137626cc3ab82cb0b1a29b41728145004e20c2076c15308d2249c49289e313b6266c25280ed14c2376c10d80850b020a446418d8d0e6e0832076c70701d9086e52b80070bc637c45308ddb0c86163446982530a662a0c41083031b1a0274106ccd5018d040e08186d8824b297c3cc8a5b12e2289c52b80c909fe193400384c50a9e133c2e586030ff61ad4541845515a610943f541038cb2271c114400d98ea003204ac103144e295c514802f1bb6298453180b914b61fec52f879912e231d470c8cbf000e321c17e85c90bc634040238df11cd6288c26284f1139602940648e5b17da206409e84ff09a2185c04a867b10d6278c4348d8d0bea05441ea8427051210840f18da1003e08a42f3875d0a9e2afc56d8c011726003409240959a0232fc5138a5714b6001c64382fd014a206430b8a5f14b2272c278802b09a21e64310821d12e2032427f813d17da396c14f8103145200bc5308a0114c602e43fd8c751c32178c0238df11cd6288c2628bd50862322c4928a4902122d840fb8165012a0a241418981084208a43ea8547007a2674216869f031e19ac0f889bf049d02564e58ddb14c2134c04a80d08357321c17e8819168d04960d5812482cb00bc6ed8a630172052425683371b19040e52b8a630172))) (q (q (ReplayFast.packedGroup 6 0x295c01d80df0066153c2a88a5f0f32298c05c84ef0cae109c03b82770f7a1394262809f023d01de01d8033096a019424e80ec80bf39ac25a80b505a624e46138df902a228ec0f98c691cb61c04268805e806700ec25a8a5f000e1e6401989cf054500ce000801114ae00ec5ff800714be1e6453180b909de1ffc53080f50736030c24e803314be001c3cc89cb040d00ce4e58421085a005401986dd0db2024c32c896307da07541b8403380220c0418382690816082c0a640018022376c6f885c91b42340452b803b17fe363406f85e3000e321c66a800b098e1afc2f38a5f0f32298c05c8e1900021b9c3a3864b04ee22443de8c750e821314523809f197e042459981190fd202cc0578b61003e24e43ae8c2715b637e43748a3b03ea30cc5c780dd0d0e1a2c05f803314be001c05840339cd61c0406a40018022295c01d8bff01be298c05c84ef0ffe298407a8115010e153c2a38c01000200cc24e80c2806700ec32b84b501d9000670c80111bb637c42e48da11a0236342f18007190e335400584c70d7e179c0ce830d018a185c00f875d15b61ba45308e6b073612d405a8a91197e00cc05b8c75127207d46138df9147631a43808001171e05ac5f64001800201da076c01114ae00ec2a78a63017213bc06f8a6101ea154442e80070a8e297c3cc87ff14ae106c21682df01da297c3cc85890e921d0432d809f039a0462076c3b904da13843e48b6d149e2aa206fca6314ae02e427787ad01bd021e52f80070f321ffc0088a610f0e0e6c25a8a911396106c210842d0dba1b6411486590772161c13a85890cb60754043403b94ae0044530803b1592016402e87570e5e298c54d85c5023a295c1ab8a9b00222984210842d01b203a60038a5f1396320452b879914a62aa40a5821d13022ab4074854d08460fe41fb86dd04ea086413540e9874e080453340d9800e272c52f827701062cdc09a84c3013a0adc2518a56814b297c00389cb035e2ee4103408394be009c080403b802229846408575004d00be00389cf0fc2087c0088a6114be010421d889f118223142098530802300440178a568023272c3fd80ed000e020c52f807f0076272c0158c8700920e9468085c914ae368405284030e1a18846308bed18ea08740fa8a630696386406c86eb00da300405181150e0e006457880090d7e14f430b8499197e00440528c610b6a295a008c01101d20ba46c68185193206f404a898681db109402140d9814a31840a985b514ad029652f8798810700ec0418a5f0716036c23489a914c62aa410e81448107298c26f802f14ad00ee01d8a5714c602e42da403b89ee296200eca6309be11aa002c89111ee29a40f5853d000a09744a28742802f00442358a588023298c06d801114c2297c554821d071605144d484688023295c6ee8a6114b632fc084800714be34040788e6b14c60d2c0aa8083002e006c2e48049103204f430b8027022e178c3cc80ed14a6396c5f6862109a209141fb821d003a300400681f708d2054c4e589a9074e003c0318187078a38643b181e1155a320c1378659014a368439380d91272363401d8375002102961048b82803b297c076802714c6020c00e801714c2295c1a5806d161e1e22041ca5f0106170c03681528107296c0aa8a6114ae0d2c52f8083021e1dfc31087988107296c6808109197e001c600830d1032185c52b8a610ff6029408a8155069603c46438ddd14a62fb40418c7514ca046c1cf83211b4205a40a481931856386472d8ddd14c2044c09041558172295a09dc09d0abd04860d6813b03fd03e60ca80f909a104660c58a5681fb046407e8120808b238c0224049800e0122051c0a314ad031e0638a5681cf039c52b415196760812075c0eb14ad03660db800101b105160f48a5680eb01d452c40d381a6296a09fc21114cd04d6003815114cd049629b8156823f238452b411b824a299a060c0c103e1045e0138592822707ec01c4111871a295a084ccbf14b6001c64382fc80bf000402f41038206299a013c02714cd01e6000807881f3000410a40a9800202a2079c001033d035600080d4819f0004067407d800201f2078cb2714cd03be09a8a6681bf000418940c380020eb2016c001005902f600082aa816b000427640ad93ae299a055c0010471029e000848a80e7000403940a5974a299a048c001176902160008b9080ff13c4533406d9492299a035ca0f14cd019e000806a80cb00042464063924a299a02ec86b14cd01664348a66807b243c53340378002110a007c92714cd0006000805d121e0e9c01e8da1006e17246c68a631a02295c52d8cbf000e321c27b89cb00c6296463a802b18022fb4237811501a624e4032851f001e07640aa8ddb01ba047c10b400f80ca00dc2e48d8d007a36845318d01197e296c0038c8705fa000402e84f70092206430b8b7500c631d42378a591802295c08a8bed01a624e42a9813d0d7e243c4e5802b00ce1fec269805909a2396c4ef83a71cd63864036800100ba243c02c83a714c6297c01b8a5b000e13dc52c89cb0056019428f85c91b1a00f46d08d01197e321c17e80491032185c5ba806318ea11bc6008a57022a2fb406989390aa604f435f806709a2396c4ef89e91cd63864190811f11ee224408887991796376c31080c30122087455f8adb0dda068c5c981970306) (ReplayFast.packedGroup 6 0x11ac63a8a57022a2fb4643801114c2002c1d28c010012185c2e48da101461afc72d8ddb0e4e05240948097125e2f2455f81eb00f632fc0df8ada801b298c0aa800701e2134470c8e6b14ae04546008e5b1a02335404185e3028e031c5b08d8d01ce014444086f5052e1482002cd01000e11ac63a8a57022a2fb4643801114c2002c1d28c010012185c2e48da101461afc52f87fb01b6376c70c800d0bc2009465f80070ff60034488801114c2178470c8d0108d631d452b811517da321c00583a51802002430b85c91b42028c35f81f51396264406d8ddb01a60524017800701b6396c70c85c90022298400685e11bb634042358c7514ae04545f68c8700160e9460080090c2e07d406981491b42028c35f872702de2afc3fd89cb1322075c1e3803314c6297c00389cb0bea255425b87fb001a244452b80b9022a30045f6804308d631d46808c870642007c00d8799000900ce01c81cf15b6033c0e880dd103a208441285f100ee1fcc132889f0b02194a017ce6b00ae00e40ec83211b1a292c4488821104a01dc0bc402599aa24342f18147010e2d84735814900ae00e45c78cbf08e5007e3fd89cb14ae299444881eb04ea050a006c01f096a298c6f8800109b6135c52b80b91c323404003846b18ea04545f68c870022298400583a51802002430b85c91b42028c35f87fb14be272c4c8899b01b629640228ddb0bde04ec5868cbf01fe083c13483210292087c01c8df90152003451d401f997e001c06d8e5b1c3237c40088ddb1a0211ac63a8a57022a2fb46438a6100160e9460080090c2e33540a385e316c205242e48da101461afc3938097157e076c0e58b8f15b600e409580ce801b14b46188131021e0292005c007190e0382000c00d096a0034000849d005900060038a5f0076000401287e11396004453080450ff600bc02586490826002c368813680030034003800114c600446ed8d0100923004038861714ae0ac41a6801f1b1a0184065830d14c203d401d85e11c321fec2e48c871b4239ac1c58065197e1274019804b11222fb431181bd1272309c02f804914ae0034531809d01fa00446ed8d0100023004038861705620d3400f806101960d4405c82cf14c200ec2f08e190ff6272c45a88b101c6219c4c782250afa074c72d807880bf015c3db85e50b02227c45180111bb63404000800d00923004038861714c6295c158834d003e018406583510172298401d85e11c32272c240898f0aa215f442e8bf109fa396c11280bb00f1015e72d84d100f1012e5318a5705620d340088a6101ea00043fd803b1222272c02f838300ee204c2694049801a00ec52f80070ff6272c008854f035e012c45a84b50716022424e80648077001c6808c870076185c0e08007197e049c40c403b9be201840088ddb1a0217246d0804900761cac35f817a807700345318067074e015c65f80ab1cd6295c158834d1b1a004408a80491be2376c2e48da100760004235403b98ea02dc0478939184e37e40068e1914be00445308001008a001c3fd89cb1bb634046438bed01e628ec0e8892f179200ec06e81eb025901c60038c87061a067465f881880c3001c643806080af015c63a800d1c3200044b58e5b157e019c1d38a630122247452b82b1069a363408a80491be2001c0088ddb14c234042e48c871b4206ec5f68c0100e231d452c8a5714c60ac41a880b9059e04540038d01190e02dc1cf80a709660582038c08f12722b6c613807d1bf228ec066892f179207ac65f859480cf00043fd876e80af0004235404994c600446ed8a57003e0d34158400d800e00043fd89cb002234042e48c8714ae368427b876f00fe01244c88c75001e2fb41d2899b027e300405181150d7e002430b804d00ae059465f800c80af34040038c8700920e9452b81150012185c531815501e238646ed80570cf6363202bc4d11cb639ac6f8809501a20e7c4978bc903d500365e8800c809b297c505801114c2320402289cb159202b40af849b0be20ca40208c9c8077297c0038b370f3e0044530852d03c623ec44b40018002296456f400b90a621441ec849b17ce0ca403840018022298452f800700021e64005852d0a8e00ec4e782a28077295c01d8bff14c602e427787ff000238140088a611c0e237400583b90a5a224c37a88d70bc2297c3cc84b5009a12d41cd8e0514ae298c1588351000e026417b8173166a06044988067089e015c182404d860209a43f1400b8b9236846808a5700762ffc6c6801114c200047028e070bc6001c64385e101be335400584c70d7e297c3cc8df111ba24bc398856514c602e470c81151bb609dc3de86e70e8e192c2628c750e8232fc0848a47013e02cc59981190c2e1fa400f810b16c224e40478c2715b637e4374804d02b21ed452f8007145e19041e0877d03c901367358bed03ea30cc0668c690e0203e416181af180100060008a570076298c05c84ef051e1ffc026801114c203d41cd80c3017a127401940878022297c3cc809a80ef22d445884cc80bf00440e381710c7622c41c1403394be243400889cb12220e0c45b88b102822042000ca5700762ffc6c68a63017213bc147804d056238640088ddb1a02297c2e48007190e36846f880df19aa178c3cc800b098e1afc2f380010066153c5758c01061a06740628617003e1d7456d86e900be)) (q (ReplayFast.packedGroup 5 0x297c00880210036173c04f8025003a002c4e5879914b623a46438c7503ea178c6808d8d148e335404084c7197e004c6ed8e6b1c32005c0018a6916660e640d0861707aa23f461984ad171e14b4017402b829e14f41568031128a198c12480a10db200ac554835304d620ec10e8b6d00e900866808d8d004a006452f8011003a002c643800d024e07242638c75148e0e640d0861707aa005c2f080150026376c1c58e6b1c32296c65f8045006600a400c8a5f0022002c4e5801502220e2c00d8a57096e099c03984db005600b401a80e500421f0461a81d50cb215741f482b9054e048c037403399aa23f43cc80f70bc607d42568057036a2e3c6198a690e62011c046853d0ab2162446f88b7024900b600c8a5f0022009400d8953096e002c4e5801502220e2c006826b0a7a00b435e8902805b015452b40298172295a00ec019134e11a200aca590032297c00b8a5b005200743bc8053005a030424e8014805f06d402b40258032036a00dc00114b5006626f8a5714b62544000401394ae02e40098a5f0716003400b8a570696198426d84d708d6036c2348a59135212540c3803514be2aa410e80ea8027137c52b8a5b12a20002006c00d08d62962006ca5b001a004c52b80010022298c00c800d000218cc003827500350066049810d0172041c52b89cb0572022a006c017004a009c2b08a6314ae00bc05c8093021a041415b86c1020e15444e586dd01b600ac6008c87033a0c3406280fb01020e9c68086210c2e2fb400c821d0d3a0d9c6ed84eb18ea36341ea8a5b130e37c4006402f802e009c2b0800f00c62882012c0250ff604fc0078152804b00442618a5714b600043fd82671396010c53180b910ba01a415c87ea803f005c01e89fd0295006e2d1879b0ff606bc56989cb0772194402787db0fae2c140bf82368023005c30d8a6314be1e6452d8007000205d427c87fb03ce00fc52b80b914be001c0588551138a1e6432b86e110e2005c02280010716100c3108829019204e40f081c31336071425a801102fa02140728037093a190c02d83270bdd00464ac876511be1fb438987c9119e2252005c00714b5002643c88850ae9001643e88870ae90006000800516de001452b8757002229840058001000a107c21587fb001200445308a5700b201743978a6315360d5c06c80e8801715ec013400980222984640874f114e010445f88bb1592263c64e4005800e297c4e587fb0bea00143cf85c315a6172c2e6820304ca08b43018968800b001c643846b18ea2fb40fa8d0114ae300408a8005197e034a002c00701b6001407884d10ff6272c4c8899b009a37c470c8e6b1a02) (ReplayFast.packedGroup 4 0x296c000800314b600140038a6314ae001405c85b4800f29840168021004500160018017005a296c01280268007296c52b8bed006631d466a8a47010234041928399018a185c1b38a5914be38645318027000e00042f18799006a07dc0018a5714be002c53087990b6a203a001c01702aa007c0068011001e100c00e8e5b004a005400c801b02ce37c4554826f02c610f410e8d8d0006376c01780d70012001411f87070ce620ac4d48b488007000c063400b94ae000453180b905120b8452f8a630f32009c39a80250052004c0058403006e00ac0998509040617440f682fb0ba900ae52b8a5f004e00940058799080600dc53180b9170a239c3ab83a7000200c400c816702c600ac228803904ea1d240f68aa10cb2027c23e812f0a7900e61dc8981105900de3cc8027160a17fc2844035806631d41928d01197e23f2019ca5314b5003e0078014803f000c00f400980060022002c0030009003e001800e8063000c041402f8006040a013c003004d00b600180ee8057000c30d402980061d3a012c0030af5008600185bc803b000c4c3401b800601b200cc00300d5005600185608027000c02e400b80b2000e531801b14ae0cac00d802116d600a400c8a5f0022008425a801b04ce007400589cb002a1fec1c5800d002e295c3cc802b0032))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40008000400a0000084840010000000000000a0408400000410000080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40008000400a0000084840010000000000000a0408400000410000080000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40008000400a0000084840010000000000000a0408400000410000080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 52, 58, 82, 87, 94, 101, 103, 156, 170, 175, 178, 183, 205, 207, 218, 235, 250] 0x40008000400a0000084840010000000000000a0408400000410000080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
  · change Q7.OrbitH7.ext p d 29 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j3.mp hpred)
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 47 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 46) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 46 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j16.mp hpred)
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 85 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 20) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 20 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j14.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j17.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j10.mp hpred)

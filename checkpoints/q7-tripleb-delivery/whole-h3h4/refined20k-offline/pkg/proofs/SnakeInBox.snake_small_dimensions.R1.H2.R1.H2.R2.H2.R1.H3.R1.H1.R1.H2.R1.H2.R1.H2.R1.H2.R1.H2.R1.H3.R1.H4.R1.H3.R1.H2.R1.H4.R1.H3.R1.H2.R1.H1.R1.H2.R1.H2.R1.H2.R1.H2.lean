import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x18c7112ae)) (leaf 0x1fa2f45689d)) (.fork (leaf 0xbe16c2b84f) (leaf 0x1f636c5d89b))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1e6394718c3)) (.fork (leaf 0x1762744d893) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1e6354698c3)) (.fork (leaf 0xfe1dc39857) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1da2b44682d) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x19a32c6284d)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x14e29451883) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1f23646a899)) (.fork (leaf 0x11718d) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xee1642b847) (leaf 0x14620c11803)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x161ebc296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1ca33462845)) (.fork (leaf 0x1ca19431845) (leaf 0xb4561234))) (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x1ee39c718c7)) (.fork (leaf 0x17e2844f88f) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x18624c41803) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x2023fc7d8df)) (.fork (leaf 0x1e62ec598a3) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1de37c6788f)) (.fork (leaf 0xee1d439863) (leaf 0x123896))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1f63cc71873)) (.fork (leaf 0x1d22a452889) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1aa2d44c895) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xee1cc1b833)) (.fork (leaf 0x17e2ec5983b) (leaf 0x1736df2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(inc h 62 7 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(bitC h 5 1 5 (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 13] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 93 [95, 89, 29] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1a631461883)) (.fork (leaf 0xd619431823) (leaf 0x1be36c678cb))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x17a2844e895) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1b235469855)) (.fork (leaf 0x1021f43a86d) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1a233c658c7)) (.fork (leaf 0xe21bc35867) (leaf 0x121812))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1f636c6985b)) (.fork (leaf 0x340580a012223846010) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xba16c0e81b)) (.fork (leaf 0x1822e45a8a9) (leaf 0x168eca592)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1a232462889)) (.fork (leaf 0xd219c32849) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1822844f89d) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x12d82a))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x7)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1c2344678c9)) (.fork (leaf 0xf21d439835) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1da2c4568ab) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1be36c6b89f)) (.fork (leaf 0x13225c4a889) (leaf 0x10de14266))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xda1ac32863)) (.fork (leaf 0x3e85f0bc1762c85509a) (leaf 0x154878)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 106 [105, 108, 42] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 103 [104, 101, 99] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(forced h 2 0 (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 86 [85, 88, 118] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 125] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x2bf)) (leaf 0x17e2ec4f83f)) (.fork (leaf 0x1021842e851) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x17627c4d88b) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1e636c69893)) (.fork (leaf 0x1ee1dc33857) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1822c4568a9) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1da3446688d)) (.fork (leaf 0xda1ac3282d) (leaf 0xc8589310))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1de39c6786f)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1ba36c6985b)) (.fork (leaf 0x16224447889) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xee17c2b817) (leaf 0xda1341680d)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x1656c3298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x1ae33c638c3)) (.fork (leaf 0x1ce1a433863) (leaf 0xb8569236))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1ce31c53867)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1b235c69857)) (.fork (leaf 0x11e23445883) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x2023f470881)) (.fork (leaf 0x17a2d459835) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1e61cc31833) (leaf 0x124898))) (.fork (.fork (leaf 0xa212422809) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x3543a8570ac1562884502a) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0x1fa3746689d)) (.fork (leaf 0x16e27c4c897) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xbe15c27847)) (.fork (leaf 0x1f62ec5583b) (leaf 0x152874)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(start h 7 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 11] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 51 [52, 49, 115] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 107 [108, 105, 43] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(up h 90 [89, 94, 26] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(low h 85 [86, 87, 81, 69, 117, 21] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 93 [85, 125, 29] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1ca324628c3)) (.fork (leaf 0xe619c31823) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1aa34c4a855)) (.fork (leaf 0x2022043f861) (leaf 0xeadce252))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x1141fb)) (.fork (leaf 0x1e62d4598a3) (leaf 0x14f69752c))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x1de3446784f)) (.fork (leaf 0x1de1bc3582f) (leaf 0x122894))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1f63dc798e3)) (.fork (leaf 0x10d1a7) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1c23746d89d)) (.fork (leaf 0x13a2644a893) (leaf 0x105603262))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xda1ac1682b)) (.fork (leaf 0x17e2f45d83b) (leaf 0x14f86e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1b633c668cb)) (.fork (leaf 0x107169) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1d239c64869)) (.fork (leaf 0x14227c48821) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1b235c64859)) (.fork (leaf 0x19a2b44888d) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x2102202402803004)) (.fork (leaf 0x17e2dc59837) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xfa1d432855) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x17a2c4568a5) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x116a2b)) (.fork (leaf 0x1b22844c889) (leaf 0x110619430))) (.fork (.fork (leaf 0xc21742681d) (leaf 0x1ba3344e88d)) (.fork (leaf 0x17a2ec5689d) (leaf 0x185703604)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(bitC h 60 1 3 (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 55 [53, 23, 119] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(bitC h 18 1 0 (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 93 [94, 95, 29] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(bitC h 51 0 3 (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 91 [89, 95, 27] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 94 [93, 86, 78] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x2b7)) (leaf 0x1822fc5b89f)) (.fork (leaf 0x1021842f85d) (leaf 0x17a2ec568ab))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1e639c718a3)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1b635c69893)) (.fork (leaf 0xee1cc2b837) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x148689510))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x19a32c4684d)) (.fork (leaf 0xe21b43584d) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1da3945686d)) (.fork (leaf 0x16629c51883) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x3b03e0700d91ac3504c058)) (.fork (leaf 0x19e27c4788b) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0x15222414809)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x14c868)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1ce324638c3)) (.fork (leaf 0x1ca1d432845) (leaf 0xb6565234))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1ee3bc73867)) (.fork (leaf 0x17e27c4b88f) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x19224444809) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x2023fc7e881)) (.fork (leaf 0x10d1b3) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xee1cc31833) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1e638c59873)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1ba3546689d)) (.fork (leaf 0x10e195) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x20230440841)) (.fork (leaf 0x1f62ec598ab) (leaf 0x176ee62a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(start h 3 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 48 [47, 46, 64] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(low h 108 [107, 106, 112, 124, 76, 44] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(bitC h 24 1 0 (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 93 [89, 85, 125] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1a632c61883)) (.fork (leaf 0xe61ac33863) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x17a2844e81d) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1aa34c62895)) (.fork (leaf 0x1021fc3b83f) (leaf 0x1298a2))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1762d4598a3) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1a233c6388f)) (.fork (leaf 0xde1ac3382f) (leaf 0xce595242))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1f63d4798b3)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1b632c4d85b)) (.fork (leaf 0x16625c49883) (leaf 0x103e00260))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xda19416825)) (.fork (leaf 0x1f22e45a899) (leaf 0x14e8ec)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1d234464889)) (.fork (leaf 0xf21a432829) (leaf 0xbf57723a))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1d239c72869)) (.fork (leaf 0x1c22844f899) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1c23646b8c9)) (.fork (leaf 0x19a2744688b) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x5b036)) (.fork (leaf 0x1722dc53897) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1c234467851)) (.fork (leaf 0xea1cc32835) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x1ea3cc72875)) (.fork (leaf 0x15a2ac5282d) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1be35c6789f)) (.fork (leaf 0x1422644a889) (leaf 0x134838))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x2023e440879)) (.fork (leaf 0x17a2ec5a8ad) (leaf 0x15587a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 121 [122, 125, 89] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 94 [93, 90, 86] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x2023045f8b9)) (.fork (leaf 0xe619c32863) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x1b627c4d81b) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1ba3646a8d3)) (.fork (leaf 0x1021e43a859) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x2023e46c8b9)) (.fork (leaf 0x1822c456831) (leaf 0x14b68f28a))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x19a3144684d)) (.fork (leaf 0x1da1b43584d) (leaf 0xca58d240))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x2023c4768b1)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1be36c6585b)) (.fork (leaf 0x1a224446889) (leaf 0x1308b0))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x13a2540e815)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x14d8ea)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1ce33c63847)) (.fork (leaf 0x1ce19c31827) (leaf 0xba56d236))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1ee35c69857)) (.fork (leaf 0x15623c45883) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x2023c470881)) (.fork (leaf 0x16a2cc4a835) (leaf 0x1596ab292))))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1c2344678cd)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1131ab) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1ae27c4b893) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xea1cc2a853)) (.fork (leaf 0x3e85f0bc1762a84d03a) (leaf 0x153876)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 96 [95, 92, 128] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 106 [105, 108, 110] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 90 [89, 74, 26] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(bitC h 20 1 3 (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(low h 93 [94, 95, 85, 77, 125, 29] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1ca31461845)) (.fork (leaf 0x1ca1a432863) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1d239c63867)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1ba35462855)) (.fork (leaf 0x12622c41803) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x2023f4768dd)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1be33c6584f)) (.fork (leaf 0x1021c437851) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1722a453889) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1aa2744a893) (leaf 0x106e06262))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x720dc1a833)) (.fork (leaf 0x1f62f45d83b) (leaf 0x1706d929e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1b633c658c3)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x2782f03e04007a0e81601c) (leaf 0x1d239464869)) (.fork (leaf 0x1422744c821) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1c23646a899)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x16e29c4b837) (leaf 0x1606b9296))))) (.fork (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1b6354698c3)) (.fork (leaf 0xf21dc39857) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1da2b45288d) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0x1e639c728e3)) (.fork (leaf 0x13e2744d88b) (leaf 0x11161b434))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1822f45a8ad) (leaf 0x188f0a2ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 98 [97, 114, 34] (by decide))⟩,⟨(up h 50 [49, 52, 114] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 93 [94, 125, 29] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(low h 30 [29, 32, 22, 14, 62, 94] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(inc h 50 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 94 [96, 90, 86] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x2b3)) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xfe17c2d84f) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1e639471863)) (.fork (leaf 0x1762744d88b) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1b635c698c3)) (.fork (leaf 0xee1cc33857) (leaf 0x12781e))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x147e88288))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1da3346588d)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x11f88e))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1da394668ad)) (.fork (leaf 0x16629451883) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1b23544c859)) (.fork (leaf 0x19e2444788b) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xee1642b817) (leaf 0x12222408809)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x1626bd296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182301601c02003405004) (leaf 0x19e324638c3)) (.fork (leaf 0x1ca1d436865) (leaf 0xb5563234))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1ce38c53867)) (.fork (leaf 0x1be2fc5089f) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x13224444809) (leaf 0x12b826))) (.fork (.fork (leaf 0xe615429813) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1762cc49833) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1be33c4784f)) (.fork (leaf 0xea1cc31833) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1f63cc59873)) (.fork (leaf 0x1d22c454889) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1c23746689d)) (.fork (leaf 0x1aa2744a815) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0x1722dc1c837)) (.fork (leaf 0x17e2ec5583b) (leaf 0x151872)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(start h 1 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 102 [101, 118, 70] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 22, 70] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 89 [93, 73, 25] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 93 [95, 85, 29] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x19631c61883)) (.fork (leaf 0xe619431843) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1ba2844e88d) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1ea3746a8d3)) (.fork (leaf 0x1021fc3b86f) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x16e2d459893) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1de344678cb)) (.fork (leaf 0xfe1bc35867) (leaf 0xcd593242))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1f63d4798e3)) (.fork (leaf 0x1ca2b452825) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1f636c6589b)) (.fork (leaf 0x16625449883) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x1422741081d)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x1696cb594)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1d232462889)) (.fork (leaf 0xf21a433829) (leaf 0x11d80a))) (.fork (.fork (leaf 0x17a0f41d835) (leaf 0x1d239c728c9)) (.fork (leaf 0x14227c4e821) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1b235c6a899)) (.fork (leaf 0x15a2444688b) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x5602c)) (.fork (leaf 0x17e2e45b897) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1a233c64851)) (.fork (leaf 0xfa1d439835) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x17a2b4558a5) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1be36c6789f)) (.fork (leaf 0x1722644b889) (leaf 0x10e615266))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xde1ac33863)) (.fork (leaf 0x1822f45d8ad) (leaf 0x1816fb2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 103 [104, 101, 119] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 109 [101, 125, 77] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 94] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 86 [85, 82, 94] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 94 [93, 96, 86] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x17e2dc4f83f)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x1f63cc5d8b3))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1d2394628a5)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x10f1d3)) (.fork (leaf 0x1021e43b859) (leaf 0x128820))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1622b454831) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1a23344684d)) (.fork (leaf 0xfa1b43582d) (leaf 0x120890))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x2023c4778d1)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1f63746d85b)) (.fork (leaf 0x14224446889) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0x7a0d40e815)) (.fork (leaf 0x1822e45b8a9) (leaf 0x165ec4298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1ce1dc33863) (leaf 0xb956b236))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1be35c69857)) (.fork (leaf 0x15623445883) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x2023e470881)) (.fork (leaf 0x16a2cc52835) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xb214424809) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x10d1ab) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1338b6))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xb215c2a853)) (.fork (leaf 0x3e85f0bb1642a84d03a) (leaf 0x17a6ed2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(bitC h 40 1 1 (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 107 [105, 111, 43] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 90 [89, 82, 26] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(bitC h 20 1 0 (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 90] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(low h 93 [95, 89, 85, 77, 125, 29] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1ca334628c3)) (.fork (leaf 0xe61ac31823) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1ee3a473867)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1b235462895)) (.fork (leaf 0x20220438841) (leaf 0x12a824))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x2023f47d8dd)) (.fork (leaf 0x1762dc598a3) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x19e32c6388f)) (.fork (leaf 0x108a0f) (leaf 0xd159b244))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1f63dc79873)) (.fork (leaf 0x15229c52889) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1aa2644a893) (leaf 0x105e04406))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xde1ac1782b)) (.fork (leaf 0x1f62f45d8ab) (leaf 0x16f6d729e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1b6334658c3)) (.fork (leaf 0xda1ac3182b) (leaf 0x11e88c))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1822844e899) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1f23646b859)) (.fork (leaf 0x15a2744680d) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xee1642b853) (leaf 0x2402803004003004)) (.fork (leaf 0x1ee2dc59897) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xfa1d42a835) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1da2c45688d) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x202384688a1)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x17a2d44e895)) (.fork (leaf 0x17a2ec5683d) (leaf 0x1568fc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 93 [94, 85, 125] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 91 [89, 75, 123] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 94 [93, 86, 30] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x2bb)) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x1021842f851) (leaf 0x17a2ec5a8b3))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1da3a4728a5)) (.fork (leaf 0x17627c4d893) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1e635c69893)) (.fork (leaf 0xfe1dc2b837) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x1ee39c6b877)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x148e8a512))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1da374688cd)) (.fork (leaf 0xfa1b435865) (leaf 0xc758730c))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1c62ac51883) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1be3746d85b)) (.fork (leaf 0x12223c46889) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xee17c2b847) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x1646c1580)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1ce33c648c7)) (.fork (leaf 0x1ca19422825) (leaf 0x11b806))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1ee39c63867)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x19226444809) (leaf 0xf15db256))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x2023fc70881)) (.fork (leaf 0x1722d459835) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1e61dc39853) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1762b45588b) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x1fa3746a89d)) (.fork (leaf 0x16e2644b893) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xda19426845)) (.fork (leaf 0x1f62ec5983b) (leaf 0x1776e72a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(start h 5 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 59] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(prev h 51 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 90 [89, 92, 26] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 10] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 93 [89, 125, 29] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1c634c61883)) (.fork (leaf 0xd619c31823) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1de3a4738a7)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1ea35469895)) (.fork (leaf 0x2022043f87d) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x2a0340380600a213824010) (leaf 0x10ea1b)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x14ee9628c))))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1be3446784f)) (.fork (leaf 0xfe1bc3582f) (leaf 0xcf597242))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1ce2dc53827) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1a626c49883) (leaf 0x131832))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x7e0dc17827)) (.fork (leaf 0x1f22e45a839) (leaf 0x16c6d129c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1d21a432829) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1822844f891) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1c23646b859)) (.fork (leaf 0x15a2744888d) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x6a054)) (.fork (leaf 0x1722dc4b837) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1e234467851)) (.fork (leaf 0x1ea1d439835) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xda1742680d) (leaf 0x1f23d4728d5)) (.fork (leaf 0x15a2ac4682d) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1b22644a889) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x2023fc4087f)) (.fork (leaf 0x1fa2f45d8b5) (leaf 0x184f022aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(low h 40 [39, 36, 48, 56, 8, 104] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 92 [90, 124, 28] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 91 [92, 75, 27] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 94 [93, 90, 126] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xe61ac32863) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1ea3646a8d3)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xc214426849) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1622b448831) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1da3344684d)) (.fork (leaf 0xfa1b42682d) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x16a2b4548a5) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1f636c698cb)) (.fork (leaf 0x1a228448889) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xee15c1b817)) (.fork (leaf 0x1f22e45b899) (leaf 0x1686c9590)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1b232463889)) (.fork (leaf 0x1ce1dc33847) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x14227c4e899) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x19626c45883) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x5)) (.fork (leaf 0x1ea2e45a835) (leaf 0x159eac556))))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1a233c66891)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x12581a))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1622b4558a5) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x10d613266))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xee1cc2b853)) (.fork (leaf 0x3e85f0bc1762c85503a) (leaf 0x17def42a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 106 [105, 108, 122] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 90 [92, 122, 26] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 86 [85, 88, 82] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 125, 29] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1ca354648c5)) (.fork (leaf 0xea19431825) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x14227c4b88f) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x1aa3144a855)) (.fork (leaf 0x18622c41803) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x2023fc7d8f7)) (.fork (leaf 0x1e62dc598a3) (leaf 0x15269d28e))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1de33c6584f)) (.fork (leaf 0x1021c434851) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x10c145) (leaf 0x1f63cc718d3)) (.fork (leaf 0x1622a452889) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0xea0f41a833) (leaf 0x1ba36c6689d)) (.fork (leaf 0x16a2744c895) (leaf 0x10760740c))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xea1cc1a833)) (.fork (leaf 0x17e2ec5989b) (leaf 0x1508f0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x3943a86d0cc1963084504a)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1c22844e891) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1f23646a8c9)) (.fork (leaf 0x10f18d) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0x11620c05803)) (.fork (leaf 0x1ee2dc4b837) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1b635469893)) (.fork (leaf 0xf21dc33857) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1da2f45688d) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1ce394718a3)) (.fork (leaf 0x1b627c4e89b) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x14227c4e89b)) (.fork (leaf 0x17a2d45689d) (leaf 0x1578fe)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(up h 127 [128, 125, 123] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(up h 121 [125, 113, 105] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 58] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 93 [95, 89, 77] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(low h 101 [102, 97, 109, 117, 69, 37] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 91 [75, 123, 27] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 86 [94, 70, 118] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 94 [90, 86, 78] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x18ff1862e)) (leaf 0x17a2b44e83d)) (.fork (leaf 0xfe17c2d857) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1e6394718a3)) (.fork (leaf 0x1b62744d893) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1e635469893)) (.fork (leaf 0xfe1dc39837) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0x10b115) (leaf 0x1ba3346584d)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x11f80e))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x15629451883) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1f23646a859)) (.fork (leaf 0x13e2444788b) (leaf 0x12f82e))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0x18620c21803)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x161ebc576)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1ca35462845)) (.fork (leaf 0x1ca19431825) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1ce38c638a7)) (.fork (leaf 0x1be2844f88f) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x18628c41803) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xe615429843) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x1e62ec59893) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1de37c6784f)) (.fork (leaf 0x1e61dc3a873) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1f63cc69873)) (.fork (leaf 0x1722c454889) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0xea0d419825) (leaf 0x1c23746a89d)) (.fork (leaf 0x1aa2d44e895) (leaf 0x10960b264))) (.fork (.fork (leaf 0xbe1742d81b) (leaf 0x1722d41c835)) (.fork (leaf 0x1f62fc5d8ab) (leaf 0x173ee02a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(prev h 63 7 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 5 (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 58] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 13] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 93 [95, 85, 125] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1c631461883)) (.fork (leaf 0x1c61ac32863) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1ba2844e895) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1ba354698c5)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xc214426811) (leaf 0x1fe3ec798db)) (.fork (leaf 0x16e2d4598a3) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1be344678cb)) (.fork (leaf 0xe21bc3582f) (leaf 0x121892))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1ee3d479873)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1b634c4d85b)) (.fork (leaf 0x12e25449883) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1822e45a899) (leaf 0x1696cb29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1b232462889)) (.fork (leaf 0xd219c32829) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1c22844f89d) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1f23646b8d5)) (.fork (leaf 0x13a2444688b) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x87)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1e2344678c9)) (.fork (leaf 0xfa1d439855) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xda17426845) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1622b45582d) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0xea0d412815) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1422644b889) (leaf 0x10de14426))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xea1cc32863)) (.fork (leaf 0x1822f45d8b5) (leaf 0x1548f8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 103 [104, 101, 111] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 86 [85, 88, 22] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [18, 10, 58] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 94 [93, 96, 90] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x63e)) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0x1021842c851) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1ea3a472865)) (.fork (leaf 0x1b627c4d88b) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x3a43c86d0d61a834c61052)) (.fork (leaf 0x1ee1dc2b837) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x2023e47b8f5)) (.fork (leaf 0x1e22c4568a9) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1da3446684d)) (.fork (leaf 0xfa1b43584d) (leaf 0x120810))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x114a27)) (.fork (leaf 0x15a2a4528a3) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1ba36c6585b)) (.fork (leaf 0x1a224447889) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0xde13c1780f)) (.fork (leaf 0x1722dc5a839) (leaf 0x1656c3584)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1ce33c638c3)) (.fork (leaf 0x1ce1bc33863) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1ee3646b897)) (.fork (leaf 0x13623445883) (leaf 0x12c828))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x2023e478881)) (.fork (leaf 0x16a2cc52895) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xb212422809) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x3543a85d0ae1582ac5102a) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1ae27c4c897) (leaf 0x133836))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x1a233c2884f)) (.fork (leaf 0x1f62ec4d83b) (leaf 0x1528f4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(finish h)⟩,(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(low h 105 [106, 107, 109, 97, 121, 41] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(low h 85 [86, 87, 81, 93, 117, 21] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 93 [77, 125, 29] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1aa334628c3)) (.fork (leaf 0xe61ac31843) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x2022043f841) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xae15429843) (leaf 0x2023f47d8f5)) (.fork (leaf 0x1e62d459893) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1be33c658c7)) (.fork (leaf 0xfe1bc2782f) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1f63dc798d3)) (.fork (leaf 0x1101a7) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x16a2644a893) (leaf 0x105e04262))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x7e0ec1782b)) (.fork (leaf 0x17a2ec5983b) (leaf 0x14f8ee)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x19e3346588b)) (.fork (leaf 0xde1b435863) (leaf 0x11e80c))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1d239c54869)) (.fork (leaf 0x1822844f821) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1f23646b899)) (.fork (leaf 0x19a2b44e88d) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x610a212422843084)) (.fork (leaf 0x16e2cc53897) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1ae354698c3)) (.fork (leaf 0xfa1d432835) (leaf 0x12681c))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1622b45288d) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x2023846c8a1)) (.fork (leaf 0x1b22e44c889) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1fa2f45d8ad) (leaf 0x15687c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(up h 126 [125, 128, 122] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 103 [101, 99, 111] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 93 [94, 89, 29] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 91 [89, 83, 75] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 94 [93, 86, 126] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x2b9)) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x1021842f859) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x1b62744d81b) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1e635c698c3)) (.fork (leaf 0x1ee1dc39837) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1a23346284d)) (.fork (leaf 0xe21b43582d) (leaf 0xc758723e))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1662ac51883) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1101d9)) (.fork (leaf 0x19e27c4780f) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xae14c23817) (leaf 0x19222424809)) (.fork (leaf 0x1822e45b8b5) (leaf 0x14c8e8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1ae33c648c7)) (.fork (leaf 0x1ca1d432825) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1ee39c638a7)) (.fork (leaf 0x1be2fc4f897) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x15226444809) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x2023fc78881)) (.fork (leaf 0x10f1b3) (leaf 0x155ea4290))))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x1e61dc39863) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1e634c59873)) (.fork (leaf 0x1762b4558a3) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1ba3546685d)) (.fork (leaf 0x13e2644b893) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xba15426845)) (.fork (leaf 0x1762cc5583b) (leaf 0x176ee65ca)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(start h 4 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(bitC h 43 1 1 (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(bitC h 24 1 1 (by decide)),(inc h 47 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 93 [89, 85, 29] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1c632c61883)) (.fork (leaf 0xd619c31843) (leaf 0x1f63cc6d8d3))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x13a2544681d) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1aa34c62855)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x3f43f87e0fb1d43685d07a)) (.fork (leaf 0x1762d459893) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1a233c6384f)) (.fork (leaf 0xfe1bc3584f) (leaf 0xced96242))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1f63d479873)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1f636c4d85b)) (.fork (leaf 0x1a625c49883) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x15a29416825)) (.fork (leaf 0x1722d44c839) (leaf 0x16bed029c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1d236464889)) (.fork (leaf 0x1d21a432849) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1e23a4738c9)) (.fork (leaf 0x14227c4c821) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1c23646b899)) (.fork (leaf 0x19a2b44688b) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x5d03a)) (.fork (leaf 0x1ee2e45b897) (leaf 0x15d6b3564))))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1e234467891)) (.fork (leaf 0xea1cc2a835) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1da2b45588d) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1722644a889) (leaf 0x1348b8))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x2023f44087d)) (.fork (leaf 0x17a2ec5a89d) (leaf 0x1558fa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(low h 125 [126, 127, 117, 109, 93, 61] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 91 [92, 75, 123] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 86 [85, 70, 118] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 94 [93, 90, 78] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x2023045f8a1)) (.fork (leaf 0xce19431843) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1ea394628a5)) (.fork (leaf 0x1b62ec4d893) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1b2354698c5)) (.fork (leaf 0x1021e42c839) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1e22c456891) (leaf 0x14be9051e))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1da3746684d)) (.fork (leaf 0xda1942682d) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1f637c6d85b)) (.fork (leaf 0x16228448889) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xea1541a815)) (.fork (leaf 0x1722dc54839) (leaf 0x1686c929a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x19231c62889)) (.fork (leaf 0x1ce1dc37867) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1ae34c4b857)) (.fork (leaf 0x19623c45883) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x20238460881)) (.fork (leaf 0x1ea2d459835) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1e2344678cd)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xda14426845) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1161ab) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0xea0f41a825) (leaf 0x1c237c6789f)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xbe16c2b853)) (.fork (leaf 0x3e85f0bc1762c84d03a) (leaf 0x1538f6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 92 [91, 84, 28] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 90 [89, 122, 26] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(bitC h 20 1 4 (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 18, 58] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(low h 93 [94, 95, 89, 77, 125, 29] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1ca334648c5)) (.fork (leaf 0x1ca1b432863) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1d239c53867)) (.fork (leaf 0x14227c4d897) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1ea3746a855)) (.fork (leaf 0x14622c41803) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xb615429843) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1762dc59833) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1de33c6588f)) (.fork (leaf 0x1021c437831) (leaf 0xd259d338))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1d22a453889) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x7a0d419815) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1aa2d44a893) (leaf 0x107607262))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x7a0ec1a833)) (.fork (leaf 0x17e2ec598ab) (leaf 0x150870)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1b633c6588b)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x10813d) (leaf 0x1d239454869)) (.fork (leaf 0x1822844e891) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1c23646a859)) (.fork (leaf 0x10e18d) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1ee2dc53837) (leaf 0x160eba572))))) (.fork (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xf21dc39837) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1f23dc738d7)) (.fork (leaf 0x15a2944682d) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1ce394718c3)) (.fork (leaf 0x17627c4e89b) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x1be35c4f897)) (.fork (leaf 0x1822f45689d) (leaf 0x15787e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 10] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 93 [95, 89, 85] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(bitC h 29 0 3 (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 91 [83, 123, 27] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 94 [96, 86, 78] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x2b5)) (leaf 0x1822fc5d89f)) (.fork (leaf 0xfe17c2b84f) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1e639c718c3)) (.fork (leaf 0x1b62744d88b) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xee1cc33837) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x148689288))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1da3346584d)) (.fork (leaf 0xe21b435865) (leaf 0xc658523e))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1da3946686d)) (.fork (leaf 0x15629c51883) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x3b03e0700d91ac3204c058)) (.fork (leaf 0x19e27c4888f) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x1322240c809)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x1626bd578)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x1ae324638c3)) (.fork (leaf 0x1ca1b432825) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x13e26c4b88f) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x15224444809) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x3642e85b0b416628849032) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1de33c4784f)) (.fork (leaf 0x1e61d439863) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1e638c69873)) (.fork (leaf 0x1d22e454889) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1f62fc5d83b) (leaf 0x1518f2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(start h 2 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(low h 108 [107, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 89 [90, 91, 93, 81, 73, 25] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 93 [95, 125, 29] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1a631c61883)) (.fork (leaf 0xe619431823) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1422744681d) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1ba35469855)) (.fork (leaf 0x1021fc3b85f) (leaf 0x129822))) (.fork (.fork (leaf 0xe214426811) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1a233c6588f)) (.fork (leaf 0xde1ac3384f) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1f63d4798d3)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1f636c6585b)) (.fork (leaf 0x1a625449883) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x7a0d416825)) (.fork (leaf 0x1722d454839) (leaf 0x14e86c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1b234464889)) (.fork (leaf 0xe21a432829) (leaf 0x11d88a))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1d239c728a9)) (.fork (leaf 0x1822844f899) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1b235c6a859)) (.fork (leaf 0x15a2744688b) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x5702e)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x15ceb2294))))) (.fork (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1c234467891)) (.fork (leaf 0xea1cc32855) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xda1342280d) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x15a2ac5288d) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1b22644b889) (leaf 0x10e615428))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x2023c440871)) (.fork (leaf 0x1822f45d89d) (leaf 0x181efc2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 94 [93, 96, 78] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x118a2f)) (.fork (leaf 0xd619c32863) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1d239452865)) (.fork (leaf 0x17627c4d81b) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1141d3)) (.fork (leaf 0x1021e43b839) (leaf 0x1288a0))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1822c456891) (leaf 0x1458da))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ba3346284d)) (.fork (leaf 0xda1ac2682d) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x10210418821) (leaf 0x2023c4768d1)) (.fork (leaf 0x16a2b4528a3) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1be36c6985b)) (.fork (leaf 0x16224446889) (leaf 0x130830))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0xba1540e815)) (.fork (leaf 0x1822e45b899) (leaf 0x165ec4586)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1ce35c678c7)) (.fork (leaf 0x1ce19c31847) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1ae34c63857)) (.fork (leaf 0x19623445883) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x2023e460881)) (.fork (leaf 0x1ea2d459895) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1a233c668c9)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xd216424809) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x10f1ab) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x16e27c4b893) (leaf 0x10c611266))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xba16c2a853)) (.fork (leaf 0x3e85e0bb1642a84d03a) (leaf 0x17aeee2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(bitC h 40 1 3 (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 90 [89, 74, 122] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(bitC h 20 1 1 (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(low h 93 [94, 89, 85, 77, 125, 29] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340680b) (leaf 0x1ca354628c3)) (.fork (leaf 0x1c61cc35863) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1d239c638a7)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1b235462855)) (.fork (leaf 0x20220430841) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xae15429813) (leaf 0x2023f47d8bd)) (.fork (leaf 0x1762dc59893) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x19e32c6384f)) (.fork (leaf 0x1021c43786d) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x1622a453889) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x16a2744a893) (leaf 0x106605262))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x1622b41882d)) (.fork (leaf 0x17a2ec5583b) (leaf 0x16fed829e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1b63346588b)) (.fork (leaf 0xde1ac3182b) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1c22844e899) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1b235c4c859)) (.fork (leaf 0x19a2744680d) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xb215c29817) (leaf 0x640a813024043084)) (.fork (leaf 0x16e2cc4b837) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ae35469893)) (.fork (leaf 0xea1942a835) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1f23dc798e7)) (.fork (leaf 0x17a2b45288d) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x13e2744d893) (leaf 0x11161b268))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x1ba3544e895)) (.fork (leaf 0x1fa2f45d89d) (leaf 0x1887092ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 38, 70] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 49 [53, 57, 113] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 93 [94, 85, 29] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 91 [89, 75, 27] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 94 [93, 78, 126] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x2bd)) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x1021842f821) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x1b627c4d893) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1e636c698c3)) (.fork (leaf 0xee19c2b837) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x1ee39c5b877)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ba3446684d)) (.fork (leaf 0xda1ac3284d) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1c62cc51883) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1f63746d8d3)) (.fork (leaf 0x14224447889) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xbe15c23817) (leaf 0xba1340e80d)) (.fork (leaf 0x1722dc5a899) (leaf 0x164ec2298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1ee39c53867)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1b235c69897)) (.fork (leaf 0x1922a444809) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x2023fc60881)) (.fork (leaf 0x17a2d4598a5) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1e61cc31853) (leaf 0x124818))) (.fork (.fork (leaf 0xb212423809) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1762b45582b) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1ba3544e85d)) (.fork (leaf 0x1ae2644b893) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xea1942a845)) (.fork (leaf 0x1f62ec5589b) (leaf 0x1776e75cc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(start h 6 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 90 [89, 94, 82] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 93 [85, 77, 125] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xe619c31843) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1de3a473867)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1ea35469855)) (.fork (leaf 0x2022043f879) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x102151) (leaf 0x110a1f)) (.fork (leaf 0x1762d459833) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1de3446788f)) (.fork (leaf 0xde1ac2782f) (leaf 0x122814))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1ea3cc59873)) (.fork (leaf 0x34c2d8570a814e28843026) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1c23746d8d5)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x1318b2))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x620bc1682b)) (.fork (leaf 0x17e2f45d8b3) (leaf 0x16ced229c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x19e334658c3)) (.fork (leaf 0x2d03a03c0690cc19024028) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1c22844f891) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1f23646b8c9)) (.fork (leaf 0x19a2744888d) (leaf 0x12e82c))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x79072)) (.fork (leaf 0x17e2dc598a7) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1a233c48851)) (.fork (leaf 0xf21d42a835) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1da2b45582d) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1722844c889) (leaf 0x110619268))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x17a2b44e88d)) (.fork (leaf 0x17a2ec5a83d) (leaf 0x1857032aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(bitC h 39 0 0 (by decide)),(conC h 7 (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(low h 83 [84, 81, 87, 91, 67, 19] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 93 [94, 95, 89] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(low h 52 [51, 50, 60, 36, 20, 116] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 91 [89, 95, 83] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 94 [93, 90, 30] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x19631461883)) (.fork (leaf 0xd619431843) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1422744d895) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1b235469895)) (.fork (leaf 0x102a03) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xe214426849) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1e22c456831) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1da1b42682d) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1ee3d4798d3)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1b634c6585b)) (.fork (leaf 0x1a22c448889) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1722dc4c839) (leaf 0x168eca29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1d232463889)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x14227c4e891) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1962ac45883) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xb215422815) (leaf 0x85)) (.fork (leaf 0x1ea2d44a835) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1a233c66851)) (.fork (leaf 0xf21d439865) (leaf 0x12589a))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1622b45588d) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x16e27c4b817) (leaf 0x10d613424))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x20238440861)) (.fork (leaf 0x2f85e0bb1642a84d03a) (leaf 0x17e6f52a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 92 [91, 76, 28] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 90 [74, 122, 26] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 10, 90] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 29] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1ca354668c5)) (.fork (leaf 0x1ca1d432863) (leaf 0x11a804))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1de39c718a7)) (.fork (leaf 0x17e2844f897) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1ea3544a855)) (.fork (leaf 0x14624c41803) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xb615429813) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x1e62dc59893) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1be33c6384f)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x123816))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1f63cc718b3)) (.fork (leaf 0x1722a452889) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1aa2744c895) (leaf 0x1328b4))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1f62fc5d8b3) (leaf 0x172ede2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1181cb)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xc4581300))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1e23b4728ad)) (.fork (leaf 0x14227448821) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1b235464859)) (.fork (leaf 0x11518d) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x12620c09803)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1b635469853)) (.fork (leaf 0xf21dc2b837) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1da2f45682d) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1ce39471863)) (.fork (leaf 0x13e2744d81b) (leaf 0x13583a))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1fa2f45a8ad) (leaf 0x18bf102ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 93 [95, 89, 125] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(bitC h 36 1 5 (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(bitC h 5 1 4 (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 94 [90, 86, 126] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x307c464443d8fe2109a21cc83f15ca287a21bc25316d510c62028310849f093c5b5442f921e0a6a213c9bd0c1218ba212cb6701fa12a40b34423854e1cc434b869088332bac567441381ea0852208c3ab074e0a72207ca9102d705ac5b3440d95ba2bdc203440b8f420ffa204c8cd18362342203cad518562b42202ca0714120a6a1ffc8dd11ae0a7a1abc96107fd0d561aa8357052d0ffe4b2829e87f31424044820a87e32f0c3b043ef907a299451043ed867e0cec14b43d9a006404a172c2e51c990f4e1728e4a877f0b94724439785ca391a1c9c2e51c890b3e1678d5e87230b3c6ae438f859e356a1c6c2cf1ab10e2e1678d5685ab0b546a8438985aa353a1c3c2d51a990e1616a8d4a87070b546a442d985b234ca1bcc2d91a610dde16c8d2e86eb0b64696436185b234aa1adc00b1a450d661748cd886a70ba466b434f85d233521a1c2e919a50cbe16d8cb685c30b84653432d85c23292171c2e319310bb61718c9685af322417682d718f50c5e1768c76862b2d7c2bc431395d6170c3b043119602215c529430f87be0f32186c61516521f82184c34b052d0c16336866f16f50c0641d8a6510d90bfe15185bb11fa16ba178ce5f10b23982172ce410002390a0b3c16716cd0b7e179804105f50b766578cb100fd0b6669382a71a510b566a28d4701ff2d9c07f42d39a6a2eac69b42d1825e2d9a167cd53057a3552085cd171a2a2e94679400b80163414689400b85e2042c1748cdb05ce33341728cbd05c232b416982d105aa0b6416e82cf001640448078c3c8017002c62542cf859e316216ec2dd18c50b6616c8c7085ab0b5464042d185a23242169c2df193d042e17482e705b60b841718cef19e2337c66c8cc91996330465c8ca719320bfc16b82d318f231ec63a8c690216319a17fcc890c8e3212178c2e905ce0b6c6808d0319e60bbc6758cd9199632dc6578b9919610bbe6798cdd1746337a176c2ed18ca0a8463342ed85a631a2174cccf05763342173c2db05ca32ea16dc2e705d20b6c16b82d3191632346428c7918f631d4634810918cd0ba61718c9a85cf0b8465442e585ca0b8c16f8c9c85cb0b8465542e39926000c64a42e199420a8c65142df85a20b6c64742d185aa0b4463f42d585b20b5463742d985ba0b6463042dd85ba0b7c807900d18750b7e0058c4885bb0b3c62b42db85a20b5c63e42d185aa0b4463642d585b20b5462f42d985b20b6c806900b18710b6e0058c4685b30b3c62a42d785a20b4c63542d185aa0b4462e42d585aa0b5c8059009186d0b5e0058c4485ab0b3c62942d385a2316c16982d5200e401461942d580163102169c2cf189d0b4616882d32012401c61a42d38016310a168cc51059f2d84626400b96ba30fa004c00917da002a166c00917d6002a165c00917d2002a163c00917ce002a161c00917be002a003c0091792002a002c0051716001a15ec0051712001a15dc005170e001a001c005170a001a000c0011706000a153c0011702000a151c00116fe000a150c00116fa000a14fcb6316be2dda14ecb6116ba2dd214dcb5f16c62dca14bcb5d16c22dc214ac00b16ae0022149c00b16aa0022148c00b16a60022147c00b169e0022146c00b169a0022145c00b16960022144c00b1692002213dcb45001509e659c800a84cb2cd400542479626002a121ca97001508fe4338006847b2194003423990c2001a11ac85f000d08be4158002845b20a4001422b904a000a112c8210005082640f8002840f206c00541fd9032002a0fbc6c7000d07d6360800683c71aec00341e18d72001a0eec6b5000d076e346800283b31a2400141d38d0e000a0e8c68500050736341800283971a0400141c78be6001a0e2c5f1000d06fe2f78006837317a400341ab8bce001a0d4c5e5000d069e2f18006832b178400341918b56000a0c6c5a70005062e2d28002830b168c00141658b3a001a0b1c599000d05862cb800682bf1654003415d8b26001a0abc591000d05062c780068273163400341138abe000a087c559000504362aa80028217154c00141098aa2000a083c0070a9e0012082c0070a9a0012081c0070a960012080c0070a92001207cc0070a8e0012079c0070a8a0012072c0030a86000206ec0030a82000206dc0030a7e000206cc0030a7a000206bc0030a76000206ac0030a720002069c0090a6a002a068c51b0011031628c80088187102c00440bf85aa001205ec2d3000902ee168800481730b3c00240b1859a0012057c2a10001026e14f800081330a6c0004097852e002204ac2930011024e148800881230434002408f82120012046c1070009021608280048107040c002408182020012039c0dd000101be06d800080d70364000406981ae0002033c0d500010196069800080c7026c00240618132001202fc0970009017604a800480b7024c00240598122001202bc08f00090156046800480a701a4000405180ce0002027c065000101360318000808f0184002404580be0012020c05d000900ee02c8004806f015c002402b80aa0012014c0530009009e0158000804b00a40004023804e0002010c0250001007e0028023000d00760028021000d006e002801f000d0066002801d000d005e002801b000d00560028019000d004e00080170005004600080130005003e000801100050036000800f0005) (q (ReplayFast.packedGroup 6 0x38e218bc317071e0b8c69e8386862f04946b442ed85da0e341c283751a750bb60928d6685bb0d0c2f082dd065a0bb418b85ec8b5f3ec45488fb28aa708742a940df854e04a407b80de8b57000443c8853105d0b9e5b5812105cd16a615185b50b5d157615185a88a970a8c2fb85a88a8f086c074855d0aad151615085aa89db0a9c276406d854601b229dc0f50a95148e5308a630a8e1512161c2c312f227da260c6010a7512ce4f784c086030a8c2534009801212ca002c00506010bfe30d872b05fd09563188bf70c6d09465b5825117660952166c3e5059a124c29146bd82922e9c0a5446f88de2daa04ec2bb0139001e003881c8d77000441746b9858e2a6a165c2cb16351ade002886c8d6b0b3429146af8fb62daa356c7d716d51a9607f8b630d5d0a9600082a48b43000c2d0469d858627da348c2a701bd105616184148d1f0af4364402d854200b20b6c16d16cd044615e811082d305a45b3468d854e1a4214cc00705311a2e1668b3a8d131f745b5468784aa2daa12bc25716d51a1615185ae8d071f7c5b546818fb22daa295c7d516d50dde004852a85c70ddc1718d1f1a2a199468b42e39a0a0b8a33fcb6b0fe214da33ccb030e721642339c7eb0b8618ca337c573096919b65b380f502e605c232dc33108220dca323c421052d190e004852a8c7725e44c08b7a8bdb17b464342e385c634322f2c5e51fad18ae2f28fd485bb0b7465945e18bc2330a313c03d008e0bd2312ceaf06363ac2310cde90f2637aa30fcf0112ce3c0a05dc2f301760bd2305ce2705063892301cdf71bf237a46f58ddd178a37522faceaf11be3ac22f9c3cb17420f522f8c2fb171e0bda2f7c4a908f115ee208856186620f7c1b8416f82de2d9a1bccae315ba2dea1adc33107a10d4e287820a865f086410942ef96d6048412f825685d32cb42bd428390222dac14142e796d6099c12842db8bba193a16cc12104a10b56078826f028d0b4e1508560859f0ea41d28b7880170b4c1bc82cf05aa0b846a182d906a60cbc00582db05ce0ba46918d2505de0d6c66f8d170c3e32c21adccb719960d6c66f8d170c7633021adccd9198e335c6768cfd1a0a343a197c32f19ce0d6c0858cf886a70d6c085835319fa34440058d2486f304946b642d39b0235fc1bc82d31ae10de61708d3f07120e441a7c1251ad50b861bc834f05c63444170835319fd0d3e69082e31a0a3432171c2e119f633e417782d719c50b8616b832f19d10b5e1a785ef0be20b8417185ed05ad17c616e8cb48bdf178466245ed9906162c64245eb9c66001c71a45e99cda001473745e79e7227bc79d449f9f4e127c7d445e59fa62ba47e845e39fe60b347fa43599ff600247fe4353865e33b41ac85e105ce3322197c3530bc60b7419745e38bc2331a092cd61024a358a2f0ccbf011633022efcea91d7a3afc7578eb11d462f4c74d45db86660ab41b845d58ace18ba2e4c29f05760a72227c41f0562113a2e3c9c713822dea157c001055d08d646988cd046a161c14f45ad91c216b2157c2af054917162de87608b5b239c14f45ab8bf2159c2b045a9920616e42d745a78c7e18ca2d2c0ff01161de410545a38b7e0a8c48185cb094d167e5118c19144916762cd87a308a9166e3d287a907fd166619583210539089e24f82de8447084c1058087053a089c1118b788b2f00f419582f48b2b02142c9c087053916465668c2715a90c261a383088b1f018c02f81ec8b1b048424b814885a30b443678b6a8b07194c0d385818cbe0a7a2a9c2190436087c14e831d0aa62de22bcc19903360a5a2b2cae513f22b5a2afc48909262de22aecb9b03e1156e08c855981d205cc0a64557843603a40f9455589de087c0f7455389120c7c17d406d833601b22a8c43508660a5a2a7c48b092a2de20d3c653034e193a2a6c4e7083a13722a5c21b042502161058211010a152610e829c8a8f19ec33e8b7a8a8b299c5318a6114ca0a7c33a867716f5150e7c48a691f1515060f68b9503e114fe4eb89e316f511fe284847e8a7b281423c453b8b7218ba29cc71b0e2e2dea217c911085d14de5b586cb0e821f5a29ac875053514ce25c8a5c8a633f642898fda8a5f2dac40587390fb514b63f887d68a5313dc1b444b196ce103c2588527975a05b2292c84d095629ac5368b7a8a43116c566451f9b3a36ca28ecde9044237aa28dc6610a33198c25c451793ca26b228ac6ab0a0514465f986588a1710a4282c4a908f109461288b6a8a072c0c202850194ae306c52d44fd89462de2278c6cb09db1a6434844e388f22f8423e44df8c7a191c31b44db9f760b1c7de44d9977e094226bc699053511765b5828108b9135678083ad1e05134e5688c1515ad13367698ee889933d1c1618f48897b3f7425e44c193ca0d241e544bf96d6182459487da88eb11d47f344bd88ea3f9225dca6314c22dea25ccaff15ee2dea25bc90f08e1094e5b582531776093a25ac7f10bf618c2259cb2515fe203c5a344ab94aa30c452c44a78bee16ba252c69f053d12861b68bcf06dd11fe0ce84dc88eb3f841658fe288e31d0c3a0829a88b7243422d446f8fb230543ef446b8c9e2ff432844638e7e1cf414d44618fe217ec317445f97b60f3222ecb6b0362093a22dc90b053505c60b88b6688af0694128445591b2236c5bd44518c5e2ff431644479196) (ReplayFast.packedGroup 6 0x1a4c346485d93de161c20440cd8e0e1cbc3848f210e160e5c42e40c79a2e345406380cd0539219e346829a90cb3be478748639e1e3c82430ce4f05723942127c12d049d217e1f183cc90bb1c447b0884b10b73dbc428cf811f21212e38f85e708ea1b3c1a784bd072121260ae81650ca11e3e3c7829e908b371c6ee48438b6e1a12420ca1f03ea289a41cc65917f6194a417c56f0cbe18d2416c65d0ba61952415c9c90ae6170c3fe862e905304b423c482791da23a45bd48258cba16f431947998f161e62102c201040a059a411c0a1014a0a5a410ca9108f9207e4d889bf0975207654884af1191206e41c85aa9033125c01f82f2902f083c5d68210902b1dbc0b74813952211f23bac4e70ee90ad615a83a706e1204605d87510291141608c8504901b1d0c2b5834b08e1169e2dc85a7060120162958c090d5d200e2b482d28fff01c42bc829700ce07aa3fdc27304be1aba3fac21b01ea1dea3f1c77116cd1f7e08e82968fbb148c3c5856d04a91f6e045864e8fb32dec25d8a7f14451f5e41888450d751f4e403880f09751f460d3865302ca1e2a3e5c28104b11f262858b668ad71b34365829a869715ac16940718696028403847bf85ea2f3417c47bd843a021c10747af857a10423d6c6150fd619742de89bd0c651e960d481bf0ca91e8657a883f14411e7e36584ec8f3b16fc32e86328f370a7c1ff884d11a51e665138a2510761a8414f423d944a08f450f479793f627f414d4795906a1aea3c9c48f0ee11dce4fd87728e93029c3a447918a12144c566417d82fa060c208478b94ca299c14f45a98b9616a23c4c2190abd1e1e41a85aa8f0b0a0c14086ae8f0705dc3c0c03d0d791dfe5cd836e8ef7084c5ce82148a4f2d9c293816a8eef13ac3bacae9159d1cfe052873e8ee720dc2d5477188f62ed42414647883e191a3b7c27f050e2de23b5c8070fca11ba3b4c2ad0549045e01880a5022e00b23b3c2c905491d8e275807506d106d60da81b3052d1d7e01a874c8ebb201c3f186ae8eb705cc0bb84108eaf03dc3484755893603bc3a9c145175e051a3a8c17302ee0a723a7c07d06d11d3615b849b05e51d2e44b889b143d1d261408267022a0962038c08900e201b23a3c03d02ee052a3a2c26f01c6051a39fc033026200b239ec60d0d091cee5008a03053508be50088510d7508ae115822f14a51cbe78784d48e473b7477b46d99dba3bc2363ceb51d951b161788e9e8d873a2c74f45eb9d163a922f4c5eb0bd11b066f78e048d7f37bc70546b38716376230dcdc31bb1182e6e18dde87070e0c6d94125824a363a2fbcd751b1d17b60928d888bcb35d46c4439387261b1c76f4393870a1b147664385865a1b0c75b432d85e2182c75042f185e20cb41c283931cad0bc61788e8c865b178c19686c11c39178e2f086bf1c0d17862ec861b1be117661c585f71bb50e2e1c585ed1b890e2e1c185e31b690e0e1b0838b1b3d0d8609283831b1504961b081251aed172619588e511de0c842e444a7921a16dc15187330bb2129a28ac0db01ae1452278c2a714061d04278457f93e215fa26dcb2f0d650b5e16b86d885db0b5c68482ed0bc234721b0c2d706c2136c685449f893e1792364c6c90bc91b4e24f86d28e3f1b24369471b9f0e3e5a38ccf851f2d1c5e7c38f948e233e147ca470d9ec63dd2385cf631ee51c2679283be8e0f3bfc78a47059dfa3c52381ceff1e251c0677e8f128dff3b4c77546fd9daa3ba237dceab1d811be67568ec08def3ab476146f5871e3a5a172ce1105c91bce70982e48de3379c6fd46e59bca37ea370cde71bf91b7e6dd8dce8017002c6d546dd801636a236ccd0906c10b5e36c82d719c91b666708cf686b33fac1ac43919fd20d621c4cfeb1fdd0d3e7f48fee85c30b846c9431785c23642005c2e100163652171c3171af10b8636c834f07220e2417182e11a811b6618b8d7c8dab0c5c6bd43599fda0d6223acfdf08e917967e785e48da73f342f2462b9f9618aa367cfc90c55127e7d2849e8d933e8c24f45b59f4216d22f3cf9f0b690f4e7cd83d2877f3cdc1df43979e6a0e5a264cf330992179c7a044c989923d3a363cec90d8b3acc361ce9d0c170bc4744438f9cba0e3a1c6ce5b07190e1e72c83868bd339541c242f18726182c2f48e5305e2398a2f4c5e91ce1182e73d8e7c85cb388c17243759c420dd21a1ce1f068517ae70d832c87271b041c985eb1c32182c71445eb8bd638da360ce030d7f37b430dcdd70bef37042f6cdb10bc7366c1c5cd87070704946b943619a360bb2092c5e1024a0e2c1c18d391a320d82092c1251ac9178668384db99c233d216ecc7505b90f6663982dc86b30f641ac85e31ff10d661ac900087b30f6426d85e31fed136e1ac8ffe893f136c7dc849f1f5d136e26d8fc28b6b16d47db849f1f5916d626d8fc087a70f4c7da849f1f550f4e26d8fbe877f0efc2f38f44877f13247a94397872e179c7a1439789923d421c7c38f072e0bc473543978bd239e21c7ce7b1d090e361c6838f05e239a21c7c5e91ced0e3673d8e82870f0e1c1c682f11ccd0e362f48e74870f39ec7404385870a0e1c1788e64870f17a473943859cf639fa172c2e5070a182c71843858bd638fa1bac3d306ea182c71743758bd638f21a1c3bf0686182c71643438bd638ea196c397065a182c715432d8bd6))) (q (ReplayFast.packedGroup 6 0x8ba4d0c72b0b761cf23b5c76b16d51e1e57289f9159d0cde4fd878680db0cdc044807500d91c9621587688b9b23942cc88ef1095106e48789a082d305a45b3411f8146047a164c7250b66173434242af88360d1c16482ae8c8712b41428642900b20145b548f98e56172c2d9873c8ee723e43b945f78bd217da55fc01b002a1042557cb0115ad2a965758ad2954310ac2168296953f1cb45674a9d81560f3254dc2cb11612a662a882a4952f1cec5684a9591ea2c0444c4a93891e11ea53dcf21072d29e624e86b494ef098c12d8b7894eb02ac14b45758ae615d41794a738f161a845104a718d361a32536c28101ee0852535c9c30d39297e36a870a949f0c941948b78949b0d841c1851f10d6360a02bc05500ae07ba524cf0b148b259c78e84c894871fc4340406180be018c0f7405b80b601840f74a418c662fbc31a4a3f95e21a2a340c68118221ab2431cef910c60e5a194ceaf06523ac2192ceb1064a3aba43bceaf17a63ac229ac8770a6928f64f289b7135928ee0a78b910299286e05f829c943337746f9485b92c6216a50ac039141f05dc0a8454984361522484c33d09d61372482c90512120a6a505cae71275153619a85090a992816580856493ef0ab417e49f58ace0b4a4f9c9bd0ae618c24f8c3f7137a0be24f5c0e302a11e9e6f487a71bd5064e17b8bcb05e9063e0c7819316f1189e05d86270539279e7878f911e423e041cb89e392c63dba4efc11d135d1fb63f68a810d1527665e5836c93af2dac30e89c093ab03c450e49d387ea01f41b6452d96d615ac29649c181b203544e08b6a939f2b944fc89b893971fac2e1862e935f125c4d749c18fd215ac35649b99442300c51349b58e722c0c56c49af807e051a070c0e10436150242ac8550d7526965738ad89343280443a499d81c609bc0f5499b87ea20624cac2b9106e0da243ac8750f29184e14d873b0c25019603280de887b15cc21e498f93f22c0456c498b8d5e0a0c0b8498981e2052a3f7c7e90fde05224c3c4bf050605aa4c1c36d06e201d41568296930301ec1b6497b9d363ae475d89798bea3a1c361477f96062b322edc333055a1dfc2ed45818cba16024bbc2b7091e0bca4bac147011a05224b9c65317f2195a4b8c1eb011e07ba4b7c2b305f51da619982c90ed125b6682810a92930fb442f48f78c221b342c4834a86cf23dc1b3493180fa252427b88f797aa0da2479c33509d60da2425c2bd053d16be4e289d116f50f662d78f830e3624c442540cd8b5e23cc47b8ebf1da23ae406642e387b236145b38d7110d60b8c6c68da08e1316bc42546c98b5e1b2236ac8f30e110f4e2d783d2899323cc26445e987b21b52178c8610bd10b761ec886105ba0bc4752438790c20e1a2f0c3d905ba1784705438d90c20e3237ac8610de90c5e1ec831692d70f64171412585ba0f6409242e187b20b821c9c2dd10c20f641c98ef0865b0f6443082dd06591b1616e83d910c21b12359c3d905ba1aca2ecc3d905ba17621c2c2dd07b221841c28eca8bdb0b741ec85ec8bc70f6416e85e292d30b741ec85e11c090e0e1ec82dd07050d861ec82dd06c1042e1ec82dd02150e2e1ec82dd0716377a36fc00b0dbd1c7e2d7871e893f16bc24f46d38b5e1b4a2dac5af0b69179e2d785e68e1b23dc386470b91ee1c2a1cbc8f3072d0efe4798f27077d259e47b8f5e92c723dc7b049618c02181414d412b93a21a2a07dc0fb0d21049e093812b052d04de15b83df06620da209ac135026e0a5a24dc49b028e00fc02184508f5714746fb47a78f561e9c14f495f853e1e2c4268a5892b32a4423c495790a606b24a9c90112060a6a4a8cb0311332b9444c416982d22ed40b84755807e09bc3aa494b8662104425045c99d5e172475847bf80661efa4a4c07d09ee0d9a1adc3e306b5251e1bd837d0415251668b86651a29250e66e85ff19bd0bb676c84d505d925063c589f90a0124fe04585d70a2608423eacb6b0e722dac297880b18121f5249dc9f90f16289249ac73b0dba0a6a499cb6b025a0a0412b49318a863e42497c83d053d24b616e83d91b0a0e0a492c47b17ca11f248cc87b122f27744d6491580ee08740f9491381fa05ba478c4750d9e12f447848ff8a02215c25d8a8f14a523f643788730535117e1f383cf88be0f3a36ecae5106e287a005c3d90dba002c6c1886a80170c5c00548f79eaa27fc7ab43d99a6a03c469b42dd87b2010c16e48f39e560fdc79448f19fe20d62470c0310922231e0778146918b029c42f411f823e22fa461c3fd07ad23061f183d68c2720d450f460f8c1e184c14d48bf806200b245ec6550282193a45cc65f0ade20bc45bcbf50c6122c6330866316f522be03f85c3094122b614f85870b05217632e85d10ca900be017804900591e6e20089ef07fe21743cd48ab89521212452c5d70601228e3fe857308a119a601a802c8b431774235453993da0c144ed85390b41199e334866716f52286248847a913f10042f940cd9d9e3b9c77c80cc913327e4568424f96d60a0412741899b2e06246cc42ed9dc20b5e77a8f0a82170b5c08582ec90ff032414c487d9d1e3a8a38acd970e2a3662436c5890a8921ae6cb817b1b310ede78083b71e0520ce7b68f7c89d336fc6e341af89d213720d6c8330d75068e0d681af052d06860d081a3052d21a641f8a288d27) (q (ReplayFast.packedGroup 6 0x1fc40f84c0b820a040c2c0865917e62172601c78b14ba140442686a9053d3006354850097f70aec14f4bf986620c3a5fac25500862f4e5e48bd30c652fc62568bde97df09cc12a4bc597da1b1a303c6070ad218ba467c8cf17e6234a5abc58910052cc6472829e9287199414c46cf8d9e12f237ec27304be1ab2362cbc5128633cc68289450d8914c659885310df92cce2988b56949b2f144a18a4c87b314c41ec40cd966214c4066492d978a250c49647098a621c22363cb310d8d0b765e2894316660b722f0c943178a178237fcb310dfd133659884cc824b250c09243939662250c5e28b3307252fb64a18bc50d891ace4a18bc50d6517664a18bc50bb10e164a18b31178a0e122f6c9430bd9178e4a18bc50bc525a64a18bc512d10e0e4a18bc507050d864a183608217250c085451f978a147a1c5cbc512860e2a36fcbc50dbd002e5e2800b1b76374223ac53108e912f629884bc97d72cc47674be9978a36e25f3cbc51b6d2f8e5988ed097bf0f6c5bc83fd07a905d6135817502992e8e5ee8ba305f52f764e485770c5d2f5e3f5867317ae09525edc5110ca9167642b8a5c88171674205845497b317ec2c0863897470fdc5d1478f8f1a1e3a5ebc04317a70fdc1794a3b8bf627a441688ac83ef07840fb8a5891e30f9c40c432d978a2cc44a1832d0d8e2f341c247498a621b4c47841a383461d22020c041007610520f8c0e9147602440f84bd1978a250c2f6851f10d51afe35f8342953f2b9c54f4339867223ec1b74bcf95a630bc59c4aa591f62a925a6c0ef16992f3643b8e9a9797378c301417f85060924357417d82fa05fc167477589ce2ba43ba8c3115a52f263198bf10c6d2f1e56a868b09712f166d6819f1b5d2f0e24b87708f5737546f087aa9783029c1f383cc977f00f417a4bbd8a1a0dda0d7c509035d2eee323847a976b278c7c04bb390f221ec14d4bab820a04043c547df94ca289a091c1230fbd2ea62a38b9e974b1b041784ba3808618ba5d0c2b705f52e7e2a4829d00f607ca5ccca6513710e861d08b9d074508a66f482291bd52e5e6df851d1b8e2862498c3f5126103ae075814a972b051c0788a20971f126423e4b8b883a1e4a482c29b120a1aea073c0e701bd2e262a4877a970f250c682894506c12e162a4821492db250c4b64b419b9237745a04b8392ce3a9a5c0c089073106be20e8349035d2dfe394872b05352df60908b77892e11f25baca59183a296a583c0f101de287a16ccb6b04be2dac0d282d892630adc498497f8c6a18cc520804304e6051a1edc3db160d212e1d9897f10952dce75785991d612dc61a18df31c112dbe7578b6d8b9a3ac25b4c09105392d96035820a96c729147b6439b87322f541cd4b6185da2912181c30305ed2d7e0cb825686e30da402f837086872ccc1a142f196660bc21bacb3306e91bce59986f285cb2ccc172432d96660cb2362cb330d890e16599838496bb2b6c4584a3d8bfa28f25adc29d08220acc1b74b598bfa26f44d6484b90960a7215fc2bf0549020e041808102992d5e7bb84c91f021c6c38485431f212d56028805304152d4e1ef833107ad1f2e12f87ca96a327242b9862e90b712bc27146fd9d1e3aa42ef86f71da21bf477287011df2297c787871114f6216c384441991f610625a7cb29120e2b3230fc61f1dd913a66fb86030c4213a25a6c4f703d52d2e5748ae703d52d2624c848f0b3d2d1e24b812108f52d165b58933173e093a38ecd970e3a36625a1ceaf11de3ac25a0c51d1be5287624c848f1439139627286b494ab294c6168a54967f2b944c744ed940613b259ecb2913691cce10f821916f11cc6398873305352cee355868c96730d345664b378ef6086c2ca4b3595f62fbc3ce42c38cee0b0a599ce1704e63852170c2e11b0a3632598cec7069a3b12433c73b10cd2cbe19e885e965b1a8c41f8b2b943a2c9e6168a1e8ce32ba4572836c8cd719ac338829e812b07ac04a81ec89872ba42618ad481f7066421680fa963b01f413781eb16372ee40f44b198b120a6a05cc0b101720dba308ca21182e2892306c60d0c220a6a0bcc17902ea2de258bc5b90d0901864f789dd07a9016e14e854900f6015e02d806100ae027258ac12d04b12c4e1ef82b705bd13661988401160910de6b885f71b42368c4358d830bc9099e5b580a704ce2dac26c84368f97065c3e54b118bf61f82587cf0b1e1a187c77686d8961b148c12a4b0987be0f52583c3e516f12c161ef83d495fb029c22f4afb8b7e197431a492f95ca1e2c49d89cf0d3e24ba57cc42b085a29d2577cf8f0b69061e0338a7482ff05fc0c3841093670dbc5cd83708de313d435a46e18de21b846f48deb1bc237545e2496395ce287a430c9b311f626b20dcc631037218ba162c00f00260c241628401073120565678c1315ad1f4e0b2815d0cad1c363e987d08e172d9c1d483a50eb6205229cc5870a711b5636a870c877f0efc3864387877e1c2a1a1c343070d0c5e18b8da485c30b846d3470d92c61c32264c9631ee10e3e2648f071e3d0e361c68861071e3a6256ec38d1d29259e1c68e92899313244b343979e460e5a53ac0a914e929ce07c8a7293a70984053812d0f951d3e27b874e80d32ba44e9406580d201924abc86f12ad2b262fd88070cc2194a40dc9fb10351f2616887c88ebb1d745b5422f9216) (ReplayFast.packedGroup 6 0x13442658b67095e21ac25184ad1d3614741c98b010622215c64f80ff14ba078c24e88b310ae2c041ab48b3991a31dc66243939dda25b42fb8b811b8e378c30186f511663a1c6b8896b05c2002c6df8dcb0dc221ac2fb8b811b8e378c30186f51dda14742578e9b092e1e0c2568f99167a2ca443d88791baa11c45cb8ad906ea2bdc57f89671d4e1bdc478849d135233cc6c283b50c361afc74785df1d461bfc68289450bc61b0c5f58c891df21c1c39783870e22331c6ff832d18aa0e5c4f18f811f22179c24f834f072231b41e98f8f1efa3db466482830a7616540c7838f19620e4a664cdff165221ac24b8e871ae21fec25f855b0fce1fdc0c7838f188e0e4a459cf1711e217ec6638d05149a33cc6ff860b0f0231844b38e8f1d4e177c75186f70dfe22cc6ea861b174a1b0c5f58c891df21c1c3978a5f14f61c444f18f811f22179c24f834f072231b41e98f8f1efa3db45228c551b0a0e12459cb031826202c64f8c3d0a2222cc3bc8a54998f29d46574cc584260a0c51d435186a200d42a84cc3872e2142641ca7509650d5e4f485dd101625741ab88499092320a660cbc316cd32fe2548b66997b2dac16c8b47086610d453a466b9a2e19ac68a4cbb939215a44e54cb98216179265bcebd17d132a6275807d03dd31de10f831d18ed1e9e6438beb16861b0c3d38ba498bb04546544be399123172305cdbf1b8e182c64841e784de079c4d74b579df63c3a379cdbf0bb22e9428e431d8e660c8c18e45f990e617e45ab438d8de60e32172c2e507191bd637986f488eb0b9437a438988ea0e221a7c475069d1bfe5f186fe99132f8c7734be997c63b9218bc31717d10b861708be886eb383c1ba4be79b462f9a607c9fb181d06be0ce81ae94e7040c53949d3832e274a272cc8916d5127624e84e482ff185c0bf42c393860b0a47bc58b0506194a39ac87311ed019603580648d831cd44fe86ab0f3d0bc636082f0996b148c34e84ba9967148c3c585bf179128fe4e68a3e99633abc1908eb0995f04543e5496992d20bc2642c7f70fce12ea61dc1cb0d421a925d1c19d039e084a17bcba305ed2d7e6f986be87d332145a0435587d20bcc01a835518750c7618e8548967f15245d3485d88e22cfa427c0f103d5178619e830e868717841a146a996d6097c5af45478bba2c2c42e8655117a1e2c5ba8a5d0d52213c2c0405b8a8e13ac02d4cad8a123122655c10f053532a65b5825f034a095a653c7011df2297c7878ca594f621467bb8f650a862142651c51f0c151b06359851d0d810ebe1d78414897b278c7b68f811efa3e447c785e709790b5e16b8396971b05345c6814a9943022c32a42e385c62f9a21bc43717cd2fae75d8bea991317ec4058c88990b32546f9462b87ce0bf2063cd171a2a321406344bd893e0f4c23a862b071212f41ac43859d0e25141c24c5998b2296264ac6211ba908fe64a82f084732134467823f04722532627c84d189d29366798d711a0a25145264c9f94ca213452e4c9d82b2082a3a4c107020204144af471b9f021c6c2a18748993713247c04c99808618ba64bceaf11d23ac264acc730d812cc67578eb116862cc24bdc58712e5057e0af862e876b35c45b38d8510d60ed243bcbeb10ee25ea649cea3190d14ae4058617014e14aa648c51d1be5319674d85f518c9323e15e829c991b09fc19747819c1a0dd20c7c18f0f020eca3b3c0ab06121d9a645c07b0cb5322639087eb0d5d144661085810a2113961f284e49437011c50d4b819b422f9a3b3c76714e9138627084dc86a30d445c04c879d722faa642c2bd0cd50c16182878a9907161c4654c818e66205a18ec31d0e650ed62f2851e876309fc14c418f9e023c0c1d983b50762063a608c737182131fe0e2894c98fb2ee4106478d8d52299c350878d0d1d2db675386f7099a3a1c7768e8f0a623a8c1db8b6d0199318e75e870117c6297c77287111df2318a5d3c1ed174e07ba63dc51f1b9131e6045881698ef0f6c5c84c759a0a25141c54c738a3e186a638c33118df10442c9484b9e023c0c1db884a981717446054c6d8c5612f24c2ce911d45212e4c2884a98d7186c5d24c699d722fac7704c67806a1af2632cea30199318e4f387088b270e8c1cf82c10b253186704834298bf33cc68289450d65317677c87070e5e297c53d871113c63e043a4cf910bce1d22272c27109c9316e1e282f297230bec5c882f88bc7178c17848518e22278c428870898b321641cc4c579f1229a47c54c559dc63bd426a8f0a8b37183414d858905a5102e2cd840a805b00cc0164c5384ea0fec27243eb87d61ad2628c6c30d8d313e47288ce989b0f9c1794c4b907a28a2624c7f50b29311e75788271d6115b62b6865f04a9311605a82f2987b304c61e4c43909a23944654c4184fa096c12b4c3f8b020952611cc07184530f66118c2082bf057c3194c3b87ee26dc1e64c39936e18ba61bc9ef184116d62da874882b7056c35e4c358e6607ca348c0ff01e21a42619c9ed13b612ea60ec0b7183930b65b5819712650ece1db829d1e020ecc7814b3f91ea2cfa612c58b02e1308e08081051805308642e88ac983f04044564c1d816a051a60cc21904292bbe7c88f7d15de1d22609c0f90206300a608c5b911491f7e41e87de981f20dc42986ba981b144c284856481f7038c07d41f184e6)))) (q (q (ReplayFast.packedGroup 6 0x32fe5728cbe9a1b11c43c84d0b825a11f2684c0ff14b10d4e07e8352891b1cd414d4389891a09d41c44cbf8e762b3a59dc40516752e663f88cbe84770a0c11d483d907a2e62683c51b14fe2bb2681c4f5059934064058739162133fe0cf81970a5933f62388ace99f713343804cdb950628fa27dc19d09f6087c108473790161cda4e3c7f3138d1cde39b8804964f208c1e64aed8d3e299c2cf491d99b62bb4593475781e21d5a48dc91b123a26e2596caf5165933e61ef89ef07a912963c58a250fbe129261fc7f1187d10663968b2908312cb65428b2c99ef12bc5bb4cf58e5a2bac6614cf18ca6069c18240578a92015c14e40e78332039a328c65717fe1942677c2970af2039a673c7f119cd2c463f88b1094072a1434c8a03087133b62bc877a99d72ecc51e4ce9825a1212673c9610d5906060c0829c98330a0c1408ce495c309fc60c49c7938e2b82502c8f514092b8658f8ae10d1533963f885fb08dd2c9e4dc8a6319b528765938a1c99c70b2c5bd4ce185a2216a667c131199d08ee07f8166846f08ec11b829c842f03d410b4cdf90d62e0266ecf990bcd01de34f8a671445015e03b805699b71f6454187d915e2287a66cc0bd0a91335e3c589b8860b2984531830496ef04645bb4cd58fd22dfc3564cd39b8e286650c8c6098a7124c62942db90160b6a42ac40510a9150610d85408d271a9c3494cd185a211e225eceed18aa1cbc52283970979333e09482968a8303b42a04ccd88020f5a665c549102d332639687e90d113316503895699872b4c6188ace84272bd434d8a710b861fac07f83f104251a263568bff0d1133063f58cbf8c121ab233cc9f90cf132f66f98374997703a414e4ca794ba301c52c4c83990630f2609c0f90d421e3a5f1c56f0cbe18c25ddc60519752c3633280c0954b202c61049af9786117c2198435104525e65948aa4918f3af437f48c38bfe302a310cba50c421bca442ce910bbe3a8c37f8be3190e25e45f547b58bea3a1a1c2c6c70bea0e12362c26f135d166e1538a7489e71ce456843eb84de231a1eec45f014202945dd4391883e11ea1c4c4f307d50d661c48358869f162c40e42399652145a0adc58b119504761ee88c280b7016c6538b671f3222144e489ff095212bc41f8a9115ca056c776885713d2047422385870f1616720adc4af0bea3a6c6b8896b05c221ac0ad896d0bee2e046e68433086a29346e48de30c06002c3708a91107e27fc45f84a9083a2b9411c860b06ea0e3437d8cc71bfe318456e8ea71d7a1bfc6df851d1eca150c7bb8f17069e056c54889ff117e12a4572859a869f375430d8ba51d223a8c6438c891df21c1c3978a5f14f61c444f18f811f22179c24f834f072231b41e98f8f1efa3db45228c550d8e3614362454793d2151a2cdc5fb1016302c608830712ae2c0c4da8b3d1826300c58f8b2513b616042b78b0d04aa23f43da859a82b711cc21a84330232208c0ad855100e122165b38bc2847317ec4e48a730b861fac45c89cb0f3a0a7c3cc8885047122fe21a8433117d32560ce89088c57125c31543438d7e32541a1462b807e18aa45fcb6b14ea0b620adc03102b622fa28bc6150a2d32c65b58a7508b9329e5b3805b10e204646528b29147929f653e8a61144d32965b582810d512c364fe86ab180614042b78c85161931de3f3863284cf2dac0908266989f27bc4304c2395ba3a9a5f2c0390d7921d63cb887505352e8e1c38cc2929b3214659411d8b7e25944a640fb823a03ea459c4eb066a11fa37ec6fd03d50e4e64486ff194d0d5e52f8ca4861713345f48ca68607126458341d585361e5c34d8a1e827b013c2a8405b91e20d5c18584971522016c57a85c30fd604f41818b670bf62f5c17b865f0cba313c14f86a10f1e142425684a308ee125c24e8393033a075440b8035011215423c7c7210f1e1d82181cbc316cd04f62578b6680b722cc78b8d7119e625b42fb83571f323a1c548896b05c2002c6df8dcb0dc2016c77685fb027a27fc2198be5086a10747bb8f651a0a29345c38543128a2f9c6e3860b1bc6180c1ba86f512ce0c0c28e8e9b1d4e1bdc5b38d8510d6331c2ec8dff0d7e2e9474786c30bd6177c5f586ff19123be4383872f14be29ec38889e31f023e442f3849f069e0e4463683d31f1e3df47b68a4518aa1b1c1c28b431baa202c60589a99606300a09ecbc316cd016e24e830b092e2a444d4847710ae06745d18b67094612b43c1839307be0cf42758b9105e6018401a88d30aa20c8403a805b027a07b25d1c4af16cd26a65e18b668d1b1a5434648b386ae0c2c5948a3c8727086463b435796d60b641aac0a9015615445a3430b892e2a441ab8af5072627fc2198be5086a134426584cf116623c42e189a90e5a1fac2fd8bd706160fdc1aa82f307aa00d44f785510cbe19740288b3d16ce205c1f886a10b02257c64f80ff156a1e145aa4b3d96060c1c4058c1318411676580859c93532dac53a82d891670d5c24b88b311e2170c3f58609136e18bc02182f307bd22ce1c98433086a2dac53a82d886a30d3c1c8430b9396010c17983de83ab067435e815502b2084c5d181d5028d0c1e61187488607142424b830306160c1c1a8439397862d9a1abcf991d0e2a446b8896b05c2002c6df8dcb0dc232f465f8f770a8633044ff8433086a107423b8f6515ca) (q (ReplayFast.packedGroup 6 0x30b2655c1050ba5018e0e98caa80b3018c02c820c911b22441ff888d03712d3610d817302212c6e07784f716362d3269bc50719292bbe7b68aee8ba7160414f85d30cad27663f881f113b134d63968ae715a934ce02182f4817f0acc4b780bf13652bbe7bb854315dd34c61568368930301ec0f643c189de0f044c04baf83420bba319c49703250fae275833d06d100ae0b7802b02cd051613780ef07d62ebc0a2456f8fd618c4319856f0b7a1e2a697c07b1a5b0eac1b6423d8d462b9c11e49d796d62ca439689d719a934ae3968ae715a119ee572867a9a5304a421a84789a4f123c20e877095332a6414b44f3960613ca692ca85044d348e59484d89a331a8c5738a249743123c5d04ce380f62e9a64ccf911f02278c53d8c9189aa3c3a5cac273190a2e52199c333055a0dba63fcae909d62b52632c49908f5315612a86370c6201fc1fb836897cb26f445c49a590b2215c1ce49878e4e2c0c20343e987d2182a3b2c38b18c117c604583f10ec21d9440b43278e2212f218fc72d1349085e5b3817d059e128c4c3408d8436085a040c081011a05a2042c36b06d202f414e801500b2021217bc5f105ed0c7610d821d063a0c7c193829c8dfb03c40e686fc97b308841654ab197ca0a72543c6a312c516ae202829b085e16aa517c783197605d24ecc783053926a60b980f502dd263e031829c92fb0da4179807f193121865738907131d012e5b38119095e012a02fc87110c1015602f8055073d0dae4ec836a80bb018c4ec805c92af17a45b38d851b1a337a274cdc70f56378c27447958b8626dc319405d80c601741b544fd8c8613f21b9c2b706e50e2e4b685e91b1a2e046e4838b07d2147a215c42d0856208a387cf910cfb179c3ca4391823212441c8467b965223ec56746038ae62a1438743939eca0e4a107c0f50436083c106819f0f0915a607c8a67135225020a5c56916522d9c4d78b6702962f0a21cc78b060a161c32941f58232128c245847c829727fc5948c1515ca052c2b4867b107e2d9c08c81f5095219d4216847d150e289c51a8a2f14722b441a685f313de111c2c58117052e01c20fac14b13fe2b947e28b29182a15a40fa867b1f322c9458f8f7708722acc1a685f30c062bf46ff4439907e27fc53e85431f8a17d474d8eed1eca2d9c08c8f171ae225ac170800b10d636146c68b811b9a1b844a88dd50f56341408583b516820dd41c686fb0cfa2b74753849708be2bf475e8dff0dfe31947488c6b14e630742e180f1087217ec4e48bd90c72213446b897d0009180e682860316ce27bc08c85fb167a125c40946039d3617d46b8896b05c22d9c4358d851b1a2e046e6810b076a37246f1860300161b843c0838d0df63ddc2a18eed107e3d9408c8f171baa2d046308add1d4e125c22f8ebd10421bfc64f8c651d2231ac53989c9183a170c5ec80f10873227421c467d98c2274c6ff467b96ce12bc5bb41f596ce07d42578b7683eb15a40a58ae516ce04645948c15152a2b0455a850b156223d44ab883f16ce04645438a1f144e1f7c0fa885711ea27a433d895914aa111c0e585870b12183433e829a95631dc42678433086a0f9c593467d8b520a7a33dc4cf086610d41f38b268ad317ec62a8c7f182a226458f8ae5029615a45588c91139220fc2b786310cf619f453e84b8992320fc3c58a27113a20fc53e89c90a3618c262acae5029615a44e48b25163e2af45598be316ce04646488a910952327c62a4c91892e11f24a6c8b10c6119d621585048ad3272441f8b25163e03cc2df85fb0ad218cc55e8ab3037e19d40e2867714fa25346714c7f939220fc5728ac318fe17ec2b44c7f956a2b040a58ae516ce04645928b1f0a1617ec24b81191042272464f8be318ab20fc6598941053e26a60ee8a2082972d9c0a58b8b1f8915a62df8c7f0c65052e5b381191652216c2fa84911a323a6c1c88ae51e2e3e6460a8b25163e35c44b582e1001621ac6c28d8d1702373437089f91a4633cc07789c912da0ed46e48de30c0620843b8841d08422a5477685fb0e8e34144a2879d17c632cc425814b107e221c4448a29098223f40e5869512bd052e0a5894516ce21ac6b8896b1b0a36345c08cf312da0ed46e48c751a0a0b846e68de30c0627244fc883f0bea002c3708515198e14746488dd51bfe0dd46308c5f05ca2b745d286fb1d4e3a4475e8ea30dfe321c3808c891df21cbc53d83bf1666291462a86c717da272c34d889d1451052e4d489c9092204640218895113a15a40a588cf12a605ec4298d1d0d720a6c28d85b90c6526a64e58dbf0c16147c663851d0bb20dd46ff8ba505ca2b7474886fb1d46177c64386ff19121c0477c872f14f60efc5998a4518aa1b1c4d48bec9a472ca42488b6702320f724bec97d11613486080856f17b1347e0388cee868717641a149699baa25a24aec9e90ba6257268ec9ff083a2b4268dceed18c913064e484c099df191c6774d19882e12a424047958da61b3c1a845cf8b9e1a120c4c8530f2906066cb8d9916ce06240c0477f8e721dfa68bc3df12ed345641183e306620f32689cb01169d238613788e0809705dc025852681d710443ad80ea97db36fc6ea851d17d931ae6df8dd50a3a31aa28fc96d0bd236345c085e50a3e182c6df85d90a3a1afa688c617014e11ba687c56b199118b64e485730c59) (ReplayFast.packedGroup 6 0x348239bcce716d51ab60838c128d53037442a46958fe234e2348c9a916cd06264fd81888d1333245b5468199ca2daa321ccc116d5186656a8c29159d173e54589c681cf108407345b18d022daa2c7c80119b515963448b6a8abf2404662452187be1d7a27ec07b06d5131606c80e51602148225ac01f00360602241c579170911de01f874488c30a0c405820a873f0acc1d389b28733244442143818cc231da120cb2913ca1cd4120432f88aa1022151c6150f0909ee5748ae700fa2672131cb29085e3432123c411074109062178b58842f013c0298ba683f72f0c5b341f98b62173a062c4791762120a040ca670b01019634a8610802727e457387988023019415683c9042e020405480ab018a07e40328013014e004430c8a9910b2264c520865f0cba1e2c2a889f91212144c0fd42178102069406241fb94ba2d9c548882883f3020405480ab018a154403280130ece0ab20f6c48f05bd06861318d02818b03140408b7c83172ef416740c580ca0204053899300221864520865d0cbe269c1e4899f078e0f145488b67025a12a425684a313f20614062878b055a26cc0cb83a5075229dc0c584730c8615d45748461059a095c13e82ce83171dc4152855f10b20e0413e8a5914ba03fc603832e830b107c3c94135944a1a4452d406580ca2d9a093ca8315be213a062c9f90cba197c57284a5150627e432e865f15ca15942528a7f0a35019604080a9026a0194140887910f611c43544065810202a405580650aa222ca032cb67010229d415380ab0022269c4cf8619198630bc566806503422ecc452868501160a04289820a8103269c5b58081018a2e62089c9f9155d03165b587410e862eca057cf65024d02065b586cb01021d0c5d940818c32264c0088b6b015e061400180c50102269c1e4899f16ce30243658bb319861a146178ae500d2022c3c8820f082102be5b58b6718121b2c08980c5010200444d383c9133e0f1c30c81ed13fe2dac60480c5010200444d38993133e0f1c30c80af16d61b2c3a18bb2815f20140bf8acd0a2607e4342808b031607ec0578b01073507ee411863f148107e65b586cb176507b63f18cd1152212a425684a310f22ecc238868502fe124c4fc808b159a344c289839f07320e9442c8733041a03fc52c85cb0f15062e0398b64818b2dac00889930c320314604818b0c5e1bb20c5c0a50142154445941858fe2057a062cb6b134e21e443d847117310256667850a810b29fc458408196d6269c30c8081134e21e45b586190e6e15aa040c7f10d0101be66a8b6a80bb2b7c5ae401196ce2f0c02e8759002101760628b6b00221fa430c89a70d5a1b2c2db8bb28023004402e8619018a269c0cf89ff16d60f244cf83c510f221ec0408619078a267c1e489a700fe03145b5819f100a21ec4ff88791332264c15c809b10461fc42968b990b4e06740c2824119fa2b34037836d15be1a7c3738a11096a146c1d68581109a238c35b408181022ba42628cfc810301fc04a836880bb21ec43c89ff018a2dac4d3899f00ba2ba467e84ea80bb004402e81ed134e03145b58c090ad6062c0bf8619100a061415180f100fe26641e48993133e0f140378d27086615444118025010216c458b8737101e0da415c89ff09960214001878b1372288c56d8adf14fe1bac4a641ed934e03145b58b9908e102562dc852c80df20144ff8b6b19fa2b34123827b162e0db41b48d4305722b7c40383ad0fb2198c34e88a70ca101760628b6b134e267c30c887900ba09045d9852d0e81017600889ff018a2dac03f89a70792267c1e383c50c3207ac04a81ed04e6085c1398871018a269c1e483c7078a18645488477095211cc27e85b903160a8c4ff807f017e0db41b4805d01360a5c01180250b62064c10d85491436000c4c5878b01fe07ec0fc806e89fb2ecc29b421789fa062c356817f05a211f424484930b1e18640c586ad05a22dac0bf82a300fe0f241e383c50aa200940b385b906da07ec1bb82168b1f2b3c3388acd0a260ddc16744fd84e603144d38619176614da120c9ff03161dda037cb7518b100464ff80c516d601fc4d383c9133e0f14008800d00e6019c0378551095a128c43c887b08e22b3c574867116960ea41d2809516f209c2037c0c507920f1430c899f134e01ba093ceed0e5e0bb45d1406f80d6019c039806f001a004415389ff00fe2ecc0c58551159e2014574867105061e1c1b481ed0b1e02f45b440c580fe269c1e4899f078e0f1430c80ab01522d9c0628a75024e0a9c40a89ff00e6019c0358bb3030a062c2dc88430aa22b3c5668ae90ce22d2c1b4809503da163c05e82630482144c1d483a509fa2da60b7802b16d120565b38bc2818b2d9c03f89a70792267c1e383c5000203140008b67134e267c2dc887b178610cc0968cbf08e23292062c81516ce01fc4d3899f01360da41b78ae9018a190a40ac87b105212b425182ad06d20dbc06289f90eee065c2388933074a29da321c09b13fe0004438887b08662b5c40a8acf033e11c449982810a261fd420883a504b6190c2af82de909f2004345435d85720d744278a1e8e6327fc2a88731159d350e15b8528832b19740ca86569a832dac69fc56b19a925c6275819d00fa0da41b68971017a015a2dacf8f1f8a16d269ec4950de134ee2c08c5495df3d945774d3984e6))) (q (q (ReplayFast.packedGroup 6 0x344c3ee85db073e0eac02c8b6b0c2a2ca40cd819900420a5c000891119fd01663bb87911a6201fc03e87f10a5a1a1404586490c9618fc10782c51482200c14e899313e20cac2044049892e04644cd8783017e01245748d3106e206ec2ac829c80930f7c4d9819f159e26443d1875b029a09cc0de897c80432d9c5b58615165200841a688fb1222243c67f89aa804327e45dc819d033e1cfc4fc819d16d62ca40cf8acf15ca2d9c30a8ae9159a144c0988bb9095203f40108615101608143be858b13ca193a010c16d0b16012401289e5004220143f882830a6e083404586510662022c07e8ae507be0a8402c83bb07be0df41eb43bb9366271c1598c8e80432d9c01083df0262125c3cc80bb0c1e1d420b6cb6701fa12a41ef8131033e10940b682870f0a1fc413982cd092e00d4334875310220f244d483c107751cfe4f28b6b16522b3c57283df1a260cc41cf8ae90c1e1dfc5668513153e2d9c09886150e7e0124010829d13b21fc449d8b6b0fe214da49dc20f01160cc45b382a10c2a162c02480250c9e194414e8283057a03d410689c706fa2d4a39fc3df0c1e0cc41cf8ed91bfe361418b800b16ce25b44ab8dcd0dc22dac5948615134e1e041728e8712ce24ec6308e8f1d521bdc26685df17d213543818eed1df204c47e2894513ba12bc74d8ea3006a12bc74d873f19e637fc7438d171a0a2f4463586c317d63e6405749dd8a4e1d424d5c131092e00d43c189ab0822276624b81730d791c3e7c087170e1d271e5728ae906d601fc180858105362ecc3eb405980f6016433843bb877605e249dc957172e182c49d8dd4935b255c5b58b97168234fc1da49ab93521d4c0de81bb06d526a60e081c306d5269e6c2831712ae37345e587ab1b9224ee3ea83b491d33e0457747dd91f61e1a3d1c1c103860d9a316c7790a010f464f789e507a1166e4f482da81ab03541ef41a9832e1dea06ac34d11f6166c5b58903120215ac39687e9079a185c3418b6710160a0c3518ae70b860fc40d480a1014a1ea459687d911e20ae404d80d50ee106a6351859b16d61fa43968ae70b860fc41a688fb120624042b583cd0c2e1a0c5b3880b050606a42b28b1f1566213c4fc85350ada1f7424b87710c5a105c20f844112820bcc07f802319d918b61f789b90c5a1e8a3feca87057223c23ecc0a5104615e407b877a8f53191c3c9462d857215d22cdc34d11f60f344fc86a315ce2bf405687fd0ada166c544848f01aa18b449d459b96ce04b447d8afd069a0f3423d87fd015602a4056864707de1e8c2b3857512a6026c2cd47a38b86114431b892314e61602316c923166914d641587fd0b862ff431641bf849a2be423d41a993f22404481856b11f60d3435187e915ce1cb42e08761037e1e8c3d487d90d461fa4573872d0b821d840df88e911f60d3435187e915ce1cb42e08761037e06a42f989ef0ca216244a98b67054e14d2474c48f0bf62fd4220879316cd1f664d385f315fa117c1f389ef0aca213c58f8b2d0d4602d43ec82b905e6125a3ecc0d50fb20bd447482c2934f17ec33989231386213c48e453588be0614411434b93f22a7a06aca891439033e06a85350695025e0678097184a19424cccb6702de2e4c0b847158e2a2fec0c04919886a1dc2362c1190d8923964f2887116b123565b3875b082205b40748021029d20ee19a8ace8f4f240465f47098e762b9c30c46fd950a2a1a30ec4a3095a2de22c2c8dd081114f624b803f01750b4e2c282d2835b23f40d64253920e277442b887b0a7a094c4d68b2916d62d9c24b8d0b0b1220721abcf651df61c1c648835686373b8477d870714be1c4464c870884a7094c5b38a9116ed094e2c4853d04a621ec30e83f710ae277418d84968c3b21ec24b8b670232043c42b89dd103a11f2307c3311a5d082e63e820a8637232446a82d3063634ca2e9cc870f4e2394757453d81ae036430744e389aa3c2a129c61d16d621ec4ee89191356138c2c4812110ae235446b88dd16d6094c42b88c90ba61bf423c853d15f2299c2ce425396d6094c1408b668dfb12bc5b344e3923226ac591861d16d627744de8b0105422a445468b67025a1bf4086810f1332029c05489591042138c29e855115f212644d38b01033e2aa4499827317c606e43c5893b1282289c0ee883b0ba5269e203805d0c6209cc61649998c3a2dac5b3812d0502094a37ec5890df9246648389dd137a21ec06c80d70c1e26b230ecb29120e18744de891893170ac4677434b8d9a0d2a4c0c59501062cda04ec66501391a2e4e48af115021fdc345494d895210a4240491387fe1e2c03248e3833a32b2452c72d0fd61e12427ca8f109d017e4f2805e8b4f240c2d3487381ca036c078886690ab16dc5e4484f93da002240acb670952244a401c0430c6d200620183768f331af4010852688cf119c16745b38b66172c342472989ee260237ec87310051b462b987f10c710b9e1738871086a10cc26783e7164d07165188a2b088d06ae0e281ab0ca10b9e26784d1086a10cc41182e707ce0f3430a83cd07ae2ca46274317862e365c170896b1ae22edc6cc451f96ce046c368431580860c52109c72904250d7e3f589d886bb0d7c1ae43438686147a0e8c1d10df91d9e2148d3687172ebc5b5438387060e2a3b2c0d7167507c63f581f08eb30e0c3b2474581f2) (ReplayFast.packedGroup 6 0x1d2453385811482200c1558bc907ee02ec17a809b189229d4023803700d605c20a3c7790c9d01061ef8331073e092c1248a85028e026c53a806b0ef6086418e87330a920b3c17a83fd0081051e1b78d25082100ae0158b8880ab00dc0b84009814e02ac3cc80a90aa22be45b38d051f3209442a189ff0496092430b824500fe271c5488473095a128c0048b3d00aa075c572807f014e27fc126824b0492185c5338a650b02051c0538a6514ce160403f8617075e2994533858114c629843d887e70fee321421c863b104e29aa1d7cbf506c9051e4f081470f6e1ec43d987b90fee321467886550f0e1d344e185890b4a254c439897e83af256c255851301fe1dec1d787f116a2273c64681d7043e0ae41ed82cd05f60b7c2a943af8492092c0c38251021617a4170800b12ae373437080a7046237245e58dd516820dd41c68b67095e3a6c239807f128a2be47bb8cf3015602a42a88d8513fe3bb47b2824d048a35c4435864b15ba3a9c37b89f1028e19943bd808f094612b43c18c8d03ae087c2ca83db059a187418e83fd075d015630b879913fe029c57c807f138e2a445b38b3d094612b4239824b04920cc41ef80550fe206843fa807b073e0a744ee8a6714ca16045e488030556064c04d831d14ea01ac3bd4055830e0cc426a8ed90c2e09443cc89ff1f3234140538af9015602a42a8807f138e2a445b384af167a375408585e905c2002c4ab8dcd0dc208c46e48bcb16820dd41c68e9b001211cc4a28fc51eee33cc6c285431dda3d946b8886b0c962b7475386f7099a1c0402a800906163c5c4de887111a6236c4458895112623642138635190a017451340559d0e3a3c29885df1d463c5c5f483c71df202bc6438eaf1d622d0c64b88ed13ae051c32e878b16de256c289805493e33f143d987b90fd619ec6df89ed9e2e14742f1888493c31fc45a88a4110060fdc17a49dd87be0cc4548895b0956144c07f877b191a1ccc18e821f059e0ff40208bdf087a064a4ebc7e70fee321425c895a93ab16041ae430b9eca3a6c2fa8ea70df60c2a4e3cb6716ed062e1ef833116ce09341248245073e0a74015806b14ea176c0c5818304320a64014816a935721ec67e49a98e722b524cccae900fa0da24bec4af16ed1bc61f986f092b727fc548845314b911664ff80ff08b2295a4a7c8110a1124ee14d85cb0ca923fe07a881091630e7c62448118ca6195c04584608f4716a4497479997862d9a3c8c0f113aa30bc511477d8572287a3a6c5130a122b5239fc0f502e62662346c77b0439161653285848c7f1e7449745f9802619741ae45a187fa0e822c2ca67184111ae4fc8b3c830f061c5b38bc287db115456f812a829b161c2c24091807a05dc0a4408f811e02440a6435d8fd60d720aec15d11a50d5e4fc8c9e852b0fb4698429389ea29e210ac6a70d19061e0c38433086a29d20c3c9ff049a092c124861706ae1f343e38b1f164a2be458089e90e9a20b414a829314c62b6c0c388ff15a203fc0b385a10c9e022c4a78bd904290d5e4ff824d0492185c1ab8b01120e278430b8b6713fe2d3c56b87c115be20b457c884f030e2a445bb4357814e2be45028b010efa0d5c1ef834d07aa27bc48587c108e216244ad846a86af186439f8c7f0c7e36fc36f8d05021617a41708dcb0dc2255c274860b06ea0e3456d8adf07be0d341ea89ef15f23c5c5b389ff049a092430b874d1016375428e861b0d7e2b741ab84af16ed0d5e1288adf15b62be44278617049209344ff80a70e9a201c62387b10f8a215c1a683df1db23f147cc8e9b1d4e1bdc2668ebd17d20d5c7708c871d463a3c74385f908b60a9c53a8d3100fe2f24320805d151a111a3becb0113fe2abc5668adf15b61f043a6cb0113d2215c427882d0872061c52b8a8d01fe22c40b388388e7f34141184265990a12ec3ce8265147d1ace3a08d1282cf162c54881668d0b289c6028a228c7f18fc396464b8d66147435f463f93fe093430b80ab01522be42a88ae71602186456887c7163e2c9431f865d092e11f454881868c7f242c2538af9014e093430b863f0fd627fc04d849708fa0aac54885bd030d18fe53a82a70536162441c418793d210e42ce4147814e093430b824510060aac0a3809b030d174e1598b9086173af418544138436104a2acc40118e1130e28984c28a5b2da43bd448786f60df43998210878310441b5425184a2107c2108a74877701fc4a5435d8b7a2f22168c5b70c5d0b161fa803f0e990afe1bc8bc6856b139c19a850909b90aae4018bd2850b0fd4622427d86620ad2128c24d152508de15582be83d700f4507413d83d604f426e423385720adc51342319b0a2d9c679894517a1028e11b80a3046e08c430e40a38c3a08cc14e407980f234b204fc8fb158e2ae45658c2b069a31fc697807d06da0d9c488890f158e2ab4629809f04de0e9c5b3811b0eb6125c2ac8ab0813f0ae41d483a50ad60b445b58b67034a098412882570146027c142827d0aa20b3c30e8481090e1264543835c841f243c4888b6b0ad6275a106c2b9056e1e2c4fc8a20840b3a8c0ddcc870ba63ac20b6c96d076901666878b6a8093105c240402196ce06640cd819d16d61854594819f13f2008414b867b07be0ab41f68049004206641f6819b052e0ab41ef8b6b0c2a2ca43ea819f100a00044fc8b67033a)) (q (ReplayFast.packedGroup 6 0xdd41c680af1d3602a40558b671dda3d9478b802b1f3212a401b88a91d621bec266870114be062c5738dbf0a3a186c35f8add1d4e3af45f48ef91e1e29ec4288fc50a1201020c5c3311612002442980370b1222a445a8859008a306c057861704920934128816700560cc442789f916ce0f0c0c587c7163e07ac4dc82b913660dec1fe83c3094612b4198824b049209144d9894706fa03dc1088a75054a11cc378873283170f0c0048853006e16242388b6704a227e40228617049209340b3802b094612b419880a901561d340c589b9057226cc4fc84710e9a0ff4125824906fa08440d0873283d728dc53382350a4613c449d418b93f228c456a80418aa2325201bcb6704a227e402280090c2e092412680a702ce00ac25184ad095221640578f991e2e061c6c28317001625b44ab8dcd0dc234141188dc9179637545a08375071a3a6c42780a901562134776824b159200dc3e087c700821604328808b03d61d341cd821107fa0684399403795920cc442789f9006e1f6c32981a70b061e2c34f812701fe0f7c1ea8947031629fc02e820d1365062e34f8077031628920f5c4d51db23d945738adb15be36fc623851d0c3607aa020cf771f32061c26a8ed9062e002c6e686e11b922f2c6ea8b4106ea0e3442780a9015609444fc8eed1eca299c28e869f043e094434f851d057a040c07c8f99030e0cc426a8ed9062e002c6e686e11b922f2c6ea8b4106ea0e3405480ab0a863bb47b2824d09322a1474383df12ce31942a88fc50a62068405f80410d7e01ec30d829d044e36fc573820c843f34645128dbf15b62b7c30d8c4703d71afc37d8add099a3a9c3808ebd14be2fa477c8f0f14f621447e281d78aa222ca0c5c2b915d21582093c69f0f16198c42789f91282144c10882210d1e1c4c25c805d163e049c13c8a2482cf27e460d884d16ce2cf44058aa51472294421288150d3e05ec347858b0eda193a015c3df06622d9c126824b049200ac1258249074a0cc468583df092612241ea8403090d00ae4d982b3055a29d407b802a828f061c1988b67049a092c12483c71a1611e41d083a7075614b407a84930912062a057cb6719ed023e198824680ab05dc01e858c808b023c78b8009183621344fc88590c2e02bc57c8b3d1b0a0c5c5b3886b1ae225ac6c68b811b9a341408583b51b922f2c0538cf318ea0fa41ba89451baa192c56e8af91eee02a405585511f8a002c370838d04a227e42a181871dda3d94126824b0492185c1228f99008a3a6c75386f7092e01540f58e9b1d4e1bdc7bb8fc5128a33cc68289f90a863bb47b285f51d7a1bfc68d8e91028e2b944e4883f13e21e740b381d683d73a1c74785df1d461bfc0668eaf1d6217242cc81030a3a0edc0438b6d07263b645f58331157e2b94361839d02ce178c289892b1a5636fa0ebcbe3053d059e28e8a731b7e178a0a3ced909aa0c2a01bc0f3006d02be5b38bc2811f07ec00488590792061c1e383a1183627e4126824b0492185c1228af9167a2d9c3ad84970b1a015401e841080d7170c31c403781f2307a004cd05021617a417089571b9a029c1188dc9179633cc0048d711b0a2d9c4358c7507d20dd44a280371baa192c56e800b0dc20e340558799015215447e28af91f3209444ff81871dda093412582490c2e09140228e9b1d4e1bdc0358f651dda27fc2a18f991b0a33cc7bb89451d36375475386f71ae22d9c43589f11f8a023c5488473015e2b944e4855f0296111c5f1879d0b121e2c67e8a590c22072c4a940af80aa02bc3e6872d028e36fc2c4851d0bc62074442887b1e2d051e2a187cd0e5a11c46df877313d902be75386f71d0e3a3c2ef86ff1d463f142a189ff1dda19ec78b80cd1d5e3ac42e483df0b2e0c8453389810a26256a047cb7716cd01ae76c84d5099a1c045bb8497152201540358a91109e27fc18584471e2e161c2c48b29137a2394438842f11a6236c46c889513ae18c40dc805d122501ae7438e8f0bbe3a8c5f48ef9015e321c7578eb10b9216645338d090d19015604780830ef501165b384af16ed00de3cc8af916ce27fc30b8b3d15222dda004c79915f227fc12682490c2e0024581880b167a161422c850102ce051a004c0370492092c5b387f500121e6457c80a704a2093430b80450fe227fc572883d0ada2fdc2dc85bf0c7e1e2c14f8499150629fc4dc847d104220dc4ad8a590a26146c07f86a716322042022c33107be06841cf804508e61224015806b14ea0ccc1d283ab0316100c1bd837d190101160d083df0492092c3fa8799049a091423e84ad094601541d2841102fa0b3c399877b053201ac01d804513ee29d202ac7990492092c3fa804107be0cc41cf89ff04a2093412285db06de29d415c8067150e2e7c0f540378f322d9c01b847316ed00de126847d0492092c5b387f5014e1fc43cc8af913fe093430b8a91095a128c01b8513173a13fc4ad8a55193e299c07f85810ef62b844018bc9043a0f6c05d82f5053a011c02a40378f322a4405387f100122be45b389ff04a2093412582490c2e00dc5b384a3095a2a443f889ff01fe1dec3de8c8d043e0f6c0eb84a3095a1fd44ff8a33075e1fc4572883d139e0ae42ba8bf508a230fc4e68d06875f0cc40d089dd16b5075e4ad8c9f14ce160440888031792162c05d82f502e2011c624403794b2) (ReplayFast.packedGroup 6 0x28e7578eb1064a0c8405141cb879612cc1fe8b3d01123202080c97d16cd01960908b6700ca1aac15380d715722b1c56189030232213c40585fb178608c424b84330a0618845308a630b0a14bc4ed826280cb3e6415380d7024217ec1aa8d7112d60b840058ac311f63c5c47a8eed120624046ea8b6710d6046428e81af0dca3d942a189af19e625144b684371b9a1eac0e588fb184e2b1c1aa8121158617ec5b389af035e067408c884f107e27243458a7d1786131c21480650cba16fc2bb8381093218ec5138265186604020e5ce87178608c44be84970f061bd42198f771d36331c6828dff135a1e046c28c6112ce0bc474782410bd61b0c2ef85290dfe322477c870714be0c9c36383851d5e3ac46df8321114a238a080c8d90d390196090884f0bf62ae45638ac3184e019408083ef03962502032c06507fe1a2c4e485810ce60a7c4178be300fe247c3f381d10c2230cc65a4577907e29f44e485bf0f3a2bec1c085770c762e544ed863e88f7321c1fd85c9096a0bc222bcb6b04be115a090c497117e2dac090847a8c432084641435595962b0c481890106aa2dac45f8b4686ab15ac3f8856516ce0d5465744e189f213822ecc5d90c41199674d8ea30a5118fe46c86770d3910c654884a9086118d622a8b7b151a234a311c433099e0842310c62112d1186e26783cc8bcb01f44ce45e38a8a29121bbc4ad06ed16e63918b0e8a7f115429f88d28b1f0a0c14088048b1b0cc41cf45838ff2001a2b3c2b9107e23c22b1c4a916ed155630a8b2900bd0d6e200835a8aa7039422d86a88a8b3bb417644818922046424044e39db21c8c271453395ce27e4009829f182e29ca0aec15d119114c65b585fb0fa914b64358b668a5321dc643418990e2243c0c440498952012227ec72701aa254227ac4eb085213721fdcc8717d62f34361427787f609dc53c43f587ea34c2278cb011a5512f65b08b32890f01d429443d982322532032ca6700c90ef67b28f6d07b10ee61de83b902f10f8627a827107c21ad222ccae514f91126441888f11990d3e4f789e507a905c65b38171069e05ba222c5bd08790b4e2b182d288332dac3048a4287d318244e543db883230c44bc43c980fa15521e2c8b70c690f0e34d87a0876f33dc5b3401b803600541ef894a875f278c38743a79eee1c4447443a3807e125c1f380ba873713a43c043938c1230e21a9c445089231321a2c96512b90c2e45c85f88603104427e829c854b1cfc5b3427993fe144c26584d284c71f9c3fb8b7a849b12ec299424b939220fc3ce8be310820a7a124c9f9063d091e1a28762848b0f8c59342418dee1be45e68ea6847327944298bb3119108d64b685e48463125c4a642278fd6170c57a86ac843f259c37d8ea7099a318a058c0b1017a0e8a10acd8d170108461f38b2683d713447e241bf93f2344a0c5c98b0e9d059e57389f90e99051e7768ed91dc23bec648838705da0e5c4f18717097904d64388238824f065c1308686815f211c4188904815737846fb40859d3617d464940458d42257a020c34d066a2f3a01dc84d154900de2b58d0080571c7438a401188e605aa004c25113f201140048c1b10b2093412580ab01520044572802b0f9a00dc01d8a51146e292c4e7889905720d242a88a9918ca04d201dc03700562c7c3e387cd04a201140048c1b0c2e029c00887f10ada02bc427885309e200ec30b8251014e27e43f8856d109e1974291892f093229fc0df851b0a0100ee12a86530ace22d4454829b03d61e8c2dc89cf09320ae45fa403780562c7c3e38251008a002430b80a700221fc42b68249049a059c427884d16ce092c01b84f112a616245e18ac90fb6194c0d3858315f2049a015c25113f201140048617014e0044124824d02ce213c3f880a90156214c4268b670496163c01589030ad600ec00886170492092c126825100122d9c02280ab0152029c0b3802b0b1e27e43f8856d15ca213c429884d0f8211c455b85891786194c0d3858319e22be44978941123629fc0f08a9a80772c44403803709e2254c2b38bc304aa30fc2a8866315da164453f84b8806f15b457289f901fe28dc525877b139e246c110892312520b2c31f8085148100ae3f8856d109a30340158ae513f2214c2c4847119fa2b642a88a4b18ca13c43d1829a80572b2401587c10fb6193c32981a70b060d4c2d28126805727e4572885919862b641a485511462273c15c847b15321d5c5a440118c2e09241268009008a059c05789f910a62d9c42c8187066200ac00883c7028e0e8425684a3074e0e941d5818b001221640c3833100560f1c1d080450c2e092412680a702ce051c00883c50fe227e4429884d16ce092c4548037165227e404587db0cae1f143e085810a8a085414d842f0a2e188c18040378fea023c01b89f3048220340208580806f092412587f507560ea41d284a3095a09140d085990e6618740be8a6d053229d401d8036831710242c585890316022c2388b290496185c122821116ce0934124879f01fe1d440b84211853610bc1808777034201fc399884303dd062e238818706620f1c1d083ab074e2d9c12682490736098c3cf80ff02e21d42020c6cb0d2500de15682f88057061c26a8ed91b0a0c5c00580a712da255c6e686e11a0a08c46e48bcb0c2e09241268251001201140b38dd51682))))) (q (q (q (ReplayFast.packedGroup 6 0x239c0b18165034206dc24c89190ee219ec53a842916d617fc564884f031209520dbcae51716281c00080d901ba039449a8a2701e2067419e83df07aa27bc187815d0bf61c343fb8255048a0d0c06f41a190a60044046833d10de0f7c1ea89ef0b0e232c477816516ce000c012800100a2125a0c4c7f7049905765b58b45126602b45f74051867a0f7c1ea89ef061e24643b8896f032629d426384d10996008c5b585510bfe013c028881106d6205c07a898e811b0044429815d13de0cf4582406d8a3e15fc36d402781fe2502012cb67004a2dac0968b030022281c2858027086a246469481b712b21224256833d07be17841ea834f015a30f41fe828304ae29dc27c8908804f00945b5800114ea0b62012c01116ce0cf41ef83d513de046440585fb140e214c2c284971042329c21488aa80232d9c0008011067a2d9c00080d901ca067c012847110f210bc3a18471080a009c2178b2907ee145a013c189033e142427588b300021ce401383c700da303c40d8b670aa20e7c2b08ccf005e0df46654025849e2dac53a8435116500463478b29034200045b380e501b210bc40d877310a6106c1ef88790d1e17ec3438509067a13ac0ce8c950b1a091c4d9855107520e94008819d067a0f7c07280d9085e281c139828f0f0a238c01383c7005d00461668011175a1dbc2c784a309121e0c46a401187be26cc00883d7005e0df4046857a80230f1c012802306ee316c0be8010834300045b380e501b210bc40d877307be1a3c19e82810362279400483d7162a100c0d0825b13660b3c25184891a151a4e24b88208d1f2dac0968cb1086a22ca343c247199d19ee1f38b268b73019460744e38b72138a117c835045d19de411845e826704cc5b346598232125c3c14485892e1212325c8c70c460fd231fc11916cd18ee10e8ce2886f32dc21b8623979a3a8a310c5fb1669184e0d8854c88a3010c228438387062f9c6c282348c17361465c4605853e1e2c62545f788220db22f4c18118e5177e6518b710a39175e1f1874e8b7f34142df45d588b62aba2dfc9450bd915de5c0886a8583132438d408f88020064160808e8ad30f8c1fb88a286f30de425c8ad48ab331cc435432787f23bec1934553822a32921b8c17702e6156217cca8510d1009e28488b309d60f5c42986bb057220dc2b0824706e20e941d48551004a009c01182f905e611cc244849316ce149c3b7853b143514b657280651369106620c8b6a896b0cd425a450392c21fc42ea44f5876a1eaa25ac507033a13d220cc56b0831114e6328453171d0a3e5b586150a5d0a366ea851d1bba32f2145c29b03a62d9c2188b7684533a1c65b84370b923a8c25a82291d1e31ec50c4289964a0a341458289051e12e4124410b82162f9c6c28cb889e731ec296418f8dbe063a0e5c39b076a1b843d581ca8967240c3d14125827a049221bcebf17d10fe675f8c8887eb3afc37f43e59d7a3222120cadd04810f6656e8ea8879b259c12043759bea0dd218bc3171b950f2e18b8dcc80170c5c00542e185c2372a1dac2e11b990e6e170800a870b24b46e4438392da17da1c0c96d0bd1042e08585f6815f02bc14d40978706192a049c093012d0d560818568868710d4311423981ca08e20d6c0e503590c861c183428147028c5b542e5938a18fa164cae5133108f657987ec831b09c469e417f81ba1e9a067c0d7019d049e06c855282430a0c045865881b721c448b4091824e0e040488b2912da185419040a38c0a2702048c1270122028c30b845e81230e046ff8d85062e0b8c04882e50f0204841da8d050215028e093818d070237fc6c2831701b6028c573833d0321028e05182e50f0205fc4ab8d050215036e09387e9031a0e046ff83e71b0a0c5c5b380db1d0e0f341ea80a5014234144f787a90216255c57386a3150a0244172878102fe202c23786cd0d96184c16485d7117a282a0c8c9f909e506361c08dff024e0f9c6c2831716ce036c743834d06aa0e1455e8aa7079a0f5430b80a5014234144f787a90216255c04882e50f0205fc090880b076a1fa43518a850dfa11bc11e88350ad606440c688bd0f1d0e1609383810bf63414085832086ab268c1aa438196ce274a093cb6b014e049a1aac20f02d90c866c2831712ae02446ff89a7039507c64f2800883a30cec1fa416d9b0a0c5c17180911bfe0b943c0816d0241049e5b58b670502049a0c7c6e1031d072e3c082e4831f0e6c172417f9b9a1eaa06dc0db05c225b42f441019baa147437240db81b6040209ec10b0bd104866e68dc9179504064e98b6681b737fc23a809112da255a055cdd50a3a02aa054c72101b61b2c34b876481473754005851d0dc902460058dcd0dc102064fc874c80cb01944a9812106aa2ae45638acb158623ec47a8c27069a125c5b389af17160f640808e9b1f320a842fd8bc316ee131c26884cb0aa22a4425684a306ae02046b8896b05c233cc4b684371b9a29346e48bcb1a0a128c2568a910a863d9400586e1128a3ddc08c886b054217ec78b8eed04e61fac3fb87e703e20244166860b031e0dd41c681cb015204f410b8dff01e231846c286f301462b7474886fb0bbe3a8c37f85290e02322452f8ef9064e1b1c3618bed1d0e11ac6198610810307442fd80a902fe159429783f9021a03fc12a80810a0107461e783e50395) (q (ReplayFast.packedGroup 6 0xaec1cd81010a3a049c26a89450bea3bb476c8f6508523ddc6ea8f170a862d9c74d80011a0a361409285ed0aee371c6ee828d071a1bec266870114be1c441ef84d50bea3bb476c84cf1e2e150c74d861b14ea37fc5b88c23196e3be47878a7b13c63e047c88f990bce127c1a88c6d07a63e3c7be8f6d148a15146438ea31d222e941cf85e880a30574094841d086a10a426780df109e17ec0c0808d0022281c429800101b203740728065035a2b942dc86dd0fbe289c420829f0cf629842c083df0c360f5453a89ef00a2229c45d82c304ca32140b1880708de1b9c036831482bb04a420e8f6508523ddc21a84cf01be213c2fd8181011a00946ea80111e2e2d9c5038e9b0002062467989450702064c43780f11f323a1c68283df061e04941ea8a750aee27bc0288dff076a1eac45388bb03961e046c28eb10df62e0c26a88c702ba2aec5808eed0e02297c55a81648327004409484350312126420e842901be213c2fd8181140e214c35d8095155a2ae453e83550c7e2e3c410895b119e298c46c8263111905965808eb11bfe25147b2854302ca2b944dc880514fe2a0c3c58807058612e20b2cd7110d60bc404b8e910bd614a46288ee3064d0576572886f0932281c42980d901ca08ac1aa8c9f14ba1a9414f858114c2283435882c302ba0ba418a891d0dd61daa04ac18110a6281c35d834d0b72004404a8b0482532d9c3b8849681e321bc0c08011067a0f7c04a83d481bf06040088b670002036406e80e516d6059409681b1086a037c078812910de31943b8848f126a0cf404a83df07a904a60008b6702ca060450388530d762ab4094418180220ae441a833d07be0c3c24b82f3004606042638551009e26520c0c00100220cf441a830f07be0ae424b82f3004606d4275850909b9051e21a8c94812b3b646c2800b0022341409e8b671b1a15dc1da86e11d0e00943d586f5067a0c3c1ef808d1baa3c5c2a18a0710a63a6c000819503c62d9c04a8435178502565b3808d032a014445d88a71d62004419e830f0b16009478b8a0710a600040c48ed91d363a1c682813d1b0a36342bb83b50f5629d46ff8781170632dc4a28cf300161b8437a86fb099a2e2c7b28f991baa150c26a8703028e3b6474d8e871a0a04f46c28d8d0aee0ed43d58a751bfe1e045c18cb700161b8437a86fb099a13543818a5f0a12251467985ed02ca17ec1ef85431756299c3c581931d1e3a8c6438ee11df6324453d89e30e2e13ac3b388b31eee3e047c885e7093e0d4463683d3033a068476c8e9b1d0e341409e8d851b1a15dc1da87ab14ea37fc3c08b83196e002c37086f50df6133426a870314be1c4415d83df13de375407f80951dda3be47878a7b13c63e047c885e7093e0d4463683d31f1e3df47b68a450a8a321c7518e8f008e1e946f5818083433e3c18881a0828f26e46b8886b02322f0c5bb823105e2025c4ad8f770b3a3a442f5852918a22ad40a341e38d76049c5618ab915963bb426a8509025205940c48a750bf633cc6ff8945023217b43c083cd170613343808f991716142c7b28f7706aa297c11487111df23c3c53d89e31f023e442f3849f06a231b41e98f8f1efa3db4522854503ba26e42c7878b0326067429d8e8f0b92324a0eece871baa35c443582f108f6025c0dbce910bd504a65b38435025206cc06f82b501e2319459541a19efa15145b14193857617b46ea851d03032dc42c68ddd030231ea023c0ff05062d544a38169199e0a5c2b0823b00460acc2398193008e2cda0caced900a2361400580111a0a04f45b38d8d0aee0ed43708e87004a1eac37a833d061e0f7c0468dd51e2e150c50388531d3600045518aad15562b9c35d8dbf1176229c3b3819d0a3a371c7cc8b8b14a63ac47bb8a5d193e0a347b280ff03c61bec3c5866b1706133415d84d50a1222cc2c68cb7086a06043818165031229d46798dff0bda177c6398e8f174a3a8c2948c51028e02561ca8461147501464f78b67140e214c0288435025206cc06f81a101e223241048c651716287c574833d08fd01460008b67004a059442785fb13de02340088a0710a60364072833d07be0c3c0c48a7500a22d9c5488b7680a3232c464822d04122e2c0288b8b0bf627bc5038001012a06544e7878b0c4227344e1870c832b06dc34a85fb13de06540d3865d10060a0c328819d0a120ff420188b101160cac40b84fb0f120bd20dbc78b14ba2a8c4dc40519ae221ac08c849717862ddc118859709a2132c0288ae500b60acc0db82bb0cba23fc14e41b78f16083452e84ab144e077457b86a5048616b426d82630dae147c0db405196ce214c4648b8b1f3208244658011004a251400081650bf6093c15d865d00a2204407a8598849f0044682813d004a000419e830f14ea37fc5b3818919e604942bb81cb1d0e0ed43d58781079a3b642668f7706c23d9474d8b83011a375478b8543140e214c3c5859d14ba12ac7768ab5154613546c28a210e021d6417881dd1d1e17ac2948b31045231440a341b7956a2aec2b24095812a1f2407e850718322d52046cb67011a2a445bb41a1952234a20c4c00110462cba0b2cb6b025a32c20aeca0710a6000448c877109a2133c214867b02c6057412741638bf6213c12a87e703110236046820900222d9c503885300020cf41ef830f07aa161c4f788cb11d6) (ReplayFast.packedGroup 6 0x2d41ef8ae7021216f4106849705e5042657383df06620fc43ec85db1a620dec1be81c9102d0006046880b0c822ffc403880f05061fac2c585c315ea0464336842502120234141880b023201ac3e1864901061fac09c8af50b861fac3518b2d07e22fe42c4800082730a3c0a541098ce609545e4880307ee270c4e68109027206d425d849704620ae451089b913120c54313857d0576136c0ea40958d4627e44e78b4905722f5a000c3e70fb202d400086a313f203542a5886701fe1dec0ce8899055a28cc5a482f280d719340358009195d01ae141880b0b1618fc2128f77011a150c7b280831e2e361443589451a0a203c4038bff0c8219341318d711baa01ac6798097027a36342bb84f5197231ec6ee8c5f06ea002c1e586e1071a09041468ed9099a13546ff82f11d220ad438187eb0aca043c7cc81bb012a2f2426c825115ce125c26c88130022018c02242518cca09420ddc4d51db23c5c3f58e8709b22fe47478e9b00120ad42c48ea31bfe159438181bb14be3b8412b87111df632447e28a7b0022278c7c08f910bce127c1ac8c6d07a63e3c7be8f6d148a1514253828a851b18fc3f585c315ea19cc12a8bc910060fdc4e189cd021204e418a81b5097615f424b82b909b61af405d87510576075624b8231104228845398c3b12bd01ae04182910506202c2c5863f084a02344fc8ae701062ffc320880f100e19343248263051e341409e8d851b1a15dc27a8d71197237544358c7b1bba01ac198889f0bea3a6c26a8ed91eca3e6478b8dff051a05b43c082411846133465b870314be075404189ae83ab3f1430c81d510a10ad61ec843685230cc446241d59dda218a035c63f04c60a3c03581090b8627243f587450d16159c57a854b0abe27e40c984590536075425c83c311220b0c3c5428f91e2125c5fc8bc301363074033867684c7098c19887eb0b0e0a3c54286a315ce27e40098d190256071a147c6a311e22f0411882b90aca1bbc4b1426386621a8c3f583df17f208c400485870b12159437686ef0c6e01fc2de85b70f1635045118a2515d226520e3c5c5038e0b9425d4145950a0f8c3518ae700fa2cac15c83ea811b341409e880b1b0a36342bb84f51baa1934320894517fe201c4078f9901063c5c141858b04c605143e187c71bfe072c3c0886b02321244212885b1d36161c2c485f50df602343f585c313921b440a5408d9db2135411d84cd163e3f1414783310232216c21287eb05220464336808c852319bc5e4809506ba0fdc4e288af080a1d6c0b4840f01fe108c292829b11fa0a7c429863514de2962147cd71051e33cc04a835d0eb20bc42028c231d22199465b8ee10e063bec6488a7b0f160efc5998a450a8a20842ce428f86620e4424883e303672c9c21087708317123c1ee406b939201aa0a2c1b30316190413187eb17fe2f2403f863f0506162c0a284910cda0cc41ef801b026e2d6c22587468317020c5ff864104c605140c5428d9bfe0392128cfc51db23b8477d8c9114f60efc16087090bc506ce141863f0b1619b40418bff0c82098c0a283310c9a201c40787eb036609445ff864104c618fc141858b028a19b404642518cde2f2404a83f700fe252c025828d04a20f3a046c3e300fa02344a5428d8aca1bbc33f80a3080a016447e828f10a6236c46c828d057d0a3e33f80a30ae6101402c88fd10a60a34467863909621d6c457428d93a2271431a829106f1062e19883e310be0284052818a83670cc420e861309ce0ad442d8011036601642db80950ad2091442f82b101660d9a0a2c7eb0b8627243688bc900d6010c248814484c719045ff808305061fac2c5848f0f2606142108677023219b4131844117ad098e24783df058a0adc58983bb055509764a98cf484b715cc1688d4082031c4408042579db20c6a127c9f9137e26c440f84b914fe2892123c4970ee1090e63d839f005508fe21485ee847710744504213833a084a041c083136e18242c586410ce60f6c24b81170fc601c42a84141828204e40354239807e010c1c9408386620f7c041423193fe2f0a022c5890b0e0112041c083165108ae4fc8d34808b16f42db878b0f2e011430841e598da3e641e9418d85722a1a08dc9fd14e1020e11887c502361824141858b092e08ac5e189ff083a0e7c275818d1a5e1d440b584ad0946079415c8239059e0db403a80828473046c51786ef150d079624b88f3048e020e0f281df01061542115c11b069627e4573820f1a6a261c336839f0cb208ac0e48300810700d40a84055822a0db41d483a50eb605a40b5861d04ba015404183c08463190c0f88cae845f19640cb88b0845b041c299422b8a2614ec2ca4135937a10bc09a420990de08ba012c9070049078e14b812311c106d624b88f1055506b61a483d481af035c06c8502834327e42968678832b04f46c28d8c832716440328ad8831333cc4a28124830321344d287af11590596395823882c7375428e823e82bb189465b41298a3a334a080c9e70cf903c66ee80e58a3a2dc206fcef90e063c3c52f8a7b075d03766df85de81b7138c52240958fd62152035c7eb00d5023613780ef092201b608c8a1480a32ca41474025937a036a008c129083a05740088025086a01440c480df0bf6023407880950bf233cc1c08dbf05c202ac0c08a0710a61aec5568a270f16))) (q (ReplayFast.packedGroup 6 0x125c059410f801600042c5872d09221fac1c883e3066206cc25f811f0345002e087858903a601544fc8ae70b0e17e460b8a7302b21e2c308869b038e3bb409a8f171eca33cc1c0886b1b0a36345c083b5037635c411a8c7b1796002c3708bf3128a3e642fa8fc509aa3b640f580091bfe1e041c68d050eb20904266870114be214453d8f0f1df232dc61184d91d3507ae198830e83a706ec08c81d50662074c18741d589220adc3c9843f088604dc2b08747009e03ac01a864683a700043f5872d195e12fa0ddc0010fd61cb402a85870392213c5f981bb00121abc58f8ae713f2073a0ddc0010fd61cb402a858903760cc418741c793f2071a0e7c6a3150a15cc19882b70f2610fc09b8c5500fe148c45188971451072654285f8838f116c27841bb826a1b2c186410f8bf6043a0d8c3e310463332087c72d0b0e2fcc4be87eb00aa06c408c8001116610cc21a8cc70d5e1a0c55a8ac3021e23e424b853310420d5a0d8c19d0a9906a61fd8ee0830303e411641699b1a15da0acc10513a904262c580ff02d103c60d881b4813f2bac39685c30fd60a6c2b58697084611bc60c83f101fe06a204acdd501e102364358c7a80c713d40e58781043d015602a83df00c61804046811906620f544f7846b0d25023603186010b6e1cac1ef80551e2e3a1c7bb80010fd637547cc8119013e3bb419884d509b22fe41ea8e9b1a0a27bc4a2813d001236146ff86af0d0636342bb83b50f56072c3c083cd170602343f580630e561804000805517f20f7c19883d513de002434186af023214242c385b713f22b0c55a8aab108616cc31e89410f16091c24b84350866134423e82110b4a0aac26f815904661bac035408d9f8a27e44278b1f0a8606045738f65025e0234573858709aa3bb4300872b0d4604242ae85a3096618f43c5820d15120a1404a408d90d62ddc24b8c7b152237740728e8f0c963a8c38080cd14be3abc7588c97115223b4046824d02e61984035412f997206ec6b8409f894e018e0008063160617ec08c89f91816161c601869280c717ec02a812f09b23a6c3968fc51f3237541ef8f171d0e00043f5811913f20cc426a8bf907aa34144f7884f027a00246c28d8d1bfe11bc357857703962c7c1da87ab0f020f345c1809f0fd604bc000805517f20f7c19883d513de0024237858713f22c044168d2b1282242c031409f9dda06047b281c71a0a04f40e58e87076a1eac3c083cd109e251439687eb0d4615ac0dd8109013e0c4c3d28438838f35c44358cb918f637740728e8f0c963a8c3808a5f10a229ec7878ef9051e0fe462f820482133d947438b831baa3b64266870114be214453d8f0f1df208a40848107048637720ddc5ed19e61bbc3fe418187be0cc41ea89ef17f21fac0c582b70f2606144bb8ba103da10fc21080430046315414b865d0a460224027813706e6196c4e583ab075a0dec15e89390b9a060435b88ac8283256c23e412f8e5a015419e830f07be0f544f7800909b2185c00087eb0d5e1a0c087c5890b0e00445738ab500c60a6c4a081cd0f4a171204fcaf5106e26e202ac7eb00021cb43048b290fc20154087809f160608aa04fc72d07b62ca43f584bf0c121f8419883df0f0a0d2c0b3842f0d9608ba02ac0010fd61cb43048b290fc2043c2c38055132210bc55c81d312820f7c04f882480ab1cb400087eb097e06c43048b290f0a1f84097858b021e07c412c8bf300aa28f413081410f2a18f42ae405596520924097825915ce0d241ef8ccd0022015439686090ad60e640e7893e80ab125c5e1866904d2131c398807500a9050645a88bb021e1dcc5bf8af50c1226dc0a085c300021fac5d980630f2e07343a4876103ee1e9414f41b58502061c12c415d8e5a2ca4430400180021cb20abcddd01c9011e023856e8293321c1fc412b8fd62c7c571812a828f18245948024808f081c023408d9eee1c4433e8f911f02278c53d8f0f1df20fe464385c90d42023209ccc2302b9046e74782b482133a1c5c1843701ca3a3a078cc7b01e102d663d8ca2811b07dc3b04083895e2dda035c6bd007e200a023ca6114c6148c2d7823c808b0fdc339400181062ffc320808d0002011c05a80470506202c2c58119084a020c5ff808d00d61f0c00087eb0d46180c0ab817b02d2149c07f8a9106622fe41ef83d5150a1a8c3f58ae70bf201f40228108816b046424b8bf91786161c05985f9113622741e240b387be0cc401f80b3183a02dc033821102921d6c1994097950a1a8c3f58b1f15ce27e400981c71a31011e141880b0b1604642128f7710d602340418bff00d61f0c2a1800106623b64682813d1b0a36342bb84f50f8e37fc3c081cb1eca375432489451f323c5c743849712fa2fe45e183df079a0f542668589008e202c03587c71bfe21ac68289451b0a162c1418083011a00045ff897d0b0e0cc41ef83d517f202d467985ed1baa04f46c6857718f6377407284f50f023b647438e8f056a3a6c751858903960f342668b77152208c408c84251eee150c7b28649100e203c7cc8f17163e04e47e28257190e3abc7588c9711da051a023cd71051e33cc04b82f11d1e199415a82571f8a07ac2848ac300222464263843310860a6c023811a828f22a412641398d461f0c2848ac3028e004464a884310ce131c2688433008d02d635187eb0166) (q (ReplayFast.packedGroup 6 0x942051cfc519ea19f47c88f8113c629ec134894519e624ac5398d0503b9021668b892708a101de0058f770e5a00043f58dff0bf614bc31f875d0d5e0a0c0428ed901d6002c39685fb0eba1fac357856500ee2e2c0518ce101ae203c3f589f915ce08ac3518a8515ee04ac1f684091866191451488970cdd01de000800b0e5a17ec3ae87eb0d5e14bc04284d51db237fc67983811b0a363466f84f50f02072c1418dd50c7e251478b8eed1ae221ac11a809504821334380803d049a3be47878a7b077e34141788e9100ed03ae4fc8ae70102043437e80eb039104362a1815903023d941ef84d5070236146c68cdf09ea1e040e585fb1e2e3bb46b8886b092e01bc11a80951f32037c7e281ad104227bc3cd8449110e0c2a075c8971171033e1c08d8d19be17b40468156807b0adc01e82a500de15ec4fc84c2810b1cb431f85fb0fd6170c57589c91776092429a8085139619cc5ee85a7091e225444486450d7a1014204817302ee1d3420080cf0b25035e437888304b5033e2e187eb17ba03aa047c5fb0fd620ac0a540858bf62b9c4fc872d139220fc34581930ce6116428c40779f323c5c08c823b10b63f1404284bc80df0cc4200804b054a31ba023c7eb0295006e35185fb0fd62bd42b6859f094a188400d89c3101e201c132401b99f2069a000c60900de2ca4000820f06950006679838100de36146c68cdf076a1cb41ed84d51db21fac25f800105062ca43218fc519ee3a6c3048dff1dda35c40b6886b046a31ec5e5878100ee375404a8241049a133477c87011e1e011c037872d07b633dc047807f0b7a006c037872d0fd612fc0008b290c8633dc30489bd10e2033c08683c5040e08ac0bd8aff15ee115406b401b8e5a1fac25f80011652279400d40479eca150c115834b070e2bfc7cc810f16522b9c4fc86090fd626f443880470c221a8434d842f021a06e41ff80d6821f3a1c7478d0518be2514010820505e20bb41cb89e3077a1c5c1c7867d0db23e444c88c511f0220945b78f7701fa1a3200dc2b707be04dc00d8b910eea17344cf840881af279420440cf8c1233dc037872d165221c404785b70fd612fc0008405081a08ac0bd8aff13ca1d74197408f811e01dc037872d0fd612fc1418b2907b604641a58167069a13dc0778659004222c43fa83f70782077c24d408f80de1cb467b87eb097e000430489bd0c0e109c5e4820710e226f43968b290fd6279409a884f0cc6102450488db11220afa03bcb290c121fac297406f9652023c5c5807719ee0d241ef801309ca1424067806f131a26444c9840901ae01fc2de85b7021e206c1b783ab092e173417d40d793221a8c3f5872d097e27e4573831f05121d840fe824e80df023c67b801300de16dc087801080df023c67b86090fd6035c31786090026046437684970c8601bc4108164821f18246a0856b10f627d2067c6a30c121fac4db85c315ea1dcc06b8d4116fe067408f407799ee10f42db8a8510e226f422286090fd6004c067825b0f2e0cdc4298225132e234403b83fe811f2ca46b88dff05163a1c67b8eed17163d942a1810f09ca023c0afc4d519e60e046c28d8d19be0ed4435823518f62f2c1cd86e10f020e341e68ed9099a1c0474d8b83012a074c77c8f0f070e125c08c894d1eee1c447cc8e8f0a12375419a83df1786341462f84d1128a081417882ed072e278c7c08f910bce127c1ac8c6d07a63e3c7be8f6d071e1b6462882291161043e5c5828b092e04643f585c30472043c04783df01760942087c9b70fd618242e1815f04722bd41f48497023216c408683150afe1b6c28f81db039a0fbc087428b99ee21c408c860917ca1eb44f280130812235c11d853282b317ec081815884d33bb439782611df1098e776870109a909861f2862307f1037e120824d099a037a12ccc3319e103e67b28eed0e0a297c07c80cc8203361411a809481f33d9411480f918ae040212bc893081109463c188e28203212c080424d9d36308c0e9403d807a0c641ef82b7091e0bf2047c5fb114901e61f1833106e205dc0b984c300f2023a124c349069a33d2123c65d0b7a0aaa121c65d0b96194211fc341107508ce7488ea30a5108be3da8bc4845b3a1c628408f811e0a72110cdeb044237a2083c01f003a2dca07cc0f301f22cc2082c105020e2cc2114c015002e2dca10fc37f0be508464fc84f083ef1cb40df41ed93f22ddc5488c9f092e00fc5e183a311e207ac15c806706aa0a7c15d875104de05420f5c8f11786026c33b41d3996e1ed408d418b892e2f0c01f818b107a29cc596829f074623c415d826f01361d444f58676838f11e4215845e837712a420b848083472c0c115417b937608f204fc119092e00fc1f3853d05e60ae4539809e8283046424b8af505fe022c5bb81410d7a1fbc351811e8283055464e411f8b760bfc1f88c78821f2bd43c786bd0b8205ec3c6829e815305043b8409f853e0aec3a886bc812f12a421481190909015633386548027002c08c823e801717ec005805500021fac396855f0b122fcc009814b0d5e002465740138e5a015400589c90b860004368863d0aba101414d80a9013d002e2fd810f0016161c5f987eb00021cb408c805500262fcc3f580010e5a12fc0048cae80270a443578683023e213c39680970dc61bbc33085830f4a004a08fc1eb1786) (ReplayFast.packedGroup 6 0x114344804913f200040a2804e80573f141a5822b034610bc78b845f1a0a185c09e81950eba15dc02383b50f5600ac3c080de809f1bbc0c6899a80930114498800080573d9409e83b50f561e046c28e8717060f34266870114be1c4433e8f911f02278c53d8f0f1df232dc0828107018e00ac0978094808f27e43518ae70dfa1d2c308888b110208f46198a311456234a022c03d0d121b3436587e90e5a2bac67b825d12a614242fd8011100a35044d085bb0d4606742f8403d8002046424b8047007a2ca45e180b308bd00f601e872d15ce27e4023823f00020e8c01f811903ce1964022403d807a3c5c0298d7112d60b8c1da80470002135476c854310d602447bb8dff1dda117c024811903a901267b284e50f561e047cc89af1f8a040406f403d80a61cb430a875d13ca21c40a6803d0c2a213c0358049009d014e573872d0102011c4fc8001007e125c08c805300f21fbc3c2806e808f125c08c8001008e0164594847703d501660238001092e046402c845f178607ac0338c1c80b325f43968ae713f2064c0d08081008e01dc000803f092e04643ee802113ca004c1f3882105ea206462182b9013e23bc20488cb146228840a0869b1765011e000804700b2185c22f405980b21fac0a5405980ee27e441f845915ce29cc08c872d0eba064c57b8aff0b8e08f45bd80590002011c124889e80b311544ed80590696248400285810d3901de3aa800080d7000415b862b11be2794438800b0811001642688d70009014e30a805280bf22cc219843510462cba02cc83f13f200041738013038a319434240538c2e0d6a027c87113ca213c01e89f915ce2ca4396834b0456103422a84090b1210bc34d861114c228ac518853e80932b9c009840911b2235c46d845508161c3429984b903560b2a023c6151652017a022c9d9060100f6590817a8037123c0244001800212a45bb400180023c5c6798381073637fc7768f77001600f47cc801b1db2135419883df1a4617ec1ea8e9b1a0a27bc4a2818919be0ed437080451b0a17b40468bcb0f020e340238001007a006c0228331061e17ec58f8b250fd61e4c4ff8ae7087e073c09b8d17009e008c3d440479eca150c0238dd5019e090461181d301be133477c8fc50e023c3c2848a5f14f61c444f18f811f22179c24f835118da0f4c7c78f7d1eda291417680531d0e3a3c7518c870452041c275860f0a9206744718b6f102e197409040538d462b9c4fc81c90e9622e2023c46b0232125c409404599e60e041cd8001007a006c682818919be0ed4370894506620f7c1ea89ef1a463a6c2fd84d51db23e647bb8f171bfe3bb46b8886b0232125c5c3838510422f2c3c0838d008a000400d81190662075418740459eca150c2358dd5012a090461181d3099a3be43808f0f14be29ec38889e31f023e442f3849f06a231b41e98f8f1efa3db452282ed04663614178401b807a3e6458f8b250002002c7bb872d1e2e33cc1c08dff1dda020c74d85fb128a01146ea80470a6a36147438d8d19be13d40e58781079a2e0c00d85350bf61fac2b68aeb0b862c7c592872d091e1e4c4ff844101aa1a8c5eb82471a3a0c1428d8a7f0c0a1c4c54686b911da0bda00dcf6513f2150c06a8d05019e3a3c3258ea300a61cb43f585c315d61a8c1f889f90bf6020c1a485090022067400d88170932022c04487710aba15442b582a11832084c14d40539f8a22640668af7188e0cc43b5801b0ddd011e0228dd51bfe000401e80831d363e647bb8f1719e60e047768d7110d60e0c27a81cb0f02011c04785431d0e0f345c18b87012a3a3c3258ea300a6046424b882113f22f0c5bb85fb15d6170c00587eb0692019455a84d100b60d5c15c8a7307be16041ea806b13de05544a740539f8a03e477c8261040a361462f4047808a000401e8aeb0b861fac0238b77095a125c0fa8bc306620f7c18780850a420f5413c87a907fa0224029881707c21cca022c0010bf6202c08c89f9092e20841138331060e30dc2c0804507a900f6000800b1eee1cb478b8cf307020e6c3f58dff1dda01dc74380a31db2135419883df0bf61abc6c282831b1a337c1da86e108ea25142978dd509ea1e041e684cd0e0201640518dff00ee33cc1c0872d0fd600042fd8d851b1a337c29784f50f0237544a286af02323ddc24782b7048e2e2c7cc8fc509aa3bb476c8e8707020e6c6c28d8d19be0ed43708475079a1334380828307be0cc43968f17007a3a6c68280cf1d1e046c7518ef91e1e29ec1df82c1148a0bb4643807b16dd01667b28ae70a86020452f871101ae1a8c7cc8d05019e046c77c8f0f14f6278c7c08f910cfa3f1426c81ad002227bc02c85b704860fc4275839f033a238c40b800306fa08342b040d79e2e13547768ed907020e6c6c28d8d19be0ed4370847509ea1e041e684cd0e023d9452f8ae70e5a02042a18dd5023235c4435806f046a025474d8e8f02363be47878a7b13c6317c10282ed148a0e9c0af8fc480f701ec6a140a380ee3ddc39680010fd637fc2e18aeb0bf614bc35780a30fd601dc31f85c3047633d404240a38102028c1db80d50d46330c008819d00b217c42ae40a395d627e42a18f65070236146c68cdf03963a1c27a8781079a0a0c78b8d7110d608d404a8e8f07b2192c1318a5f0e223e640518065092e18fc5bb805b0566)))) (q (q (ReplayFast.packedGroup 6 0x3a1a01dced909aa0f7c0f6824d10ca0f5452f8a7b13de1c445da81fd03ee0d440f28f8f1066292477a812102b2202c0bd803b00aa052c24b80a882bf2a1412540e58fe2202c608856b0d05035e45f8b6716d604b40d2815f0692138406b87711052124c5f8407f96ce013403f800106922ddc5618bc3098e13445fc83df07aa0ff41ef84a3095a127432c8119069218ec39982170aa200d44ec829d03360acc02d407f917e2f0a026cb6701060584072804d008a14c2026c0e516ce00040d7819d005614244fc801102c20d242fd849d044610cc21a84c7198e19fc0fa83df07aa0ff43998ba7102e013403f808b06fa1544150847105361cdc2ae873d0dde1ba44d98aad0ef9088e5e18b6682c30f7c5fc80e516ce00045e184c7023219641a4816106920f7c1ea83fd080603945b3800117861344263849d00ca2ddc0fa805b0e660d945d3416180ea066c2a8802313b1035e24480d681cb2d9c45f8bc2800f058400340b5816a0392110c5fb154907b677684d503d618940f6421f81ea104c105819f010103ce0798caa843b37546b8886b05e10856083822916620af418041eb9d3607ac0f687b510f9077e74d898503bd079e1b18ed8836f08a46458b72835306dc0d4408f83ce187c04741219d3604820efc1490f6a077a0eec1db0f6a0772109c4d503cd0846232817e841f152418e8bbe841b0c842ec8e9105b9081e1f98271052505a65b3813d02d101de7c88076840b3e4424f41fd9f2233720fcce9107b101e67cc807883ef3e64364408f87ea023a0f8c4cd011d07b6463870083d70fd438041e787ea1c0a0efc3fb07f107761fd8ee283b7321c77140c781ea031a0eac55916cd07360298d850bda13cc0e68b66839f0e34066418f8f02063c06641cd994621aa0e4c01b1ec904fe0a1813f17510716104848c837704640c387ca83371634180407580ea066c08a412b892e048c49240dd9216280426940d59b7e2d9c1c08d8501aa371c09580dc83733a6c628405380a62d9a0d9cb0b02f5062e0c58b6a83633bb426a886482db36145b3816c81bb037443541ad885214145b341ab813e3dda0c9c1931599068e50980a8813f028c7cc81bb00f23d947b6809e82ff03d40bf4195960227e457288f509a5064e6178ad28113022414d418d9dda135416b418b80022d9a0c4c3b91365060626a8b5682ff03a45a64115974e0db466c836881e3097c08a80f082f7299c600414196ce30b200ec01500390226231845b03f101365d3804d102d007600e87bd175a312200dc50f055e03f400d8089028105b6095855882cf15ac5d9886c805712b401541658bf61fc42b6411f936e047c5b585fb0e86169c357415f98822daa07cc2b701f102260a58089033611820adc743121a2b320accdbf1baa14740ac40258bfa00920acc559174904be5b58115025e115c14188c282ab17ec0aa41578cbe25ea0aac80b1815053639a85fb165219fc09a414b825a04cc34040c781de05cc06341458a1e1ef20a0cccf003504e61c08d8501a904de19884f71a5e09f414e412f98ba2daa063c46d018d0216170808481f30f7c07c409d853a104404e412b99e616fa092ce9b0f022e0c0e98b71044104861198ee0823f23ec675410f8e76064a063c21b0221027e1a8809f018d043610e8728820b27e43bf404586620112080ce9b045e0cb207cc33f090d03de7c88f6d1efa02542da40eb8542254a06fc82702b503661f38b6b014e0f3a003c809000d01565318a610872174402a40d7894633a206ac86b0429014e4358052819f01bc1a840919eda0242066ce9b0df61ed41e640c79f22179c03740b39e160e3a051c4c90e2d027e2648f82812b278c38b409193c63e0a047cef90e09023636f86e4810b0e6c370407b8dbe1b8203ccfc50e3d01de7e286d280df3f14367406b97aa087a015c50d005501460288b6a80cf154c5b54063892a0f8202fc0d902fd016609c824c80a704945c0404f899a1c0a009c001009e004c0298bc3086610d419e804f0362004a029c21102ba0d3444f404f87c62f0c000841d0876107c108815d069a06ca009cbc30002013c2c5800b002607dc08b842d08562522027c001009e215c0248a9116ed013e08c800110ae27a401f84970ac618cc410800b119623bc5738b0102ba07b2024c9e9088d011e1ef85d2800300040238331008b01141874047800207c4657400993ca0022022c3df069e002201ec8fb147900ae1438800800300042548b7680031cb40008dff1dda3ddc01e87e91f3200ac5948b1f1e2e117c1f38d050c2e0294050813d0f5236147b28d8d15ce27e42a18577008a3b6426a8d2306623a6c1ea89ef008e00ac0008b2900bd011e7e2800b008e2ca41f3833107aa27bc4fc86a315ce117c30b8b1f164a1f0c67884971372184415c8284808f1a0c40580471d0e018c7588c970e1a26e415c899a808f27e437e888b11021022022c001007a00ac594845f014a02843d48b2d0fd21cb430b804509fa03544fc8d2b0a26011c0158001165200f422f80a501421ea459689f9009d011e341828307ce0cc41ea83fd080627e4573811903ea2f0c4cd853d03d6159c1b180f700e6062c13b8003044501160158001165226ba015c03d1f3200040488f770e5a37fc77686890d961b340228ed909aa25f474d89f90a8601247b2802b007a) (q (ReplayFast.packedGroup 6 0x3d45b582a302de1fd42518199037a0b3c4c1402380220024000803d16d5001e4a98950800300040048b6b16ce0cc458189f90bf6213c01187d5163e001a011c023000200245b5880b109e17ec5b3873906622c0c4fc807f163e001a03fc4970cb20f7c63f87fb0ab6066a011c00100122dac4278b6706622c0c4fc81a1163e001e40585fb02aa158c029830702f6300c61e85110b0230dc2c389db0ef21db41ea8a5b07ee096464280070c61006e74d8c2303d5000626c838100122dac5b380011b7e0b8405580851bfe1e041c6851d1baa04e44228b710482213c2fd84d513f23c5c7768e9b184607b400d8b1f01061fc40b68ba503be06c453d83bf00fe292477a81211db22b940b280910d32008c65982f88047008c7bb8562812300246ff851d1baa2dac5b380011b7e020c0b68ba50146008c7bb856280ff2d9c0048b6b002201fa011ce871e2e00246ff851d1baa2dac5b380011b7e004409c884516e20e0417080ab0f023a6c61181df036229ec042838d048207b41df89850fe22fe41ef85fb09aa3bb407280f71492123c15b87930886061468b8ef50aea008c0ee82550af2314432e810d16dd020e008800916d633cc1c08b67000236fc17080ab010a37fc3c0838d0a3a375409c884516e2090474d8c2303da251468284d51e2e3bb46b8886b0ac62e1c7bb816303be26140d88a7b077e03945248ef503ba3614080401b99e60e040048b6b16ce00046df82e1015602146ff8781071a14746ea8011027221145b882411d36308c0f689451a0a17ec26a85431e2e3bb400d867f1b0a35c410e886b041a077c08081b103ba29ec1df8ef51492011200dc38100122dac5b380011b7e0b8405580851bfe1e041c6851d1baa004409c884516e2090474d8c2303da13542a18f171dda027c0b68ba503be06c453d83bf01063c5c0048dff0a3a37545b58b67000236fc0088139108a2dc41c082e101561e0474d8c23013e05b45d281df036229ec042838d048207b41df898509aa150c7768ae501463a1c0678f770e4a006c0758f65012a01e41ac806f03fa02445248ef503ba3144114806301f9033e008800916d6027c0518e871e2e37fc28e8dd516ce00046df8139108a2dc41c082e101561e0474d8c2302da2e940ef81b114f602141c6824103da0efc4c287f107be17ec26a802b0a863bb438880cf00f229241ac8ef500de07740fe8c51176a3abc7b2849700c60c7415b8d170aea041c09d814304aa09fc4a140839db2048477a8a490105027e679838100122dac5b380011b7e0b8405580851bfe1e041c6851d1baa004409c884516e2090474d8c2303da135401585431e2e3bb46b88659092e04644358063170e058c0ef81b114f60efc0978f17001237fc28e8dd516d62d9c0008dbf002204e44228b7119e60e0417080ab0f023a6c611886b1ae22e1c0b181df036229ec042838d048207b41df898500c619644a28d0509aa150c7768ae5028a3ddc392809f01d6292407e8ef503b6361408041459d363c5c0048dff0a3a37545b58b67000236fc0088139108a2dc4679838105c202ac3c08c2310d635c45c3816303be06c453d8085071a09040f683bf130a251468284d51dda033c5248ef503ba3614080412f9db2048477a8a49023e01d404f8f76823f0f7c15b84f701de04dc2b0817508ce05fa083c4f7036e293c234817e81fb03f40a2850f064a0ca40838c4916e608443b740eb833e15e40758cc280ff039403f8f7703920242051c7f10abe1cd42b984c10535020e05180cf00f23ddc1ac801b00de3d9404140458356033a01ecb2913f223ec5728773007900265b38045032e002201ec9ab007901160228b6700cd01fe2a1807e819f326c38c8079019e0d6203fc0a300fd03de74d8b8300223d942a18bb503fa07b40378a5f06a21c4403c40e599361c6403c8351019f01bc2a181fc80ff01e40fe80ce80eb326c7b2854301ed00465b38d2700220672029c49702322082008cb670022014c03f842913fe17f458189e500ea2a445bb407f96ce2f0a03ac157187a300c405812e80a72d9c4be851d00fe37fc6ea8b6b16ce00046df80e50a12007403a816d174a33cc4a28d0500a60e040e583b50f561e044228b7104823bb476c84d519f612d47bb8011066a13ac2fe85431eca3a6c126812107be27940a681b11dea06341cf8e87070e02545da81fd040a0d440f28f8f106602cc36c802b18a208a410a8497040e083c624865d102e0a0c650407596d600041ef8119092e196419a84eb073e01d43a88c6703ad039603f8b670022039434a811e81cb01fc5b380e4823f2dac2fe8b290a6e047a072c65916d6000403284eb01ae016c5bb40d786ca0acc59f4083812207f203fcb670022002614082ef001232ba026ca7b00772ed40fe40118022020c5b3401196ce01fc74d8349009a3c5c7768cf307022ad45558ac1158a2b0c00880d700022c9458f85fb1b7e2e2c17085431eca01146ff88b309a210a42658f771a0a04e44a28d8501aa13a42f6818f0f02308c01d8e9b1bfe33cc1c080011b7e0b8409c84e90f02308c0c789451b0a17b47b285430fe23bb40b2883d01ca375400e851d03aa2e944c281df011e297c38884d5036229ec5da81fd03ee0d440f28f8f1066292477a81dd029616a42598b6f150a08b20a5c56b183214ec5b98c5102be) (ReplayFast.packedGroup 6 0x9bc0108557082226cc08a801700e227e4031802b1652011c2618087053a0aa4058829707fa038c0fa8c3480970ea41b6404982ee09bc245854f00831dbc399887e80630f8c1fe83a501960c8c20a402180520cc459480310026005c02189e5006e09bc03e8b1b13f2018c1f1802b13a604640cf8579004221c402080131772067c30a826f00fa2ca408c875b07520e9420880e901ea07a45748049094618743b78299043e022c049404981ea03a41d283a902321c2c34880d30b1e0212020c9b306da19c402082b90136026427784c307420e741fe81ff040605e40b88c651462289a01bc013008600ac4e980370aaa018c02183e300fa23c40108497041e0d8c5d34037808615541d140318026010c018807d09d609bc00b8bc308661ffa018c037008600c41f18b290662125c2c6807d0e722c0c4fc8c7f012234bc3ad803984de04642ad8ab0806f1ce45818b290326243c4888036806323ec5948ae513f226d200bc3310086029401781170b16279430a8031002e00e44b9862900a100e6021801304de0674284801d017600e41d18cbb016900c60218615022e27942c5803105422ca4009826f023201dc02180a5005e0a84594833101d2015c0258b030e72012463f807d0129015e0748043014a00bc19889d300ae00840e181c10aaa025202bc02b0026010c4e980e913ca0294017803105422ca4198826f023227e408e8057074601f443883e300c60f24208809f02f22d640a683390d7a0ae4181407780ee185408b89e50b1625cc057407793a602d41f18b1d00ee053409a8ae911ee195c0a787410102022c0a9820a81770f8c4b840af87c601de052803104de01f458640579652004c14e8057010e00745748081096e2b5a01cc2e7178500a6014819d033e06fa014c0af00ee010c009826f07920f8c03e81f5067a32a4275897104320db401480a1014a075a014c03902ee018c1f1807d04de046446080c1018600a430e876f02d502be42b8043037e241c12987410e8611c443a881b11e101de3b98b2904a62172021c00b13f2000458089070176134c5748195001206fc0cf863b165201dc359860916ce046424b8253028e2ecc23880af10360cc41ef82f300860b7c05f829d06be0af469d40bb96ce019a005c017001502d601f83a3004609bc24b89d3023205443a88915004102160bc80848167280c39a8952814721ac5b3409f8ce202f4164409d89de07bc068836c812f0f9c14b8033017502561f185f68083011c020836c81231ce403080410ce1021e2898b03003902162a78b8c810704b40da8932802f005c5b38083001607ec219843514ea000422e80f08107002c0968b6680ff09ec089407792221d0c566406589d2063a030cb031351016e5728953152d012e39c8b0311f62ca40c940498e7624440c9401380260022023c9f918fd0116198889e807b0ac42eb402f826200ba01ac26f007e125c4ba86270d79004e00b801316d5002e0d68b6716d6002c000806510ae2c041a28009033a349c275803d109e27e45728001160217ec3f88165125e20f401a89410f162a2453f8a83053e0ae449b893d03c22a6c155403d8cb2035c02d403582ca335a005c00913f200045808b6b001613ac19e83df033a2f0c5bb82070c76132c54884ad062216741ab806101fe299c51d858105062044084875105660622005c5ff0c121782004c0090bfe012c5fc400996ce019c004856316cd002624b80010012011442789e91602215c1158b1f16ce002c08c8053006a2b2405488cb14ce16b425d4035800227a401e400996ce025c0008045067a0f7c03088570016002401e84970232014c11880491196165c5e18433160202a452987d10f1603fc14188ef0fa618cc023808b006a120a02dc05b16ed012e5b3804b16d6097c616404b80020572022cb6712f900f6000810301e5009e4c286250291008e00b8b6b00262d9a00fc9850c4a31a200bc9d316cd004665c80b48013000400582da800300245b5801100022ca400b81a1020a244448784190e722d9c4fc8b0316721824405807e802f2d9c0048b6b00022ca430480230cfe062c0a68021092e009c00b801f0fea04fc60c858f0d9a11c4217881b07be0bca013c001002200245b58023029a00840c58b671652182433f89f9004e18ec00e8ae90a26130c2698743121e059c217402796e600440048b6b0002062c01e84d51dda3b646ff802301aa0e046df82e101561e040a68e8702362194042838d048233ec28e8dd502da2e940d4818d077e3bd45b3854316520f7c022858d01660a7436c804b0371008e01184d51dda00246ff8cf307020044000818b1b7e0b8405587810a3a37546b88383108a2dc476c8b6710d62e1c0b181f903a621944a28d05010a0e341208cfb0232196424b89f90a862dac594802b06620f7c031858d023e15247b28387004e0af42ad817313b209ac01a8083033e1fd41418d85041a01dc3a0874317662794304808b0fb62f6c2c4858108e210bc3eb4077902e143c27f8f77149e1c44634818d176a01dc1ac81fd00dd009e5b3865900460f7c2c68549066200044f28011001227e45b586091652066c208829d15d22e6c4d982bb010e027415c8027092e00840de81c305d61d4a013c01d0a26143c3a684d30e821d0c4cf85ab0b12194c14187bb0ef60b4c013408384e6))) (q (q (ReplayFast.packedGroup 6 0x25ca002c009075a0ae44fc83e3160600d458e800501d21044001878b053e021c229817a80f70cc403d803900ee37fc0118dbf1a0a04f41708b6b00261b04171806500b6004476c84e90f02093402786ab109e1ce45818047163e1f3c0418b6709522dda041c5151282024c1828587107206c203dc0170012016c3558b67160600dc03d84a916ed01ee004802300fa0f8c4a0800301060452009c0170012023c22f800900ee2dac39c8013151e27e430b852b1a222c7c21c807b00122c0c28087790c521952047c009002e27bc19885f2802727e4581801310ae27a42ee8849180601ea009c03900ee37fc0118dbf0026361402d8d0502d213a43c0806509aa3b647768cfb011e01dc340408f802201ec12681b1012501ee5b380fb0012005c33a8d1480b72d9c047834d00ee2dac58189f900b62a44254830702f601ec4f7822080f7005c2f9800880b7005c004807b13f201dc5b5808f069a309c581805b16d6005c00489f900e217cc4f785fb0cea161404c405b82f6016c28a85f314ca27bc110405b8012005c03b8b6b069a2c0c05d8b25163e2404481873900b617cc4fc807716d62c0c4f7860d0b1210e4316864e80f7002403b8b6b011e01c4480890300f615ac340408f80ee2dac39c8b03016901ee00480e70722078a03bc00913a62d9a01cc0171e2d00664f7833107a900560048015003200e203ac95505b501ce29c88ca80c7018c004406781c20a5a031c0211a3d015e00480730bc900ee004826d0306032402b40258822176a005c149011d00265b389f900022c0401d80bd10ae031c0688009091e039c0c280f9052e333c150847d017210c406181d9019500260128e87007601dc0008857001236fc031807b001602ac058851d197a0e340668e9b017a3b645b38b01092e04642b18067002e02a47bb8dff14d2299c092804f00e9009601d8001004a2fe4000803b00ee009478b80091b7e018c03d800b015602c428e8cbd071a033405e8ed916ce02b45b8824d009e158c06b8092818f2d9c5b58c2d04bd01de5b3897c80eb0024005851d01622dc4743887d1e2e000401d80bd1db22d9c6ea8dbf02fe1724634818114f61b5403a849707be2d9c27b80ef089e1d7c07c8cee80eb01d406d8c5102da2e9201dc03b182a2dac5b3819f1266097a01dc00100762d9c03b825e81730004580848f034500ee00080b91db22d9c0048dbf00c601ec00580ab0162147465e838d16022dac6ff8b29163e2c945b88f1704820f7c06e8a7b00762dac691403b849a215c02786d5018e2d9c78b8001017200246df806300f6002c05580b10a3a32f41c68b7104823b64126804f0daa215c1ef85fb13f22c0434a84970232158c054803b0a46284c15b84f7018215d41a68c54818f196424b81190ac602a401d80c7026d03766ff8b6b1a460024005851d01622dc476c8063015632f46ea8dbf1d3609340c0801f02da2e9206bc009001614740588b711db22d9c03180ab197a37546df897d1d3609340c0801f02da2e92025c04100950186020806080b7010402d407f808201fa03ac04100e9001e020800681ab010406e40d380820652068c04102b5033e0208190819701042ea405f8082017a037c04100dd030e02086188183010426940bf808232fa05ec041140902ee02086788173010454a40b580822262044c04115a1014e0208ad48017002c5b384a916ed002e00b83310112014c005880b13f200042cd88bb0a8d002e0008b6700160f7c5b583d5153a0a041bf85db07150226021830e80a7000400b83df0662014c1bf83d480a700045b389f90366002c1ef83311366176c15c8127011216740294089800229942c080b5002e00044f48331061e010c53a815712e60a9c3c58589011102d65b5880b147502c668280091b7e33cc4a281cc815f24c4000408f811e013a056ce01030e37fa01cc751007100466c281691ae22d9c6c2886b0021028e048804c813f2ca422f409d80f219da04cc56702462e3c51340959dda0ecc432404b95ca012a049cf6514f60e1c01dcf771eca150c01d404d9dda09340d881f10099013e76c84d5009d02466ea8128810b2114042408b867600f2043c44d0f21020e0cc8082810b2d7c0518c7281070a542bc407984de038c4ef400b801606545b5825f0281015e10c83b0809b297c026403b8e2200ea026c711009900ee01d8056809b013402b40678376019a02bc057008201e203bc197010501be50384c4804f009c0ef401f803e048202bc05706a1004e6c28b67002636fc18b402380460022031c0091b7e0e04170405780de0102028c38101562d9c17080131b7d012e3a1890319850126020804915fa005a024c1950001010e30b80ad16d5010600b800b16ce26ba01bc00d001e0912018c347046d00be572810e802f005c021826680532ba4164809b0ffd005e00b8b668043029401740178662010c03e83e3006e005c277804a802f010c00b817704de018c01580310092008425180410c39008608c847c802f00dc01483310026005c021826f00fa27e403183e30042155c04e841113660ae402887410e8616ac02b804307c6004c03e826f0aae10444d982b9022a2ba403880e3160e0a5c24c809b0ee1015e5d480570172168202bc02b0086004c137811903e602d410c87350109014601b833100860f8c009802900fa) (ReplayFast.packedGroup 6 0x15c14b4007802e0024006800f0ced000601e80030012004c01580070abe000423882a10e861d0447e883f178627fc1f386c500f2002c583830907a2162412b4007800600f42af80010e6a11c2000c009000e000c41f801d178627fc22c8009002e00f4001802b107e00744e78a630b9e2a14501855f08be010c39a80b30022010454a800115ca27e45158a2d1132101c4a9879f01b1004614d80b5096628c446e85710b0e01ca003c03f001200f4003809f0017147401e8003001200ec01b802b0072274c6ff800500a21e041718d711baa36140088c2310d617d4069808d039e2f0c00e842b1a0a32e40b1898503be002c0104007892e147401e80030012004c01c8037007600ac5e189ff00a6034c08c886b04de35c477680051baa02344e98dff00a21e040e7801d002a0b542ad8611076628d4682810b0122308c00d8093012a009c3058162800b2f0c0098017001200f400189ff00c22c9458f873907ce117c00c80430856202c0028055034e14542c48006803b0024001803d00e20074014802d17c2107c2108647012e208c150804916ce157c667802508e2012c00f402d8012000c01e8013005200745b389f90062347c01282a1009600bc2af8471005a014a017c009003a01c45b380e70062123c04b4029801201e4004801d00e2078c20f8030803b2d9c014801c805b00f44fc856b005e1cd450b802c805f00f400180130e6a135c17c402d9466219a014c41f0f2500760048013000600f468f82a1004a00746068029010100760048003007a347c03180e7104601c466781e313a6012c05d802d007a000c01180090542067c238801d0abe0a742a0803306a500b602f801e80531d044a94025801200f40738823013d007e2b5803d0006004c004802b109e27e402582a100be00bc05f856505362bdc1a687e50fe613b434c8a471466292c17c83e7005a1efc1e880de80272b940014011807614740428d051971000e00b8bf90012005c02d8b67000612a409981c6800700241f18b67002600ac0048039007600dc00880af1db2029c6ff8d05027a0b8401a806509aa3bb467d800309d21e0402187d50126024402c81b0802701e43628659104603a40124011801200dc01d803d0056000c00980a71bfe341409e82e100b600d4274878100ca2c045b38d85005227e410480d10ad635c4008886b1972308c00f81630e72011a001c03b006e00e4015803d0012029c6ff8d05027a0b8402d803509d21e0403280431db21f0c5b380030052016402780930362017401c803b006e00ac004803d0086029c6ff8d0500b600d43e180031db204f417084e90f0201645b3802900ca013c04981b11602004c4fc8c15054e01e40e2890d008a022202ec05d1045004e01d802b0072005c004803d1eee029c6ff8d05027a0b8402d803509d21e0403280431db2004c60a87c313f22d9c0148f650a86000c0268b01008a017404e80d5011224342b54013801200e4015803b1eee029c6ff8d05027a0b8401a84e90f0201940218ed900ce00241f18069001200f402d80470e82067c03c86cd08b6004a034c823055a2062033c0af1eca150c03382ad104601e43ea80a280cf00241f18818800700ec0488c0b0005011e004803d1602016c037804700ce208c03c89f901a215aa033c00900fa074202dc03b006e00ac004803d1a0a04f417080a71bfe3b64033880b16ce361405581690f0201940488059009e00a4034801700120cec1f1805b055a01ac4d940698012008c41180b716ce02942bc83e301c6125c036858d175100a600480a5014200a2033c009014e019c411868100f100a60148cee80cf01740158009007600a40538dff1a0a04f41708d8502d213a43c080651db23bb426a8cfb00b61a04008405d802e002403e83e300d60cca02dc03700723b6402c81b10e4a024a022c01700120cc42f9837f00d100f65b58009002e2bf201dc0231b7d00de0158e9a803f00e401389850426024c00f81b0805733dc5b340298116002200fc18101a63b6400f40218362024a009c07f0011000e004801700b6000c0098b6701ce3452009c009068e00f2002c017001201dc5b5805b16060014060834d006e000c01e80090006347c5b340058012000c02d83e315d20cc413e802316ce00ac1c4807d007a1284031817d0822152407680f503d2044413684668007002400b80450012005c03b8b6b0026341401a807b00062ba406780230e722c0c02d80470f9e00a44fc8b1f000a0cc401b8dbf027a0b8476c8dff0042004437786e9144900d66c281688043008c6df806509d21e04010402988b6162403a40218072002426a8eed19f601c412681b101262a843b4812a800b005c004807716d60cc4427805513de17ca001c00900b60cc40118013026601f41f1836906da183c0028b6700060084534817e80432d9c011833113f2005c00482b9137203d410d802b074a0ea4038813300fa0f8c01b802100120ae413a86b503d21264043402182fa0084136861d018a05bc04d820100cd008600482b9005207a463280868007002403b8b6b0026016c0118133066201f41f1836906da183c0028b670572213c4fc841100061e2c4dc802104ea0b32010c009004200ec0118b6b00560e941d4813300fa0f8c0be861d059e149c163858b0a621f3c01a80c5016e00a201ac3d100ba)) (q (ReplayFast.packedGroup 1 0xf401d8009007200ac011801d1eca274c6ff8bc3000a3754028808d0f02073c069854300e200046c2800715423ddc6828169012223c4026809b03ce) (ReplayFast.packedGroup 0 0x5b3851d0006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x804a00000800000004000a00000000400080008a0240000a0200040000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x804a00000800000004000a00000000400080008a0240000a0200040000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x804a00000800000004000a00000000400080008a0240000a0200040000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [30, 45, 53, 55, 74, 77, 85, 87, 91, 107, 122, 157, 159, 174, 207, 229, 231, 234, 243] 0x804a00000800000004000a00000000400080008a0240000a0200040000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j16.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 27 ≠ false
    have hv : Q7.OrbitH7.ext p d 27 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j17.mpr trivial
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
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j18.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 53 ≠ false
    have hv : Q7.OrbitH7.ext p d 53 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
    exact (j5.mp hpred)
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
    exact (j14.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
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
  · change Q7.OrbitH7.ext p d 121 ≠ false
    have hv : Q7.OrbitH7.ext p d 121 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]

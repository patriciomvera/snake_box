import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x38c358670c818e30843046)) (.fork (leaf 0xe61ac31823) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1de3ac7386f)) (.fork (leaf 0x16a2744c895) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1c23646a859)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xde19c27847)) (.fork (leaf 0x15e29c4782f) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1d61ec35863) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xd212423809) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1d239c718a7)) (.fork (leaf 0x20220438861) (leaf 0x12163b272))) (.fork (.fork (leaf 0xba16c2581b) (leaf 0xb6565234)) (leaf 0x1722d454839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10210d) (leaf 0x1da3446688d)) (.fork (leaf 0xce18c23827) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1762744d893) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1ce394718a3)) (.fork (leaf 0x1021e43b869) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x1722d44a835) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x3a43c86d0d61a834c61052)) (.fork (leaf 0x1de1bc2782f) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x13a2340e80d)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1da3ac718ab)) (.fork (leaf 0x19e27c4788b) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xc6d8623e)) (leaf 0x2023045f8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(low h 99 [100, 97, 103, 107, 67, 35] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 13] (by decide)),(inc h 1 6 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 0 (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 90 [92, 74, 26] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(low h 105 [106, 107, 109, 97, 121, 41] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 6 4 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x19e3346588b)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x111197) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1c237c6789f)) (.fork (leaf 0xf21d432835) (leaf 0x10de14426))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0x2023fc4087f)) (.fork (leaf 0x1762d4598a3) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1a233464851)) (.fork (leaf 0xfa1b43284d) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x79072)) (.fork (leaf 0x1c62ac51883) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1e23a4738e5)) (.fork (leaf 0x13623c45883) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xbf57723a)) (leaf 0x17a2ec5a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1be3446788f)) (.fork (leaf 0xf21a432849) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1da3a4728a5)) (.fork (leaf 0x1021f43d875) (leaf 0x13783e))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x1d239c728e3)) (leaf 0x2f85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1b235c69857)) (.fork (leaf 0x1e61dc3a873) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x14227c1081f)) (.fork (leaf 0x1d62b4558a3) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1a224446889) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x10218428821) (leaf 0xce595242)) (leaf 0x1ca334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(bitC h 10 1 2 (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 4 3 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 107 [108, 105, 43] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(inc h 8 5 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1a232462889)) (.fork (leaf 0xd219422825) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x114a27)) (.fork (leaf 0x1ae2644b893) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xfa1d439865) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xd219c32863)) (.fork (leaf 0x1622bc48831) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x1e2344678c9)) (.fork (leaf 0xe21b43582d) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x5)) (.fork (leaf 0x1422744c821) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1de39c53867)) (.fork (leaf 0x13224444809) (leaf 0x125643274))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xba56d236)) (leaf 0x3e85e0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xe21a433865) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1161f5)) (.fork (leaf 0x13a26c4a88d) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x1d639c718a3)) (.fork (leaf 0xfa1ec3985b) (leaf 0x13683c))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x1de39c678c7)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1ea3646a895)) (.fork (leaf 0x1021c437869) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xda1742680d) (leaf 0xbe15c0f817)) (.fork (leaf 0x1722a452889) (leaf 0x1646c1580)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1d638c5586b)) (.fork (leaf 0x11018f) (leaf 0x13466127c))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xca58d240)) (leaf 0x1c634c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 2 7 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(bitC h 57 1 4 (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 7 4 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1a23346588d)) (.fork (leaf 0x1ce1dc34867) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1b22644a889) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1141df)) (.fork (leaf 0xf21dc33857) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1762dc59833) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ae35469893)) (.fork (leaf 0xde1ac3382f) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x2943283504e09812c2100a) (leaf 0x12620c09803)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1f23a473869)) (.fork (leaf 0x19a2744888d) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x10815d) (leaf 0xc357f23c)) (leaf 0x1822fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1be33c6384f)) (.fork (leaf 0xda1ac3184b) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x112a23)) (.fork (leaf 0x14227c4781f) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x1021fc3d83f) (leaf 0x1388c0))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xb255d2b8)) (leaf 0x1822e45b839)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0d817) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xee1cc31833) (leaf 0x105603262))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x1622b41882d)) (.fork (leaf 0x1d62bc5588b) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1a62cc49883) (leaf 0x1408d0))) (.fork (.fork (leaf 0xd619431823) (leaf 0xd1d9c336)) (leaf 0x1ae33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 102 [101, 104, 70] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(bitC h 46 1 3 (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 53, 5, 101] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(bitC h 45 0 3 (by decide)),(inc h 5 4 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(prev h 0 5 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 31] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(prev h 9 5 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x19231c62889)) (.fork (leaf 0x1ca1b432863) (leaf 0x124898))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1de39c678af)) (.fork (leaf 0x1aa2744a815) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1b23544c859)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xc214427811) (leaf 0xbe16c2784b)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1e2344678cd)) (.fork (leaf 0x1d61ec3582b) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xb214424809) (leaf 0x2023fc60881)) (.fork (leaf 0x1c22844f89d) (leaf 0x155ea4290)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1ce38c638a7)) (.fork (leaf 0x18622c41803) (leaf 0x12363f272))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xb8569236)) (leaf 0x17a2ec5589b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1da3346284d)) (.fork (leaf 0xee19c23827) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x17627c4d88b) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1e6394718c3)) (.fork (leaf 0x1021e434859) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0x1ba354668c5)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1aa34c62855)) (.fork (leaf 0x10616f) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x7a0d40e815)) (.fork (leaf 0x1ce2dc53827) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1de3ac658ab)) (.fork (leaf 0x31c3385709e11e2284300e) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0xc8589310)) (leaf 0x19631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 2 3 (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 51 [59, 35, 19] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 117 [119, 101, 85] (by decide))⟩,⟨(low h 71 [69, 67, 79, 87, 103, 7] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(prev h 6 7 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1d63346584b)) (.fork (leaf 0xde1a433847) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1722644b889) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1ea1d432855) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1e62d459893) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1e234466851)) (.fork (leaf 0xe21bc35867) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x640a813024043084)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x15d6b3564)))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x1d239c72869)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x13c848))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xc157b2f4)) (leaf 0x1fa2f45d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1a233c4784f)) (.fork (leaf 0x1d21a432829) (leaf 0x129822))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1ea3a472865)) (.fork (leaf 0x1021f43a85d) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x1ee3cc738e3)) (leaf 0x1f22e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f81b) (leaf 0x1ee35c69857)) (.fork (leaf 0x1e61d439833) (leaf 0x103e00260))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xea1941a825)) (.fork (leaf 0x1d62bc558a3) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1a625449883) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xce19431843) (leaf 0x122894)) (leaf 0x10f1c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 101 [102, 117, 37] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(prev h 4 7 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 31] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 9 1 (by decide))⟩,(bitC h 33 1 1 (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1d234464889)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1ae27c4b893) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1fa3746689d)) (.fork (leaf 0xea1cc32835) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x1d239434865)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1e234467851)) (.fork (leaf 0xfa1b43582d) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xb613425843) (leaf 0x5702e)) (.fork (leaf 0x1822844e821) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x19226444809) (leaf 0x126e46274))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xbd5732e4)) (leaf 0x2f85e0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1d21a433865) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x107145) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x17a2744d81d) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1e63ac718c3)) (.fork (leaf 0xfe1ec3585b) (leaf 0x11762744c))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x1de3ac678cb)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1021c436851) (leaf 0x1308b0))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1d22e454889) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x14224447889) (leaf 0x13f84e))) (.fork (.fork (leaf 0x1021842e851) (leaf 0x121812)) (leaf 0x1aa334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(cycle h [50, 52, 114, 116] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(prev h 3 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x19a32c4684d)) (.fork (leaf 0xee1bc33863) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xfe1dc33857) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xee1642b847) (leaf 0x17a2ec568ab)) (.fork (leaf 0x1e62ec59893) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1e635c69893)) (.fork (leaf 0xde19c2782f) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x1322240c809)) (.fork (leaf 0x16e2a4538a3) (leaf 0x1606b9296)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x10e1e9)) (.fork (leaf 0x19e2444788b) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0xc4d82302)) (leaf 0x17e2ec5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x1d61bc35863) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x109147) (leaf 0x2023e4748b9)) (.fork (leaf 0x13e26c4b81f) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ca31452865)) (.fork (leaf 0x2022043e879) (leaf 0x11f637270))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xb4561234)) (leaf 0x1722dc4c839)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1b235c64859)) (.fork (leaf 0x1e61ec39863) (leaf 0x106e06262))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xba15426845)) (.fork (leaf 0x1d62ec5582b) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x1e23bc738cf)) (.fork (leaf 0x16a2744a893) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x123896)) (leaf 0x1ce33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 50 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(bitC h 51 1 0 (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(prev h 5 7 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 1 2 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 10, 90] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1101c7)) (.fork (leaf 0xd219431845) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1de3ac678af)) (.fork (leaf 0x1aa2d44c895) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1b235464859)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x10960b414))) (.fork (.fork (leaf 0xc214427849) (leaf 0xa213c2684b)) (.fork (leaf 0x1de2fc5782f) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1a233c668c9)) (.fork (leaf 0x1d61ac3182b) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xb212422809) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x14227c4e891) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1ee39c718c7)) (.fork (leaf 0x12622c41803) (leaf 0x12263d272))) (.fork (.fork (leaf 0xf616c2581b) (leaf 0x11b806)) (leaf 0x17e2f45d8ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x1a23344684d)) (.fork (leaf 0x1ce1dc37867) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1762744d81b) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1d6394718c3)) (.fork (leaf 0x1021e43a869) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x1ea2d452895) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1111d3)) (.fork (leaf 0x2dc3b83f0700de1a83304e) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1da3ac658ab)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x13e84c))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xc758730c)) (leaf 0x18e31461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(bitC h 34 1 1 (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 13] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 93 [94, 95, 85] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 90 [82, 74, 122] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(bitC h 40 1 2 (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 39, 119] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(prev h 6 5 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1d6334658c3)) (.fork (leaf 0xde1a433863) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x13225c4a889) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1be35c6789f)) (.fork (leaf 0xfa1d42a835) (leaf 0x10e615428))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1c234466851)) (.fork (leaf 0xda1942682d) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x610a212422843084)) (.fork (leaf 0x15a2a4528a3) (leaf 0x15ceb2294)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1d239c728c9)) (.fork (leaf 0x19623c45883) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xc05792f0)) (leaf 0x1fa2f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1de3446788f)) (.fork (leaf 0x1d21e434865) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x1021f43d85d) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x1ea3cc728e3)) (leaf 0x1722dc5a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1be35c69857)) (.fork (leaf 0xf61d439833) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0xda19416825)) (.fork (leaf 0x1d62ec568ab) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1e23b4758cd)) (.fork (leaf 0x12e25449883) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xcf597242)) (leaf 0x1aa33462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(prev h 4 5 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 107 [105, 111, 43] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 8 7 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1d232462889)) (.fork (leaf 0x1ca1b432845) (leaf 0x12581a))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1ba3546685d)) (.fork (leaf 0xfa1d439835) (leaf 0x10c611266))) (.fork (.fork (leaf 0xe214426811) (leaf 0xee1cc33863)) (.fork (leaf 0x360300588ae1582a048030) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1c234467891)) (.fork (leaf 0xda1ac3282d) (leaf 0x12c828))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x7)) (.fork (leaf 0x1c22844e891) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x19224444809) (leaf 0x125e44274))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xbc5712e0)) (leaf 0x3e85f0bc1762c84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xd219c32849) (leaf 0x1288a0))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1f23dc798b7)) (.fork (leaf 0x13a26c4a81d) (leaf 0x14b68f28a)))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x1e639c718c3)) (.fork (leaf 0xfe1ec3986b) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x1a233c668cb)) (.fork (leaf 0x1ee2fc5b897) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1aa3144a855)) (.fork (leaf 0x1021c437831) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x4207c0e81b)) (.fork (leaf 0x1722c454889) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x11318f) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0xcb58f240)) (leaf 0x19a324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(low h 88 [87, 86, 84, 96, 72, 24] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(prev h 3 4 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,⟨(up h 91 [95, 75, 123] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(inc h 7 6 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x19a32c6288d)) (.fork (leaf 0x1ce1a433847) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1b22844c889) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x2023846f8a1)) (.fork (leaf 0xfe1dc39857) (leaf 0x11161b268))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1e62dc59893) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1e635469893)) (.fork (leaf 0xde1ac2782f) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0x18620c21803)) (.fork (leaf 0x348390560a814a28842024) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1d239c54869)) (.fork (leaf 0x19a2744680d) (leaf 0x12de54278))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xc3d802fe)) (leaf 0x17e2ec5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1de37c6784f)) (.fork (leaf 0x1d61ec3686b) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x2023e47a8e9)) (.fork (leaf 0x13e26c4b88f) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1ea3b472865)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x11e635270))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xb355f2bc)) (leaf 0x1722dc54839)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1b235c6a859)) (.fork (leaf 0x1e61dc39833) (leaf 0x105e04406))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xea1cc1a833)) (.fork (leaf 0x1d62ec558a3) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1e23bc758e7)) (.fork (leaf 0x13a2644a893) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xe619431823) (leaf 0xd2d9e33a)) (leaf 0x1ce35c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 82 [81, 84, 86, 66, 114, 18] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(prev h 5 5 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(prev h 0 7 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(prev h 9 7 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1b232463889)) (.fork (leaf 0x1ca19431825) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1de39c5786f)) (.fork (leaf 0x115195) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1c23746a89d)) (.fork (leaf 0xf21d439855) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xe214427811) (leaf 0x1a233c2884f)) (.fork (leaf 0x1622bc56831) (leaf 0x1518f2))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1a233c66851)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xd216424809) (leaf 0x2023c470881)) (.fork (leaf 0x1822844e899) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ee3bc738c7)) (.fork (leaf 0x18624c41803) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xb956b236)) (leaf 0x17e2ec5589b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1da3344684d)) (.fork (leaf 0x1ce19c23827) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x3e83f07c0f51c83505a074)) (.fork (leaf 0x1422744d88d) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1e63ac738e3)) (.fork (leaf 0x1021e42c839) (leaf 0x11562326a))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x1722dc598a7) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1ba3646a895)) (.fork (leaf 0x10a16f) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x13a2540e815)) (.fork (leaf 0x1722a453889) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1de3ac5586b)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0x120890)) (leaf 0x1a632c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 2 5 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(low h 122 [124, 126, 114, 106, 90, 58] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 91 [92, 89, 83] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1d633c6588b)) (.fork (leaf 0x1ce1bc34867) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1422644a889) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x3bc3f8700df1b43584f05e)) (.fork (leaf 0xf21dc39867) (leaf 0x110619268))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x17a2d44e895)) (.fork (leaf 0x1762dc59893) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ae354698c3)) (.fork (leaf 0xe21bc2782f) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x1e23a473869)) (.fork (leaf 0x19a2444688b) (leaf 0x12be50278))) (.fork (.fork (leaf 0x2b83703e0600ba1502601c) (leaf 0x11e88c)) (leaf 0x1fa2f45a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1de33c6588f)) (.fork (leaf 0x102169) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1d239462865)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xb155b2b4)) (leaf 0x1822e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1be35c4b857)) (.fork (leaf 0xf61dc39833) (leaf 0x131832))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x620bc1682b)) (.fork (leaf 0x1d62ec578ab) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x16a0e41a833) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1a625c49883) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xd159b244)) (leaf 0x1ae324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(low h 111 [112, 109, 107, 127, 79, 47] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(low h 46 [48, 42, 38, 62, 14, 110] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(bitC h 51 0 0 (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(prev h 0 3 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 90] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 9 4 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x19e334658c3)) (.fork (leaf 0x390360680ca18822024) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0x1e634c59873)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1c237c6b8cf)) (.fork (leaf 0xea1cc2a835) (leaf 0x10d613424))) (.fork (.fork (leaf 0xb215422815) (leaf 0x2023e440879)) (.fork (leaf 0x16e2d459893) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1c2344668c9)) (.fork (leaf 0xe21b43284d) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x6704e)) (.fork (leaf 0x14e29451883) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x11e23445883) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x11d80a)) (leaf 0x1822f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1a233c6388f)) (.fork (leaf 0xe21a432829) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x17a2844e81d) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1da39471865)) (.fork (leaf 0x102a03) (leaf 0x11862926c))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x1ea3cc6a8d3)) (leaf 0x3d85f0b816e2c84b036)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1d62bc568ab) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1a224447889) (leaf 0x13666527e))) (.fork (.fork (leaf 0x1021842c851) (leaf 0xcd593242)) (leaf 0x1ca354628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(inc h 8 3 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1da374688cd)) (.fork (leaf 0xee19c31827) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x13e2744d88b) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1e639c728e3)) (.fork (leaf 0x106a0b) (leaf 0x13583a))) (.fork (.fork (leaf 0xee1642b817) (leaf 0x17e2ec578ab)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x3a43c86d0d61a834c49052)) (.fork (leaf 0x1de1bc3382f) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x19222424809)) (.fork (leaf 0x16e2bc548a7) (leaf 0x160eba572)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1de3b4758ab)) (.fork (leaf 0x19e2bc4888f) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0x11f88e)) (leaf 0x1fe2fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1d61bc3584b) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xa212423809) (leaf 0x10ea1b)) (.fork (leaf 0x17e27c4b81f) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0xda0f41682b) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x2022043c861) (leaf 0x139842))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0xb5563234)) (leaf 0x1822e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1c23646a8c9)) (.fork (leaf 0x1e61cc31833) (leaf 0x10760740c))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xea1942a845)) (.fork (leaf 0x15e2ac4782f) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1aa2d44a893) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xd4da2246)) (leaf 0x1ce35c678c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(conC h 2 (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(low h 105 [106, 107, 109, 121, 73, 41] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 117 [118, 119, 85] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 54] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(inc h 1 4 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 10 4 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x10d1c7)) (.fork (leaf 0xda1a432863) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1aa2744c895) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1f23646a8c9)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x10960b264))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xee19c2b847)) (.fork (leaf 0x17e2bc4782f) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1d61ac3184b) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xa212422809) (leaf 0x2023fc7b8df)) (.fork (leaf 0x14227c4e899) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x20220438841) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xf61742d81b) (leaf 0xb6d66234)) (leaf 0x1722d44c839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x1da3446684d)) (.fork (leaf 0x1ce19c31827) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1762744d88b) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1e63ac728e3)) (.fork (leaf 0x1021e43b839) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xee15c23817) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1ea2e45a835) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x10f1d3)) (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0x12f82e))) (.fork (.fork (leaf 0xda1742884d) (leaf 0xda1341680d)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1da3ac7186b)) (.fork (leaf 0x19e2bc4788b) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xc758723e)) (leaf 0x3045f0bc1702c050040))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(bitC h 34 1 0 (by decide))⟩,⟨(up h 50 [49, 52, 54] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 13] (by decide)),(inc h 1 7 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 11] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 90 [92, 122, 26] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(bitC h 40 1 1 (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 6 5 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x19e3346584b)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x114197) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0xfa1d432835) (leaf 0x10e615266))) (.fork (.fork (leaf 0xba15422815) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1762d459893) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1c234466891)) (.fork (leaf 0xfa1b43282d) (leaf 0x12d82a))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x2102202402803004)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1f23a4738e5)) (.fork (leaf 0x15623c45883) (leaf 0x12964b276))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xbfd782ee)) (leaf 0x17a2ec5a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1be3446784f)) (.fork (leaf 0xf21a432829) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1da3a472865)) (.fork (leaf 0x1021f43d86d) (leaf 0x1378be))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x1da3ac728e3)) (leaf 0x1822e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1be35c69897)) (.fork (leaf 0xf61d439863) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xde13c25847) (leaf 0x7a0d416825)) (.fork (leaf 0x1762b45588b) (leaf 0x1686c9590)))) (.fork (.fork (.fork (leaf 0x1660d419823) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1a228448889) (leaf 0x13766727e))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xced96242)) (leaf 0x1ca354668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 4 4 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 89] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 8 6 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1b232462889)) (.fork (leaf 0x1ca1d436865) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x2023c4748d1)) (.fork (leaf 0x16e27c4c897) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1ba3546689d)) (.fork (leaf 0xfa1d439855) (leaf 0x133836))) (.fork (.fork (leaf 0xc214426811) (leaf 0xea1cc32863)) (.fork (leaf 0x3603c0588ae1582a048030) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0x108115) (leaf 0x1a233c64851)) (.fork (leaf 0xda1ac3284d) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x85)) (.fork (leaf 0x1822844e891) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x15224444809) (leaf 0x125643484))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xbbd702de)) (leaf 0x3e85f0bc1762a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xf21a433865) (leaf 0x128820))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1ba2744d895) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x1d639c71863)) (.fork (leaf 0xfa1ec3585b) (leaf 0x1368bc))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x17e2dc53897) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1ea35462855)) (.fork (leaf 0x1021c437851) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x13e25c0f817)) (.fork (leaf 0x1d22a452889) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1d632c5586b)) (.fork (leaf 0x11218f) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x10aa13) (leaf 0xcad8e240)) (leaf 0x388690ca18c31061842))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(low h 88 [87, 86, 84, 72, 120, 24] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 3 (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 3 3 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(up h 91 [95, 83, 75] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(inc h 7 5 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1ba334658c5)) (.fork (leaf 0xd219c23827) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1722844c889) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x116a2b)) (.fork (leaf 0xfe1dc39867) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1e62dc598a3) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1e6354698c3)) (.fork (leaf 0xfe1bc3582f) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x10914b) (leaf 0x14620c11803)) (.fork (leaf 0x3483905a0ac15029442024) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1d239c64869)) (.fork (leaf 0x19a2b44e88d) (leaf 0x12d653278))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0xc357f2fc)) (leaf 0x17e2ec5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x19e31c4784f)) (.fork (leaf 0x1d61b435863) (leaf 0xeadce252))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x2023e47b8e9)) (.fork (leaf 0x17e2844f81f) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x1021fc3b86f) (leaf 0x11de34270))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xb2d5e2ba)) (leaf 0x1f22e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1b235c6a899)) (.fork (leaf 0x1e61dc39863) (leaf 0x105e04262))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x1622bc1882f)) (.fork (leaf 0x1d62bc5582b) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1da394668ad)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xe619431843) (leaf 0xd259d338)) (leaf 0x1ce33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(bitC h 36 0 4 (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 82 [84, 86, 90, 66, 114, 18] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(prev h 5 4 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(prev h 0 6 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(prev h 9 6 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1a232463889)) (.fork (leaf 0x1ca19431845) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1de39c6786f)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1c23746a8cd)) (.fork (leaf 0xf21d439865) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xf61ac2d84b)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1a233c66891)) (.fork (leaf 0x1d61ac2582b) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xd214424809) (leaf 0x2023e470881)) (.fork (leaf 0x14227c4e821) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ce38c53867)) (.fork (leaf 0x14624c41803) (leaf 0x13a844))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xb8d6a236)) (leaf 0x17e2ec598ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1da3746684d)) (.fork (leaf 0x1ce1dc33827) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1422744d895) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1e6394718a3)) (.fork (leaf 0x1021e434839) (leaf 0x114e22442))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x1da394668c5)) (.fork (leaf 0x17e2e45b8b3) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1ea35469855)) (.fork (leaf 0x108a0f) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xba1342280d) (leaf 0xba1540e815)) (.fork (leaf 0x15229c52889) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1de3ac6586b)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x120810)) (leaf 0x1a631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 2 4 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,⟨(up h 91 [92, 89, 95] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1d633c658c3)) (.fork (leaf 0xde1a433827) (leaf 0x12681c))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1b22644b889) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1ea1d432835) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1de33c5788f)) (.fork (leaf 0x1762dc598a3) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1a233448851)) (.fork (leaf 0xe21bc3582f) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x16a2b4528a3) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1e23a4738c9)) (.fork (leaf 0x13a2444688b) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x11e80c)) (leaf 0x17a2d45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x19e32c6384f)) (.fork (leaf 0x2d03a03c0700d219824028) (leaf 0x1298a2))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x14ee9628c)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1d2394628a5)) (.fork (leaf 0x1021f43683d) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xb0d5a2b2)) (leaf 0x1722dc5a839)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1ae34c4b857)) (.fork (leaf 0xf61dc39863) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0xde19c17827)) (.fork (leaf 0x1762bc5588b) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x720d419815) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x13625c49883) (leaf 0x13866927e))) (.fork (.fork (leaf 0xce19431823) (leaf 0xd0d9a244)) (leaf 0x1151c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(low h 52 [51, 56, 60, 36, 20, 116] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 62 [64, 54, 30] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(prev h 0 2 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 10] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 9 3 (by decide))⟩,(bitC h 33 1 4 (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1e638c69873)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1ea1d439865) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x2023c440871)) (.fork (leaf 0x16e2d4598a3) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1a233c48851)) (.fork (leaf 0xda1ac2682d) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xd613425843) (leaf 0x5d03a)) (.fork (leaf 0x1c22844e821) (leaf 0x159eac556)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1922a444809) (leaf 0x13b846))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xbdd742e6)) (leaf 0x3e85f0bc1762c85509a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xe21a432849) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1ba2744d81d) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1e63ac718a3)) (.fork (leaf 0xf61cc3585b) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x1b235c6a8d3)) (leaf 0x3d85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1021c434851) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1762bc568ab) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x16224447889) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x1021842e821) (leaf 0x121892)) (leaf 0x1ca334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(prev h 3 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1da344668c5)) (.fork (leaf 0x1ce1bc33863) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x13e2744d893) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1d639c728e3)) (.fork (leaf 0x1ee1dc33857) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0x1da3ac568ab)) (.fork (leaf 0x17a2e45a835) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x3a43c86d0d61a630849052)) (.fork (leaf 0x1de1bc3384f) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x15222414809)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1101e9)) (.fork (leaf 0x19e27c4888f) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x11f80e)) (leaf 0x17e2ec5783f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1d61ec3786b) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x13e25c4781f) (leaf 0x15269d28e)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x2022043c871) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0xb4d62234)) (leaf 0x1f22e45b839)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1b235c4c859)) (.fork (leaf 0x1e61ec39833) (leaf 0x107607262))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xda19426845)) (.fork (leaf 0x15a2ac4682d) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1aa2744a893) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xd45a1246)) (leaf 0x1ce35c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 90 [92, 94, 26] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(low h 105 [107, 109, 97, 121, 73, 41] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(bitC h 51 1 1 (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(inc h 1 3 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 10 3 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1111c7)) (.fork (leaf 0xda19431845) (leaf 0x124818))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1aa2d44e895) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1f23646a859)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xba16c2684b)) (.fork (leaf 0x1de2bc4782f) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1c2344678cd)) (.fork (leaf 0x1d61ec3584b) (leaf 0x12b826))) (.fork (.fork (leaf 0xd212422809) (leaf 0x2023fc70881)) (.fork (leaf 0x1822844f89d) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x1ee39c71867)) (.fork (leaf 0x14622c41803) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xb7d68236)) (leaf 0x17a2ec598ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1da3346288d)) (.fork (leaf 0x1ce1bc33847) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x17627c4d893) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1d6394718a3)) (.fork (leaf 0x1021e43a859) (leaf 0x114621440))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x1ea2d44a835) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1b2354698c5)) (.fork (leaf 0x10116f) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0xde13c1780f)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1da3ac5586b)) (.fork (leaf 0x19e2bc4780f) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0xc7d8830e)) (leaf 0x1a631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(bitC h 34 1 2 (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 2 2 (by decide))⟩,(up h 93 [94, 89, 85] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 90 [74, 122, 26] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(bitC h 54 0 0 (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(prev h 6 6 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1d63346588b)) (.fork (leaf 0xee1bc34867) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1422644b889) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1be35c6785f)) (.fork (leaf 0xea1942a835) (leaf 0x134838))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x1da3345688d)) (.fork (leaf 0x1e62d4598a3) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1e234466891)) (.fork (leaf 0xfa1b42682d) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x2402803004003004)) (.fork (leaf 0x16a2a4528a3) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x1d239c728a9)) (.fork (leaf 0x19626c45883) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xc0d7a2f2)) (leaf 0x17a2ec5689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1de3446784f)) (.fork (leaf 0x1d21a432849) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x1021f43d83d) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x1de3ac738e3)) (leaf 0x1722dc5a899)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1ae34c63857)) (.fork (leaf 0x1e61ec3a873) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0x15a29416825)) (.fork (leaf 0x1762bc558a3) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x7a0e41a833) (leaf 0x1da3ac728cd)) (.fork (leaf 0x16625449883) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x122814)) (leaf 0x3883906a0c818a30842044))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(prev h 4 6 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 30] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 9 0 (by decide))⟩,(low h 98 [97, 100, 106, 114, 66, 34] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1b234464889)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x12589a))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1ea3cc71873)) (.fork (leaf 0x16e27c4b893) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1fa3746a89d)) (.fork (leaf 0xea1cc32855) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xba1642a845) (leaf 0xf61cc35863)) (.fork (leaf 0x10e1b1) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1c234467851)) (.fork (leaf 0xfa1b43584d) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x87)) (.fork (leaf 0x14227448821) (leaf 0x1596ab292)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x15226444809) (leaf 0x126645274))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xbcd722e2)) (leaf 0x3e85f0bc1762c85503a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xd219c32829) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x1f23dc738b7)) (.fork (leaf 0x13a26c4681d) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1e639c718a3)) (.fork (leaf 0xfe1ec3985b) (leaf 0x11762726c))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x1da3ac668cb)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1021c436869) (leaf 0x130830))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xba16c0e81b)) (.fork (leaf 0x1d22c454889) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x12223c46889) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x1021842e859) (leaf 0xcbd9031e)) (leaf 0x1aa324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(bitC h 23 1 0 (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(prev h 3 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(prev h 7 7 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1ba3346584d)) (.fork (leaf 0x1ce1a433827) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1b22e44c889) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x2023846c8a1)) (.fork (leaf 0xee1cc33857) (leaf 0x11161b434))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1e62ec598a3) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1e635c698c3)) (.fork (leaf 0xfe1bc3382f) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x12222408809)) (.fork (leaf 0x10e1a5) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x3d03e0780e91c832054068)) (.fork (leaf 0x13e2444788b) (leaf 0x13d84a))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xc4581300)) (leaf 0x1fe2fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1d61b43584b) (leaf 0x12a824))) (.fork (.fork (leaf 0x101147) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1be27c4d897) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ea39462865)) (.fork (leaf 0x2022043f871) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x11a804)) (leaf 0x1f22e45b899)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1c23646b8c9)) (.fork (leaf 0xf61cc31833) (leaf 0x106605262))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x20230440841)) (.fork (leaf 0x1d62ec5588b) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1aa2644a893) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x123816)) (leaf 0x1ae33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(bitC h 17 1 0 (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(low h 116 [114, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(prev h 5 6 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 64 [63, 56, 128] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 10] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1d232463889)) (.fork (leaf 0xda1a432845) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1de33c5786f)) (.fork (leaf 0x16e2644b893) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1c23746689d)) (.fork (leaf 0xf21d439835) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x20238440861)) (.fork (leaf 0x1622bc54831) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1c2344678c9)) (.fork (leaf 0xe21b435865) (leaf 0xf15db256))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x20238460881)) (.fork (leaf 0x1c22844e899) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1de39c638a7)) (.fork (leaf 0x18628c41803) (leaf 0x124e42274))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xb9d6c236)) (leaf 0x3e85f0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xca13424845) (leaf 0x10f1f5)) (.fork (leaf 0x1ba2844e89b) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x24c2983303605c0a013806) (leaf 0x1d639c718c3)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x115623444))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x1be35c678c7)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1b235462895)) (.fork (leaf 0x1021c43786d) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0xea1541a815)) (.fork (leaf 0x1d22a453889) (leaf 0x1646c1298)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1d638c658ab)) (.fork (leaf 0x10d18f) (leaf 0x133e604be))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0xc9d8c240)) (leaf 0x1c632c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 2 6 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(bitC h 57 1 1 (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 23, 27, 3, 51, 83] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(inc h 7 3 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1d633c6584b)) (.fork (leaf 0xee1a433827) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1722644a889) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1101df)) (.fork (leaf 0xf21dc39857) (leaf 0x110619430))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1ea3545a895)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xde1ac3384f) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x11620c05803)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1f23a4738a9)) (.fork (leaf 0x19a2744688b) (leaf 0x12c651278))) (.fork (.fork (leaf 0x10215d) (leaf 0xc2d7e23c)) (leaf 0x1822fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1de33c6584f)) (.fork (leaf 0x1d61bc3686b) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x18e15c23843) (leaf 0x1ee39c5b877)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x14f69752c)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1d239452865)) (.fork (leaf 0x1021fc3d86f) (leaf 0x138840))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xb1d5c2b6)) (leaf 0x1822e45b899)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1ae31c4b857)) (.fork (leaf 0x1e61ec3b873) (leaf 0x1318b2))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xde1ac1782b)) (.fork (leaf 0x1762bc5582b) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x7a0d419815) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1a626c49883) (leaf 0x140850))) (.fork (.fork (leaf 0xd619431843) (leaf 0xd1d9c244)) (leaf 0x1ce324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(bitC h 46 1 1 (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(bitC h 45 0 0 (by decide)),(inc h 5 3 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 99] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(prev h 0 4 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 10] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 9 5 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1d633c668cb)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x104139) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1c237c6b89f)) (.fork (leaf 0xf21d432855) (leaf 0x10de14266))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x2023f44087d)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1e2344668c9)) (.fork (leaf 0xe21b43282d) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x6a054)) (.fork (leaf 0x15629c51883) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x13623445883) (leaf 0x128649276))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x11d88a)) (leaf 0x1822f45d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1a233c6384f)) (.fork (leaf 0x1d21c434865) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x17a2744681d) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x104a07) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x1ee3cc6b8d3)) (leaf 0x3d85f0b816e2c853036)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xf61dc3a873) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xde14427847) (leaf 0x1422741081d)) (.fork (leaf 0x1762b4558a3) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x14224446889) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x1021842c821) (leaf 0xcdd94242)) (leaf 0x1aa334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(bitC h 27 0 1 (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(inc h 8 4 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302601c02003405004) (leaf 0x1ba3446684d)) (.fork (leaf 0x1ce1dc33863) (leaf 0x12789e))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x17627c4e89b) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1ce394718c3)) (.fork (leaf 0x1021e43b875) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x1de3ac578ab)) (.fork (leaf 0x1722d452835) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x3a43686b0d41a630849052)) (.fork (leaf 0xfe1bc2782f) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xba14426845) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1de3b47586b)) (.fork (leaf 0x15e27c4788b) (leaf 0x13065927a))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0xc658523e)) (leaf 0x17e2dc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1d61bc3582b) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xb212423809) (leaf 0x110a1f)) (.fork (leaf 0x1be27c4b81f) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1d239c718c7)) (.fork (leaf 0x2022043c841) (leaf 0x1398c2))) (.fork (.fork (leaf 0xf61742d84b) (leaf 0xb5d64234)) (leaf 0x1822e45a899)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1c23646a899)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x1328b4))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xbe15c27847)) (.fork (leaf 0x17e2bc5382f) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1de3ac738af)) (.fork (leaf 0x1aa25449815) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xd55a3246)) (leaf 0x1ce33c63847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 38, 70] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,⟨(up h 90 [92, 82, 26] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(low h 105 [106, 107, 109, 97, 73, 41] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(inc h 6 3 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 61] (by decide)),(inc h 1 5 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 10 5 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1d5a255c35d06b20a32254c1b5153112864aa8957051512764458885051d125e1f3850889270424085828c892322b4458828a891f0bec180828c890f3d247ac43ad875a3622242c3ad1b0d11fe1d68d8488e70eb46c14471875a3602170c2e1194111b61708c9e88d70b8464e445d85c2326a224c2e119310c5e18b8c9288830c5c648443f862e323a21ec317191910e618b8c8a863b0c7463a4433863a31ca217c31d18e110ae18e8c6e88530c74636442780163192212c379182110461bc8c0e881b0de4606440786f2302a1fcc1c917dd0cde19b8bde87c30cdc5ee433986722f421bdc339179d0c565e0837b062a2eca1efc37b175d0f7654b880087b72a4c3f343d995261ad21ebca930c150f5654b85cc87a72a5c2e543c794c20f063fe8992876f0f2c07d43b184e20bb2052c0a505110ebe6cd8d9d04e50eb66be80011afd0eae3b187650ece1da414783a99146229c55643a583622a621ccc9ff1532015a1c5c08300f10d0e4ac895b05150c8e5f38be9011d0c7663482ab18d50c5e64386c919110c4e63b8ae718f10b8664a82b3192d0b463228a9a859731546298adf185503be0758c3e8017002c6278c3f0396002c18c8379189e03bc6008c111846002c1bc81c9189e03bc6288c37187230ac60f8c0f07162ffa0e5cc1515ba305a077cc3f17ee2b4c5fc400b873203bc1bc8c13063230141a18bf5066e2f940e582d105c20c4c18b82cb00163d5c7aa8b748017002c5c142cb85962e4218bc31d17350c4e18b8ba885c30c4c5dc42d185a22f220e5c32317ad03be1bc831903920cdc19c8c271852305460b8c111802300c5fb8bf117be2f44077831505c22ec45d98bad1742072c5cf40ef978203bc5dd439986f20c640e48c3b187a30ac1c08c231822300c1c5cbef17ce2b345f443819856305456c8c1686f70dec5ce829b173d0dee1708ba086f3301c1588c08863307241a18bf283930de41bd8319062a0b845e18bc5177a2ec45d98bad174207245cf437b86722f4a1bcc33717c10d0e1a1833906462f521a1c33717c50ce65e5800317990cde5ec82a317b50c8e1688319178d0b4618982d1176d0c4e18b8313174d0c5e18e831717310c7618e83231eaa3d4c5b9432380162e0218ec2cb171d0c66168831517690b4618982d117490c4e18b8313172d0c5e18b83191ea63d445b8431980162dfa18bc2cb17190c5616882e117450b4618982d117290c4e18983151ea23d3c5b7431580162df2189c2cb17150b861688b9305c20c4c7a68f4b16d50c4e0058b7885c30b2c5c342d185a20b847a78f4d16d90b860058b7a85a32e24165ca951709002e5488b7680130024590800a858b002458f800a8587002458e800a857f002458d800a856f0024587800a800f002457b800a800b001455e80068567001455d80068563001455c80068007001455b80068003000455a8002855700045598002854700045588002853700045578002851f2a5c5498aa8851b2a545488aa685172a4c54b8aa485132a4454a8aa2850f002c5478008850b002c54680088507002c54580088503002c544800884ff002c543800884fb29e4005427b94ee002a13cca75001509de40c800684eb2054003426f9022001a135c80f000d097e3e8800284b31f3400142578f96000a11fc7c1001508f636c800684771b3c00342398d9a001a11bc633000d08d63188006846718bc00342238c5a001a10fc62b000d087631480068413189c00341fd8c4a001a0fdc5ef000507de2f6800283df17a400141eb8bc6001a0f4c5e1000d079e2ef800683c7177400341df8bb2001a0ecc5d7000d073e2d38002839b168c00141cb8b3e000a0e4c59d000506f6003859b000906be0038599000906ae0038597000906a600385950009069600385930009068e00385910009067e001858f00010666001858d0001065e001858b0001065600185890001061e0018585000105fe0048583001505f6004857f001505ee004857d001505e6004857b001505d60048577001505a62b9800882cf15bc00441658ad600220b1c565001105862b0800882bf1534004415d8a9200220adc5470011056626c800882af13540044155899e00220a9c3df001105461ee8008829f0f5c0044147851a0012099c28b000904c61448004825f0a1c002412d850a0012095c283000904a61408004824f09fc002412584fa0012091c27b0009044e11f800081eb08d400440f382d20012072c1670009037e0b2800481b3058c00240b382c20012058c15f000902be0ae8004815b056c00240ab82b20012054c1570009029e0998000814b04c400040a3825e0002050c12d0001027e09580008127049c000409181620012043c0af000901de056800480eb02ac002407381520012037c0a7000901b6052800480d7028c002406981420012033c09f0009019603b800080c701d4000406180e6000202fc06f00090176036800480b301ac002404d80d20012022c0670009010e03280048083018c002403f80be0012016c05d000900ae0168000805300ac000402780520002012c0270001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x11cc1e78e7c88e7157c745446b88d611cc1d78da688e7179c6da446b8bca370a22ec45d08d60ebc6d2446b8bce36ca22ec5e51b8110fe21f845d075e368a22ec5e71b6110fe2f28dbe887b10f421f83af1b4110fe2f38dae887b17946de43ad875a10f43028d6c887b17a46bd442b890a10ac3028d6a885717a46bc440788fe101c3028d68880f17a46bb43e188e60f843028d6687c317a46ba43df87be11ac05d8c7f087d0f7e2ef8caa86f70dec22e843d085631f21bdc5df19510c8e20385d706460f841bd83df0bd517de41483c3070d16fe3f985be8be70a8c2fb85f28b731d443a78992858b0b1454040798546020403c413585560fac09c81348b370a8c2dc45678a2e159a2c8c4570b2116664d089a30b361662004c0091509162e320858a8a770a8c29d465d869e2c0c1a8465986a62b441a6464b825604cc20e416b8566115c0a581bf027e05aa324c18d15c6063a003c0070f85191e00087d28c8b0b0c53d456d858a15b231ec795153518e6158863884830004120461f813a2a5c30f462d856e24e22bac2ab02690f8e15b83e285370a8c03c402f853600ba0dbc1b715311376159816a857f0afc26e41b383662a62038c00300e110be1628a80881b00245424339854617ca0e5c0090ae902ee21780bb18ba0b2c6298c5518be1a2c61f8c43185e0ce460a82d1182d02ee316840d187e072c31680bb067230c460c84070bae0c8c1f0837b0bd60f7c5d58ac11759072e6158c2f03960ce205dcc150176305a2c3ce3d0b0e38fa31dca9b167a1e5231bc0c301820a2231ac7a30c0e19a2319c4ab06690fc61f882888c630bb4178826100ba0a322f5c5eb177d10362068c4689c7138c78e462f89c63c6a316c40d18910c8e1918bea8baf175c5fd462b9dee280477c43039bde0c0c6f841b5854606d2314cd270ed634a2313ce3d11ea38fa312cd270ee234a2305c5b510ad1826002828c8c0b358c1188d608bff37bc4468df08bfb0e1c56b83908be312ac2f7c39b0665171624e85c5051d06e60dc8a988bdb28dc5188aac89670e345838386884f094c29384188823094c28b8418876b0e541da839087f318742594381896a05c42464231953608c43dd8a9886f300cc0c5435783ce07ac427431d8dea1bdc1454319869238a218bc45309990c4e40f89e710b1029e053811305110b8636087650eb5041607f8ad1020907261ad8357155503be6f783111be1002e18985ed05c20c5c19b8c85063a10441fc800b03920c641bc8c6518a6319c60a838101de305c62a864b17d103be5f78c0301de305462980e717ed03be6088bff181e309461b80ef18950fe61fc8c1f084e0b2c6194411884e0b2c2088c37189a002c63345ed8bbe32ba189ccc1197e17b41898cb08bdb0cdc640844108da10ce2ef8cac866f10cc2f6840d189a0cdc2088c388bdb318c2068c47187e318462a8ae118a5103619b8c3518660e0419cc31518350cde18a83f918410c5620685ed0bde0cdc19c85eb062917be1918bec8bdb175c5fe45eb9776016c5de45e99ade001c6b845e79b5200146d545e59b6e0aa46dc43cf9cf20f3c73b45e39dda27bc77745e19e720b1479d44259e8200247a1441187f2309421285d7063230021fcc4110bc20c8c1fc45e18bae2ffa2efcca315361be225dc3e5097517760a581bf0371176e54c81c3009612a22eccd27043634a22ebcbf7013a2fe22e6cc5318aa1a5c348828e8b9737a46fe8def1be22c320dac08500f106c654c81b1015606d22e3c2b1051917163ef88588b8724444858aac8b8318043a445bf936626722dececb08be3b322dcc8b50bf617ca2dbc06700d6080a2d6c09100ea080a2d5c34b024e0d3a2d4c399076d169e4a2894705151696342828e8b4705c42d0c13d037e06422cfc45508ae0a322cec8a111560a3a2cdc6930d2a2ab22ccc9a7134626844d2828f0d1a165e3478aac8b2b3b2c4d48ecc8b272414484828e8a5314a412a89770835164609f84cc8b1f115c09f841e8b1b1a6434d8aac8b1717ec332454f9532153c25a84e905da06c409280ab051915ee24e828f0faa215a257c4af0af5162654d87b50e5e1e522c3c8fb11f20a3a2c2c5270655160e3bb8aac8b0325444a7828a8aff2094428457d99ba33ca2bdc27105f1131e36084c68a8f0f9c2a345798ff60a2a2bbc2370466198a2b9c465155515c654c81bb15d612a22b7c99716a2266a2b1c89d0ac515ae53084a1132d15a678082bf1e05159e1f6850686bf38f41af8e3e8acb3b2c76689b3136a0a3a2b1c689127115867088e248abf3a1415b8e868a9b3c8c2a6455d8a32140a2aac3ed0a01153e25a82f089b7136c796454d89b63caa2a5c9a313422ab22a4ca5b14a62ab22a3c5170a0d15162838af509fd150e4a68a630d821d6411e899e8a83253429fca630d82264a29ec7650ec114ee31d85f28a47145c28145218a3a141228dc32f15fa0cc2274ca99096a12a222ccecb08b23b32271cf170a523c62270c85116aa213a26dcf2705863ca226cc7390e6e0a2a268c8b909a1135e39a87330515135636484c289a707ec14543c7929a0f1a268c8b7051506ee0dd8a98899f221c4448aac899b107457e841e8997246c1c744c98e5e131e5318756898b0b0c2a744c38e5e12ca25ec7d910a10a5e14b8291051112ee20c842101b2115414644b394ca) (ReplayFast.packedGroup 6 0x9ae135899a90ef09c41dd835290eb014c019802e90e3023c303833090df2cb433346878d0e1a24556486d811e181c28d404980620124017448d89621232415c94d14c627f4360882b1335202e4f3880a90cb215c42c85b513de062a29dc6170a75218e4f78852858b27ac16248618496217a137c85304de214242fc2690481217601a802e80f7025c03d426b84d6264a42dc52f0a161422422c2a510870eec2fe483f874a027c382482f81ca0a323e8ce0d1c4638d43e847e78fce2162416c307051920ae11e875e8013297400448299d8a1b643e688239dae3b6422c8eb71d7d1f5e3eb864690370234402451f9a4e1dd469444c58a3e13121bdce1d1c62391a18ac6170ead0b2e18a82cb06f5206615d82bd0315205e158849c902b37346f1481381120d7428d481199ae071c66c436f9c7a0dbc71f480f851a1c3c01b877e901b1de4147480b93de1fca404ccff1a0d201e1398352900b050c100480392b21fc2400cd270ef234a22c9ce3d0b2638fa3ffc49f057d1fce0a1841e84731d7411c87568013280c00447f18fb2191a3f5c2a705420a223e5c7cb05151fa670a8e1c8fc3362c12a8d8c8f970004144445388a61f2a3e8c6cb0df21b3472f86cf08fe1f423b1c7630fc11f9e59388568fcb1d943c847e18ed22ab23eece351c9501ee03d829a8fa7015439344dd89ba0a323e8c6d31d3e1f347578ec31dad1f3e1e185fc86ef0ddc14647cd8bd6175c26d869d0866153423647cb88a22aaa3e4c767051d1f1e1c68b0907111f164298b4910a90c4e24e828f0fc20c4a3e1c7670c2a1d723c9c5b110a61e4c0f58b2d0cd51f062fc8338847708f411d875e8f77279c3f181e990a207a442c47b98b621a1433547ab8a3a14023d0c49507011e6e2d989f310a1186630c83388f33244c2d986070f5619923cbc6c70c3a29b43ab47958d92264a3c9c1eb03d2199a05fc0bd017e0a223c8c6c10ebd1e3e501840c8f0727dc3c0c9e513bd1dfe0c68ae503251dce128835906651bee24e87730df51df659c863c8edb07940f087048ed708a431e474b87d60fa41444747826e05342ba4745826e05b42ba47438c061a0c334453d8d8214f239fc7db0c8d1cf63b08b370eb91ce64d289a7051d0fc60e180390c910fbe1f783f08e6f1c5c38780890a351cce0a184a504a6109c58884168e53091c1204727806602fc0b7802e8e4704fc0c847218a320784280471b8496090238bc1bf038612aa38ac4a502861c460c48aed03151c3e0df81c305191c36046832a8e170fd428b85088e1308a42c447078072070c0c74705855a0abc14446fb899e1db424e425784be095c4c946f99c960d7a377cea71d811bae7538eba88e73a6473684728dd3390c72b46e79c3238ca371ce191c591b866fa8e08875f0ebc6ef46dd9b92377a2f4cdc91bc917962f485e48d3334b46a0468f9a5a351a330c6611a2d19fe6818d168cf7340c68e45df8bbe33ca214c429199d19de65a8cce8ceb10a46644605996a33222f3c4710d3238ba238c4710d1e386a238c43d0cfe382a21ec3e10c0a37da1f0c3af0bce37821d7c3af07c210f42388d92875f0ebc6e543e18cea0f8433d8d588ceb19cc33b8d428ce719c433a8d2e8ce319843398d188cc319843388d048cc3177c3308cf48bbf11242ef8cde889310a42248cca87170a8c1c54429887210a465b4563921e0adc2b144d5813a08c426a46db92661faa306c9330c19175650885d48d6f29c446246a394e2201a310ca710c41174653f85d08bc729f44dc45e194fa1c5a2b4ca7d0d6d0c5618a86a286f70c54621837b0bc6316a21cc3150872178462244e38ad2138a34fc5690d3d17ae2f5869e8db33b2476e46d79d8e3b7236acec91db51b4e7638eda8da33a8475a46cf9d423aca366ce6309091b2e71d8e508d8738e472846bf9c76393a35ece391c9d1aee7088e268d7337ac70046b59bda3802359cded1c051abe2358dd4875b35341d646ad9a9e0eb2355cd231a711aa66928d3a8d4f33f4688400b801633aa352c00b19d11a8e6218438862b1a8c18a8c1c8d47306461844259e621092236cf2f084911067988f3488673cbc79a40bb8176334a1efc0bb19a1002e05d800b19a90cde1ef8cb881771a8c219846d088202ec19b8c828d470f7c65e46a187be32ea212cf330849136e79284da89c73c54271469f9e26138a317cf110c5d1a76787862e8ad33bac2b445eb9dd215a22ebcee50bd5157e77085d6890b39d4242447f9ce611fa1e7ce710abe0f3c73f455f8abe3a3234cce170d1f381c33fcdf30c0b37742f3c3af1b8d11ae6cc846a88bb365c22e443f9b2a10fa2f2cd9108790ebe23885e50bce363c1d78d9e8bcf179c6d645e58bca36ea1d6cd5f075910ae6ae842a880f356c20345e99aae0f82238c67b08e217a46aa86051ac917a62f48d728cf734fc33bcd2b0ceb3454339cd010ce333c4330ccdb0bbf331c224c429196510e662c837a8853178c2ef8449087231ec62b84288bbf177c65345e39882178660c8c2c86472eb4191448797560c8a212c487084a178479f4425884a3d1a243c4870bc6178479e45e3884a3d122b4c5691dfe178c77a45698ad23c222f5c5eb1dfa178c77945eb8ad23c1a2ebc5d71df6178c77845d78ad23c12242c485079e3a0a242c55f1d2111fe23f83cf1d0111fe2af8e8e88e7))) (q (ReplayFast.packedGroup 6 0x3b2c4a38ecc947f09841a9813105e925d61288416805b00b40c9438b92ea0e2a477c09d04e623bc1e5834a946b015c1e182ec945f07140e08aaa945317ec19c4a2793be2cea512ccb10cee3384671881119861812511c3c30fd60e1a50bc293142d2886534840c943f29bc29b8992943b391c72486271c521b8a363c6c713fe264a50dc399074928661d08aaa942f0e6c1c84a158c061a0c33549599a4e0854694490186622b3c19948ff8a321402322ca410c891aa63548d131a3d088e33382230cc91b4613383bb06951b3e6f788a91be1121624286d0887f12143674407880e10fa1efc3df19c91f8605d8ce68da323fc368446b91fe3ac21e7c3cf1c86397222ec45d0fc211ac6eb48e588ba374a43ac45d1ba10f3e1e7890088ff398423f44c193fe130454c47cd833e25643e6486185422182386c5270e1902de05b8874903b20744724a1387760a4c1c74803904a200a4b8c25512e2050c29584188e8f05b43a34a118a5629324a3c469128d002649180088efb1df454d43d7811e0f5a1edc25507b519de3398676941f0eec138835084df27b41374a0d8fc6279c4284a0b80aa0bb2504c5b110ad281e0a181fe940b397c23f4a0392a625342804a0180aa00ba4d2c9a50fea265a486c90d0c5927e6524842e93ef0fcc1fa828887270f0c1c9479b8fc61e6a080c101158a040a350c6a10d9d27ce185830f155527a622485df0afa204466149e59c8e27864808e5b079d27763348b230cd51cae396872b0515276e62a811718a501de0378076861f37bc1878df0861737c46f7830a93b337bc5868df08dd30c2c1878aaa88e71ba423949d78796015c08149d5955612b40e284a8906320c46f849d3907237124e6ca9b0e5a272e54d863d0c7608c43da8a9900ae03f203bc0770405270e54d87af0f3e18f24dfc81f13de277a4ddc193158606424dcc75d166a1d6a38ec71d0c361f021e0c9fd078126be098828c935708040398206933f344c3148d1b1a612646293808d0415262676b85d68b97172c46345dd8bba2a624c2c51d0a11260e6938d290c4a1dec55644bb8a4e094425d497f9a6e344c68d497b85e62bfc17849318a3e200414745739d963b342de857283b7128449841d783ae076c555497981360a6a4bac0b5016e0a224a3c467051a26cc4a349739dae397c761847f12d723fc757496784e219623d2c26106a5038e3d289f1085d037607180dd0401259657c832e92c709444ad496181f62b5407e495f8e5e2994515495d84e619621a6c34f15fe0d324adc33315960cb2403c7fb100d153e3da875689d32a642a78a99009e12d4178805f09d1255e3d186070cc925463928a3d1455252e3978a63145525260a78aaa928f000c14749458ff6191a4a0ca99036e2b140dc4939826e24de11282008a9f015c2a74935861a2aaa0acc15102b22aaa499ca9b04621cbc3be4127824e0a32498ca611455249e49e8926925f0164021818e925b18ec31e82310375134e07f806901f5073e0e7825909a5249e53084d11455077648d839083ab335c66c81d503ba0a322d2c6830b49245e10080b304092456086810f155524460a3828c8aab145c2aa490b80ee01bc0ff4891811a149c195488f8a3a0caa414ca99029606fc0db482185660a3a3e8c90f12322ab23e6c2551042191a315c62b1051121e315888f112237fc7078df90fa10cde2438cc5153232c44088337199a3382366c62b0f991a8644786cc88e7224444784728abf18ac2af43cf911e0f3a339c4870d4117963f085e4887f1f8421f4323890e0c8c3398d4688bb1f8422e46af8fc21aba1efc48707bd241e243833688530c8c24384288177121c05d447186461f8424384711c590f8624387e106460f821d7c323090e1f841d74661890e0c8c3304671890e0c8c33845e786461f8424385e6887b0c8c24387e1087a382233ac323090e19d2481c323090e19cc6a045df890e0c8c2ef4449890e0c8c2244439890e0c8c21c42cb890e0c8c16546a780161a9a2f5c62b0bd5138e31584e28d3f18ac34f45d78c56175a368c8910da11b3e44886ce88ff223c23f4485911e3994242490191223a7247fc8911d3d23e63208643051523d648c842e91e70a342cf8251083501160c58045032123c6129839b065523a61e5810101fe026c029828891cb1fe43f848e3916622d414548df86c62376096828c8e2b00ec112871491b712ac28d436b9a4e0864694436386c60dac55548d985320a7c14448d7873e0e3246ac39f0a35234662a868b18a50dee70a835f06f5233e54d858916710bfe17e82ff15552336247826305ed206e293881a918f376c6fe8dff118b0c0c461cde3117f37146e648bb873e0e3a453c891111e3a8c6ed8dcf1bc637fc7078e211c6a392c72f847f1d3e3abc44c8eab1d3a0f3c72d8e471c623874706889b9bf237ec1818dc50db922663158ec510461b6434f85d7111b136c34e854d1119225e3ac8b410ead22564fe89930ff20c7218ac7b50e5a0c52410c81d10420a2a449c053005d1a964f389de8017121c352800b1022330a005c3df0015224674989531d29121e63b814518f10c8e19185b5090d223e734891b1ccd223679b84249103050c0c545478a6e151a43fcddb1bc51c8e0df87229027204c43ec773051921ee531894d1455099613283590cb121e63ea87ef0c8d) (q (ReplayFast.packedGroup 6 0x153255ac36b14bd242655a86e0904324244104b9b9bf22c6470e42d5894a0b540c54b999bde0c1c6f84b9791362c625cac54914552e4e13082fb05e91a662fd8c2b087218142be858b0cd61e8c67f89030cfe314c34c869717232c840028930971f34245744b8d81ca2dfa5c5ca9b0dd92e2600285cc96f725ac7868b7a970f101c6848d4515d3344c4cf8d1b15d12e167148e2316f92e0e6a28406812f2d7c28c841716fe098404b828c970301f414d4b7f86a629dc4884b7d9c6a1b2c37c86a1140a1b4c4b58b7b9d862de676b8b778bae1a7a5bac12115552db6118819d045a1dac5558193024216d433542df85be0d4c5b58b6c812f01f404b829a96e7079427b8b7196de0a222aec953129a1572026c1c3009a19225b7c26704812db60a88aaa96d714bc0ae835296d31bdc3958b6504621daa4f4c7a313d12d9637b872b063a0a8c514853b0512027406180fa96c700d41648b5f05ea0a8c139864706392d8649d86a48a2b089c28a4b5f8a32050c25289f708312d764a9893b16b712945794b598182026c07d405980b20d425aac3f513ee236457a4b5388ce11a414647c5893a1f125a8c5b110a52d3e49d89fd0d492d364fb88fe9693387c718835f1c8d0b0e1618a2e968f02640804b3f92762cfa5a1c94f10392d0611680fe947b1b044da89948d2728f43494b3f9472252a59ecb350dc529265248a4315590ebe1d783e10dc22cee1818dc4967327cc59ac6dd0dc12cce3ec8944965f00142d2413b827615d23ebc7ef0fad1cb63968b2a965b079c334485d806a21740d0818e9657186c5144b29846e0a3a593c9130fc621421b4c36f051a38f41b48e3e963f078458f489b9bb6373c6f1889a925324a42064b2385621c3a29dc5fb0a752c866938acb1a512c7e09b8574963b29b41e047c58f8a16c42e24b1b8b6a063a4eec9dd0cd616d40c540478062011a583c1df0cc52c06583828a88df11bc54d46eb9d6e3afc3754ad38d3a1532564c50b0a222aaa54fc52b147210624f4c6070f322c340c5446f960211bc45988b5063918ae569862a914f2b2454f89e891332b4c44c44879c0a2b4c24347e195a6381445346cd95a61b32370ce050dc10c8e54f8ac906451aee70286ba8ac338142b04429953e10a2238ce05153e2b243f08470875f2a7c56483ae8cc32a7c56486608ce32a7c56486708bcf38145648a9f0fc2179a33aca9f0ce9240e54f8ac91205177e54f8ac90bbd112654f844885972a7c165457d959215f2005cac9001633ec68844db95a6136a2a6cad30a992c667028e0c962f2b2467c4b11959233da23cce051c1d11be580814308f211bc4a68519083228e44a54b0f844207040c84b0d922616d43324b0b828614642114b078b021b144c94b0188f211bc23e847b09822c02581c50b0a5e141a580c1430a322bcc2a28721084624ec29b8a6f163226741398241077e18dc1c34aff8ffa2672023c047005d2bf633282d1070d2b6e1e183868f930e241c8cadb07211d963b287c895f304e42ba4af785a218f257ac0350a252bce0a185190831223631b8386887b0efc1c343e19592381454f83e10dc22b5421e469f95a61a7c4464aef809a010c1f14ae99a6633fc33f4ae78562167232fc65f10a12b861088aaa8d1f1a3c2034adf827212940c540f3827629ca02cc14701e60a3201fc03f00b215c256ec08700ba26ba1e4c3c903952b664a186a481b3039406c819295af050c5394ad593b2376a569cf1f14de3c82353cac919f21a9a4bfcd2112fd2b46118863c959f19a4592866c959b0b441e1838683d70d5c0f58b5710ad2b2e10c821505191bce379817315312b26676873119dd2b1628b85008e631cc454d4ac38ab61552468c8d111fd2a3e6f788a11be113fe54784fe95831084574841c957b047407e4a879c8e2a1a55dc3a315492ae64b58ec2956f12ac1964ab58dba2ace34c85e49563094c28b8420955f1b8c239433589560cd2554c519040d1fce1f685190fe52a9e09f818e954b0f0c551c0b9071d2a8648d8390887310e454fcc1505a2305a54ec8751bcd1fce24a87f2952b0e7c549c0b907192a46412882705152a3e589850494330fb447f48d18e622a6a41ac48f041e0bfa21cc4390596234461f4833906620d433247bf93322d4c4cd47978f7e1e5a482c397143120861b4890510412a361ae80990cb92a2e54d87a30c752a262038d311a892a1e4f08eaa950b16441324a8386f62782132c4ab04ca0d3c04c828c950304e420c4a7f865601d419944078fc2101a2f2c7e10bc910ae3f0842a8d5b1f8435643ad8fc20eb21f0c7e107c10ebe3f083ae887b1f8421e4a7d8a4e050c20b8b1108312086410828c84bb09741204a7b929a27f44ef462b9d6e11ac761862b0db23aac3668ea30b2a3b5a289c0c300a200ba286c50d0a2628ba53cc5130ad929de1a9806d0695172e6f485ca80f3079404d80788283050422b841e901334d44bf8629101129d602b810494e7149c10045158a2a15b2538c99316c22652375ced31daa165475186ea94d33b2c76689b51481297e6f78df101de20b252ec2290cc9296e002828e94ab0364210487b9bde16746f8471f8972015c17646938e3e21ea346c68d0d261592529ca570ed21d6a3f0cd530452354205dc7e10176293466640bb81763392526ccd719b233145798cc29483) (ReplayFast.packedGroup 6 0x2d840a182a70a320b9c17186f70542025c2a8838509820aa428c86ed153212b40b384ed0a5e13ac5d88a6f0b020a8c3f5813b0d9206b40b44097812e27bc4ef84d90ab902f61548519054e0a841b4851902862ec427880bd13ed1426154884286d3254c4a68a030e420da2278c1430a322ec403c89f689b307841b4c1e50511025e02280970321075e02c83bb017222ea0c4c1490e8905a618a814f922a29d2083c1e116e500f609e8192807700f401d8850812f106420b84eb171901f671e8e3f06d20db41b281d680b3025c02c807d12a625342a2407d80b2025c28c8143098201f428481e103ca2ec43f585f716de18da03ec3bb07e60fd431b838705c61fac030c09b0695016654d809700b201844a9894d0e420ba44a983bb16de18dc1c34061903e150426089df13de2bcc1f983f5077e18dc1c382e880b32a6c5d180970a82146426084d905520a9c171805913de277c4a9894d14061c8434e4059895a2b1c1dd852f02d214640a18af3082e13c44fb80c101360e344bc835100fa051c0a7870f0bf625e403e809b06a2051c387808f122618fc02c81a7020e1a2c567866b045216d40c44059961e018402c45fb96b2069c1168061032113661dd8097070e13644a9894d16de1c8431b44d9812e0eec1c382d117462b1c54d85410a32050c26080c1018627dc20c8b6f13de18dc4ef82ab03c21c843a28825104e17ec54884d90d9206b40a48a29143e027413980fd05ea2b741a846a592261f1234ec1e50fd501861138aaa80b301144f482011356081c03080588d3327cc37045fb904a209c395853b063915062608b61167e0aa41dd83870182030c4fb8b6f0e4218da26ec81f169d10265a98ecc872f28147238ba686c718dc4bc420584062b8c10242df872e0e844828a2f044226ea0afc57d1a11055638781ba812f025c54d86f5168623e437b831d0e5628a404e83bf05be025c5a18a9b0dee1cac18e853b077e130440f86f511f228a404e8b61174614640a1855102ce13b429784eb0832106c0aa8ac705d60ba41208351028e0d8c3a281ad029203f4043815302be0a321b1c6f70e560c74514809d0a7617ec379891302ce2d9431b8b6d02010b7e1a582ea82bf0464555409797462b1c1dd84c11ca62a6c0a181670dea1bdc34c809712a6253c2ae85810e5623e40f081e50bf614ec51487eb013a28fc5b7815f069d025e2608e5315362e8c0b38ac70d321bdc37986ed198a025c6e282df104a1cac6ed8d3d185610e45128b111746204465884c115361bb466286050afa34245748d45080e394c0b38ac70d32025c6e28dcd1bc61bd4379890701761a9c58b8d0d0d520eb46898d1f10123524215845d11ca379c35988c708f21aec25683bb0a32050c4898551055220945488a3f11f217ec29d8a29187e027430788ef17560d3c3688b1902be0d8c75b8edf08123a8c26e84f908063c3434e44dd8a06106c53186930a8226742d6894686c72a7c587850306c60fd43878b6903210b7e6ed8d3d185610e45128b11102232c4302857d1a122ba46a284071b9a378c48380bb0d4e2c5c68686a9075a344c68f88091a9210ac22e88e51bce1acc46384790d7612b41dd8519028615440b38e531d6e130476f86a513be2ec475189ef09f20fcc1fa8b0f082e3c3416f8def1bf22c645c28573072a072431b865905c60e3a0afc6f511f21bcc2568ac70776244c2a8816703c22dcc31b8b65009204040ce81ad16da021c0af815d09b91a767658b8488132cfc2048502812f1bdc37a86f3095a2b1c1dd81430aa2059c2528293161e2e4c04b88250e56244c4128a91107223e42fd8a290cca0274114834f13760d8c38740978de6050c2528b0f07e20a4c2568ac7077614642a8816709821a944ef8bb1082e212427b82df16c60b5c3248383037e217404b46998dee1bd43798cb1120e02ec3538b17185610e45128b111a1a1aa469e83ad1a26347c4048d490856117440886ed198a18142be8d0915d2351420388e51bb6379c35988c708f21aec1dd85190286244c2a88eb71dbe13bc276852f09d629bc78686990a32050c5ae84a505262c3c585841905fe26a45d682f48d3337146e68de30d3a24ec4a789c1139e1604751841b0e5623e42fd853b145230fc3078a5d170a2c646fc80ef12262044658889b1bf2179418589f30d3228bc11085b50efd1a760a18bb105522dbc6ed8dcd1bc61bdc37a86f31962241c05d86a7162e30ac21c8a251622343435483ad1a3e20246a4842b08ba23946f386b3118e11e435d83bb0286244c4088eb71c523b7c4128a910e5623e42fd853b145230fc04e860f17562c647118e350d961be45028485175e2ecc2fd82a3122620446158eb71c5232c42ca86d30bd6136c22084250a9a1a742eb8ed71d8611ac4f08b490dc21b742f28bb50b6216d439c851313360a243648744976b199434c866b0f46047467f8c5312052ece751841b170a3b342b289b50b62251c33282290f4626aa52ececd0aca26d43c985b1128e29744d54bb18d4a277c4f78418975f20c44f9866b045a047c07e4bab913637e45d585e4975b09cc4ce4bab81de20c434c4ba984e6264a54fc4f9153e252a5d3c9e10c552e962be867e97472e8c54d46cf9bde37c436788a51559208671e8e3f06de20825d1ca990dd92e8636089b50add2e7e2af8b9d8c5e)))) (q (q (ReplayFast.packedGroup 6 0x2024345887500161aa435784b905d20b646ed8def1bce1ad46fe8479090e02f437644879bfa3adc7518d13171e19fc5c18dcd1bc618ac2438ab31d9a147c400836b128d2efe43083bb158e0b4454b863f0fd607945ac8979034e06740fc819097470eec11887b516b22f6a5adcba316b5199e2d886850ccd14263218bbe81c311bc26080e10a122d825fcc63f10c103865f08af300f227dc0b780e086f322d4459831c840308945798519028608044fb816f06f12fde45a88b306392fd630e875c81c3050c11280e10315025e293809681c303845494bf3833a03fa5f8c01b003200744074bef9bfa11e2455cab30c5229aa315ceb7162e1b745888e350d961be43508a050c5625ac4f08ec316921b6437088ab0d992fb6237825a97d70f9c29b850297d329ac330862915652f9e42689de97cb1f8c5794bd18eae2f443af4be385422dba5e8c21d17a12f8654c8a9b0dd92f7e54885f7055618da5eec8f910c12f6e3f586a697b3297c158887a87470e8c5094bd796b20a22352c81f0d49217e150885e97ab38744f981d6910308944404bd383ae2caa5e8c99b04d608ec1474b9b9bc62e6a5e7c9310883000c5904425888210925e6c09902052d765ae8c549797391c23f4bc9969211fa4f4c1f303e227a25e3c51f0b992cfe4728de696632cfc43d476196621d821c9c63707252f0e62a858d18a5287e5378bc3143d2f166ed8dcf162e378c6e2830303ad2f0e1398757013a0d421abc5b106ae19aa57fc7190eca1d2218dc31b069d11b65308afe886710cc2364a5994b21d725e0cdcd133f267c5c14bbf922616bc4ab4b158f562c542904bbd859618125ddcdfd15b52ee61cd87c88d371a6c629447b88f6096a5dbcead1d7e3b642eb84e3088210945ce855f08b23b4a5becdc5162d2dce0e4834e96572c445be47f78fee200a58cce371c9521fe43f81d6962f17a40eb8b190bfe376c36e4ae19d7e2dca2a6ced30a9929ae67f8d130bc91e3e535878e906b20d410682fe8e5b190439646bb9a4e34a42ec8ae08d5b0eec1c3438b802600541c5445d8d5a11721d6c3ad08b91abe35686ae89b70eb4357444189b61102219c4db086511e623c86ba962311e47114adb88f238821efc3df162d02ee05d8b168857352c2154ad199c62c4204bc39f012d101e2038eca952f0b4456d45158a2a2a6a430c51515351f364588b2a897706643e644a78042007425d43a187ca05c424a848c82c3058454d422b8aa208aa0f5c4a70741079e1688ad0816b079c0f54079816a01e21f4c3e910c1200e459880287b305141ec43d380b60f4a2e4c05b152e17221eec27307b92ed601b810b0386012c03843978d7e1a841cb4b798b022de25d9c1c30b8d0e5e70e8e371c961b9c1cb4b41922a2d045554b718fd62dc25d7c46108412eb6362854e84030794040820091470e7c3e3425b9536016412d86410c8616045bc86f48a9f18742a7462d914618b2280c5190a012eae2cc87390c062b3a12dca9b00b21bdc12d872d0b01096e37b86f50e5a2de2120c25b048122ae6f78df101de22ac76b4af5892603fa14fc29f15e92e9e0608b81812a2e02481c16f02da0a222f2c9030bc92aee1498aba95eb05bc57a4ba385260f0c5d1446388c611841464ba387ea0fcc31b8386881310247654b779dae3c345bb468f9a621a3a346cecb0b2f3b344d884079d9a159434689ad0b2d0c8e191840696af215c5ab884e956b29b436087bf047a1d6a1d7c3af0dc2256455a4b8d8a322e164fb8500900b14644024b7995222ccc14547ad922627ac3d649f993ee2bca455c8ab0b8d19ee2be867a8f5b1eb44fc4111822204125bac96b1d563b0c75f8ed716e73b4c5b6c5d70a991b1e53687fb129e1b1a55fc191157e063a19bc33716212c666fd8b1886db279c37a86f715220db20b0c63f0f6a14520adc16102b62aaa5b4ca99198a20441f045418a820d4a5b2c39b071d2d8e4f587ad11e92b961df80f9069518be62a811d18a51536271855f09b618bc220854d0849210e1e5806088431084572841a8f631ec431e43a78fd6210a115c4a30a220e9c115856c869b0fd44fb87eb0e4d05760ae834c910b070c03847df8fbe221442b4b5d98a62d3e08f8b748fe31bd418e8a910fe11d463b287510e9e09aa319c2a90c652cfe1598a5e8c471d943af45d58baa188a343c687159d171e7658ecd0aca11a423385c6965b17341d74b139d963b342b9846708d2046c1464b0b8d92266a551c3bf15452ba6233842095c73b0c44c86d91d563a8c2ca8b78958b28144b5889895270efc5494aa988d63b0a54fc2d1077e12ca52ec573045a134a1eac05b07a928964fb8ac4883b1074589841694072cb433249af8a5e140a44dc9b5128d02f66588a99198a204405e485d89f6139c10045fb8dda17ea02cc05917162a6425c45a78e1e1dfa1b6c5a713bd0d9671e8e3f06ca0db455548498a6e15123e2c1c906a502de21c80b718551a9e31b843c8d173524215463387760e1a28ac7190f4618f21d0c55107421452307c143155117ee25c8a988be70efc1c7454194ee017e02f89ae89e3338458843b387660d4a1b4c3e715e50b9e28e850283af37e458c41698c1e17ca06cc77f01b206840ce80ff122a118424940bd8c0a15f204bc08d0c65016637980590982075c05e84c100b2089454d81d70552) (q (ReplayFast.packedGroup 6 0x1aa422e803305a60eec0b986f50dee124412c831d0546207c6ed8de70d6611e47518e2911c63c340fb872b039e12e475b84ad158e3b7c2a88e530552059c6e68de3017e053c4fb8403016e3b2c05e8b2b0cfe05720a7cd3d1a2632c467f88110ab61bb46628dc50a321bd437b849111c63c3412c831d03de07dc151872b039e05cc76f855105522f8c21081fb016e1c9c05e867f122630ac6ed8dcd1bc6344c48380bb1a16347c66684f110121a2c43a800b0d5211746f386b308f23a8c71483bb1d6e394c28980c30b6a00c4586838f0cd6118c3c2873d046e08043dc85c716562c5c0a781d6840330fc2f288ff045a047c53a41fb828614644e781730552041c1448503163e29bc36481490eae1d6c4cd826b0f5e1edc3c2823d08ce26b413e85c301b208944d5880e817f00f40a185191a2632c448380bb19fe342c68f8be11022331466684f11012002c354868b08ba12e42568ac700b200cc1548167153608045878af313f2105c61584eb09ee0fcc1fa80b7147e02f433f80bf0f6a1dac39e80450199066e3ba8a5b159505763158b16829f2acc28f887a81b32b3c41980b516510336565860e80f72f8402c8033007a0b4c1dd81731536096418e881f0286146456382a9094a2e4c38a83f1107220dc2c582290316168401a828d020e26aa01ec6291a2632c448380bb17c2204402c847b0cee13c46868d1f1a6a002c3558d3d0d1611742ad8edf05a600cc72984c115360aa412c816717ee207c7868ddb09722b1c2568eb7063a0a8c45881f703de07ec71486ed017a2e3c5c188e51bce1acc463847900f6053c2a883bb0e3205cc06c822504621ed44b080b901322a9453a8915019a14bc51f803d0925053e48987ad0f4614544ab8635161a1edc0b989cf13a620c42d885131b9a378c0eb8107029e166420989f717c6140c1448a6f16162c7a0a7cea313ee14645958597084101ee1698a9b0066096402c8be1063a07ec0f782a3055201ec02c8033103e0b4c54d825917c20c7445883bb03f607dc2568ac70aa21c64154816702e6036411282310f6a168405c8a75092624542978a3e80f71e8c58681730a26041c324819b13ee04ec5b8403d8e1e00f2019c05909822a6c1698be1096a12e437a807b1a7a15447298cb1120e02ec0058cff1a161aa46898d1f06f23c3475b8edf02ce20445b08ea30a321bb466281730dee333424884f11c522024345845d02ba27bc25289df1b8a254c12f858110ea2f8c210872b054607dc0f781fb05aa130425a89df00661ed431e88c9029d0b566158913087202f45c7867f170637342e58de90d6611e416a8b2b162e2acc28f880110f61a9443f415d9a2632c448380bb00f633fc6858d1f17c2204402c84c109722a6c25a8b61028614643768cc5199a13c4404800b0d520b4c37a8d3d0d16117437b84911c5205cc75185511ca60de47868eb71dbe12b40b38af30402105c58784eb07e60fd46158439017a2e3c33f8b8311ca1aec31b85f305d6376c6f386b3118e11e4171814316aa0b7c04d815c85c737146e688ff1bc62acc28f880106d621ec5208bd285ab3b344be89810eb61d5c3c28acf0cca08dc2d88564829f244c32f40bf8776394c61f86370d760e442f982eb1b9e172c6f486b308f223fc5b28dc480f7344c65889070176002c31486ab09822a6c38c805917c212d425c86f505a60de47868eb71dbe12b40b3881116c23a8c28c86ed198a05cc37b8ccd092213c47148e531a1a154468f8d3d08f634d434580bd08ba2e3c5c188e500f627bc25289df1b8a254c2c08dcd17c6108415181f703de07ec2e58de90d6611e406c82310f6a1edc3c28c3f00662b3c5868c2b12261eb43c980bf0aa20eec2568167070a0b8c53a8b6b169d02fe2898289020e2c7c2ae86c914de14bc529875b05c22d7420387670b8a19845958ab3178901ee3148d131962241c05d8be11022016426084b9153612d45b081430a321bb46628ccd09e2343468f8d350dea0b4c37b8d3d0d1611ec05e8b8f1706239400586ab08ba1544729849102e60de47868edf095a2b1c0b38af3082e2c3c27584f707e60fd40a783f507e60eec11280bf069a1c8c5f8807b0d622dfa0a7cc2b02c230fc31b82eb1bb6379c35988c708f21aec2f9814f07ea0fcc31b814316aa0b540fc8978829f371447f89490721036631e873b0e7900ce1128953077612b405c80d900660a240f08b1f0aba06b4297814e929319844a3cc5518a6047423148ff9b9a231c7148ea31d6e2c5c59583950ae51aee17188430fd50bae1dd82e905d617cc5b5894906a51ac6130880e8c572acc0eb830b0d7511ee1658161187d11be28789ae88c7276c2318b5c87232acc31588aa8713267459b899885a711ec02cca9b00b22fb445888ad06390aee5368bac81c3038415d82d30721038615d82d30711016654d846f00b203845fb86330182030c358462b8bb22d72070c46f00b203844f784c115360de44ef895317c623fc39081e50fd61a9a070c4c108de18ac0708b610c66030c06086b1971a27dc0f08b708c572fb45fb8a9a890f06943588afe85b3279c40f89de81c32f840708bed08de2a6c5ad8dc515e6050c20e82d9115a22c418e42d9985610e41fa83f31a7a394c0a18ac706f23c3476f8e2917462efc67f86a7102232c433b84f11a26241c05d8d0d1a3e) (ReplayFast.packedGroup 6 0x9c438f48cd919a0a32236c9fd08d91b3670e8e370d961a8436989550d99061e0ca818706392d6e22183a4968f172c3ad4b4593c22d061af8e46966f0f9c52a4b3384e20f2c1aa4a55851a167c52a4a458de61bb43bf871715310b3e2da82cf10ad27c6537853714e110be4898a4513e21ea42174b2b84aa2f920a3c12d028e105a594c351013a1ed42644b2587ee156c4244b058bf22b3a42ac85510b126661df89989037089440d41778a5e05da578c13f037e2afa432c049051112360b8848c8407149c101463b8c7618f454c823100ae05cc1d2471384b202c420b43df87be335c05d890719622bc466c41c79532071c38947e78dda2a6a377c7e710c9177e2ef86ee946f0c7454d493f97ba2a6a243c1bd090d053e0cc814e8cbf061c18e42818502197a2f2c1e50bc9170e3d185c28b431e9c2d04937927e24da43fc9fd10fd0b1648c82c481b30ff406c415d852a05724eecbb70dd522c63768a9a915b22b4599486b855221aa3b0c7610ebd172e11885ca8fa70a9c3e9419b8ef2066a01ec8b30079217e51b8b6287f70fec42f472d91621cb21bbc3771c7920d60458834853b156c14e8bb8905f007400c81d4849b09341ac89008f0327d43c046698cd208a44ee46118a4e19243b989650e1d17b625181c88227107c4178190814b17b45ca402b822600ac05242f784aa105a020c2f700820bb2213c143084d17d62fa8610884f1294213491f891e23de17a8ac705ed1eae26c87aa8ac723dc48f856280a70f0c0294af58ab61e861f687a087df0fbc3d04ae1810a0cb2553c39d072a28ba52dc39d072a114a52ac25108412906420849d107a088a4bacb5312ea0a32519c5e708e50dde71f836f06ed20be022882e848f091c19549d3854a274a503c04f0951274e25a8a348adb0f0c02b84d28aa7154c2b64083873e020c19542038116080a189c49d103e2d441894855964a2152016c70f051a00b425449cf97f22a6a13ec3c304f927166e68b9b12ad08f611e89af95da06ca4ccc2d1071d2596045835d065d25861cf8aa48a3f12e402b851f0e3d017e53f805f066521ae139886b05d90c9e2478327011608123b1c7630e321cf24abce370d961a8436985eb084a2b4c2eb89559dae3b0c4b58a0512930d7c72549378fb625123accbe9178e2aca377c759170509ae5ce86eb0dde09ac2af493584e61c6a48bce4913c12456023828c815b2a64146870f015a2502419c08b1066081247fc5db11c72a64387828d02962502454ceb7016d22960848bcc8f3b2a6c3ce87af0c79227e3878940911b088410346eb9d6e3ab475f86eb1db22db243fc4c107320bb428fcb0505dd021e12380868757147c44e83aa810f0a5c5b7407580ea019c1a74069810e01a41a7483592ca0cb2419c09112ca01ca0fdc6731532331466681fa9063341c6908808905b007c00c809909560d3a039c09100e60cb240ec2d1070d014e144863700a6134a3e7c9ef13da06423cdc27107761c7c04d87ea8f0b09c453b476f8132197404380fc8eb310e43398ccd09e22e3a3a3ced70d3f175c34f473b82862c3a393cc550cc11c5604d81008dff222c50446b184121cf2248c109168d06860d08bf28317033c069818a81030204248467d9226162a32fc76f0df5184630883388c570c3415f45e5810a0a6a2e5c09d0cfa03ea2e2c7a30a4e022c2e1c229140d02c605480b11281168611481430315165e02b8933079603fa2bec4ab0e2e2a9a162c7a914660b122aec81f13de125453d454b8b3e114c025822d023203fa191c4390ce6333427886050afa2e3c67f8d130645147e3b1889f0755128609482ee89370eec0278b7e83ef22940fb4491828624da231c91b0f91073e2ad81ce88bb0c44416441389222de2203c0af015210721f8ca5508310f26178812505d908f6118823c85f7026407e42eb85f60baa193c2fb06020c9a1c8c22f03950e064b58e471d86278476b8eab15c10de613182fb05f10d5e6938d290bb22c84108830912690c9e109883485d7098417b40ef83ae2f145cc80ef16422aca171c4d90a010b7e489879a85ab1cac2a742d3809e0bc213ec637071d0346068891684d71164769425f851a123c02782f884b302bc0728940847b1b2437f83a48427085c109828c840307843a341fb902213c20fbc8a9155907be3ac8b450eb5073e15287ce82ef14d455541678a6a0f220aec49b0701053e250894481bb06c457a40d982ee07840a6813a817f048c09582ee816f38a45a486f913c211fc5ba407b8786223202cc94312bd00f64aa881c806734c421540319a2632c448380bb007a33fc6858d1f17c220442608a9b00b21bb46628ccd09e2202469e868b05a61bd437b88e30066096418e81ef03ee1cac0e789c502e612e42568ac70552059c28c8143103e376c03d8dc510ea379c01881430a3210e405b8c2b020e03745524031817a2e3c5c188c7017e1f8c06c872712260d5c48983bb0a26030c2da8031161a0e3c33582290f0a1cf411b819b03fe0c9a06cc519054627144e7817307761544154810713ee140c5f18a6f0a5e0a2458f86c9062a1d5c3ad899b04d61ebc3db8785134208f44b489a30b8610bc06c854b01720adc5a040bf80b234f46898cb1120e02ec01e8cff1a16347c5f0881109822a6c2ad86ed198a333427888090d1601ec6e288750016))) (q (q (ReplayFast.packedGroup 6 0x7f45af81c3037e20b40a1897483fb2fd440f894d13fa289c3798a7b13de16d4324404985a20efc01784f9026e2fd44fe87f9129a0f9c29f84f309fa00f41c5881f144e1bcc3768a9914f627bc3c6878914c60124001888b10ae09540fe8af117c507f600183f505a218fc21e81fd011e198c34b81010136288a0fec51712f20cb44fb80250af9012616883bf026e207c397857b035e0144024809d0c26185410481010b562ba433140498eba01243b2881a826f246c1c6405183fa08cc3ae402f877e0e2c5fa84dd05a2207c4a689fd144e1bcc3768a9914f627bc3c68789030e1cbc531802f011e18fc32986550ca201440018049013a04040a1892e80a300f428b805104aa08da028c7f916be215c0288537150900be31f8bf5129a27f4168881f14f627bc51384dd0ff221341df86f30dda2a64017849115e20894407402f8ff22fd44a689fd14c612cc16886ed09ba1bcc54c81870a8612cc000819907162fd4168894d0de61bb454c878d0f12298c27d84ef0aea04dc01745438f2a0efc1c6843d129a27f440f8a7b13de289c3fc884d00021bcc144802515e617c42978535154e192211bc3f1156d01461c4853f102e2d4a024c7f913fa150c5b1875c805f0a241df84cb09ba207c53d86f30dda2a640c3872f00a2012401785b50cc618444f78237182a20ec24e8b5f150a20aa60ac13d15e518463af873d0d82027410486110af512ce16884b295d32bc4249484d8a2e302457483888c231a5c080457594c62fd44a682d1103e1bb454c89fd144e1bcc0cc84fb026e29ec4f78a99096600f41bf8001051200943084137826e15d4364814d112917c612a8b5f0cd61c3c32444b3813617921c5cbf509ba145c168881f0dda2a6453d89ef0f1221344258253121a0efc14f8299096613ec27c8a8107e20a24151809b071625e418e808f007a18fc33185f1023a04020cbc197033e0c723cac2010f2a2c7a4b1c35912c5304e1df88d697f30964234845709820e225fac55b05a21ab250ec6e714392f8e1cf881296bf067c268814e968338a41bd486f9c2a1b9c5a040b58b6202d43314735953618fc467466b813201a4080462d953228bc0b889408b0b13ec2fb80c309fa13641258be28aa712e41d8453b8a322faa124c015049114960f284d9049309245af43758e6a14ea1b8c9130dfd0d8e042858486570dd41b88a2e850f1494113839d0aa5004e00a801306c50a160b88023003e006c25888e282b721bc335415386560cc40a9815a850712ac146826106a509fe142828304fe0a1c3e8862c918f376c46349af935e0e925dbc7eb00f52cee6ed86b30d722cec43a48c791ca379c4634b4b92d62eda3a3cec30e8d292e26084a887630eec1d8493794ca2fd2092ca35024a0bc2134c3c304d120d61a88659013a29bc3ab457f93ce1f6c2bf46b5904a24da167c91b0f8d04f612a82ce816704f405982068cfb13044ef44bf895620d414642df8b661e9c16f867d1521059e25f816687fb12ac130835084030ff410046b38d661ad456a8de69113207c3fe8b9317f1221e39684128c170f0c05c860a880b221c19b8405017a10e46158b4b15321f4c26c80151815213e12a884e910f1bb454d460588721812340c61d124a1a02243c7a30c0e292c24340d581aa041237dc7310c79160e2a8855715550a0644488870502160c37d4b4b801e005c26c460b8fd60e1a2a7ca6f0a9d06365a5860a81b729fc195870f01b60632608c2730711303e091812d06a5303666684f0970f34f434544059a7a2e1a1ebc4051d9508d611a83d698171fac4b04c018042008c6004c098042008c00e8517166d11fe7148e151c3a38dc4a4843f06f611fc4b586d5016d2d9e4cb8b67132909be2d9826e980f2a6c3da863c980b347c69a4b918c5e2e42601c06b01220d3a5fbc2a517ed0bae1dd82ea98030eec48f4b5b829206ea337c6070cdd10ee21d8b5a8a9315245568a2d145521fe1e5887e97ff1ce41c449858a6e26124ddca6f0d920c52394c1371375037e1338728816702cc06f819097e71e8c5f9426984d21c7a2a7c6c90a9d090e1218a9884731ed430e8238934f1b044d3893b132d2ff654c805717f72a640a6824389720e92120c243048123362d78b2685a7123c25c82d311992fe6536872d16012fde1548b60925312fc0e5405f8a1a017a3deca670f7a27ec4944a1b8982286a48fc293123d12f648984bc97e718045674abd80962af25f6c5f90cc9186645c861881cb03940578ac6940f2a640e18a0697cb1cbc2a74be184a617ba5eec24b17c52f6e1dd81dc848b091412047918eea1e42597cb2f05190976122825c97a726ac08944238a2e104412989a908452c8e2d885b5051e2c8c3bf4bcd898227f44bd4b538a2e2d4c57484cd027e0a32574c25115d12f1e54d86e49027145c4094b4b9696214a5e2c6d913b92efe23d80bc976f3b0c36a8746975b255c70e8b3103ad2e6e54c8717158d2e564fb828916df09245b744978a6e125a10ec75f043a1d5a229c3e708a6107a5c9c94f11592dfe53687fd13292b1e54c81b9158e06ea2c3c58700060dda486c3bf16c923f647e890c96f30e7c46d481d855a20725bac4d112bd0a6e3e1849c812b296c1c6407f80fe025414d4b71809604125b6c0050e1d2dae16883bf070d2d8e2bb857a8d5b0a9435649558796) (ReplayFast.packedGroup 6 0x244232fc4d914310b2e16584f115a229345de465583a630fa259c5750aee1aa41c584b28a9324f42a4442988fe10a2329cdff15b519466ff8b1088f337fc23c46139bfa2c42308c8e50d6518264728de88be321d435945a990ea37a2215cd33085515ee6998b8287bf0f7c686400b87be002a05dc0bb1a1515de05d8d0c8aeb02ec0054543914e19fa21cc4390ced14fe21c867285970b2c33b402d805a2a6211ec23d153114ae3728a44846f1e9c11b450f95d60ec40a687ea810f00540434297852e2e520bac9ff02e901461e6805089fb27fc50d447b85222dba1e8c94d1295038e52380e2826b05b409a43ad832a2d7a13fc69504fd0dd645a8374850b0a1454c42498022092219dc825172507ee0ca865e83a334f466283df1a26074423d83ad03f60cea1adccc507be0cdc1ad8d3d075a1a2c5df83d0898722e438e44b38d160eb219dc33b0d1511fe165867287a33434684897e875f0fdc246438b9a2618a4602435b80163434354433b9a1a347c404426b9536074e3da89ce83a3344c00586ab0d5218a467f8d0a80fb01f40e881d306c909660978112847b0efc2ed804b02da05bc5eb423b84521c4211bc22902da1ca2034c09900d203f210dca9b116622d418e42078a1e086c103423393fa2d8209ac14d0269072e3708be90db906ce34488fc834319c4455419f8b3a213a0cbc1d9160d05fe3878251024a0cac1bf833282eb0e642608a9903662bb450d4159953208c4364823c82a30a4c5b2414f811a147405e40d1845e0f4449440bd83c224e2058c49301920342040c015001a1364040407f93f60eaa017c02f0c820c72028c22f0a6a155c0e5402f87960b4405b807f0de6053c02889bd139227fc260802f00ae0f2c4a68a6305a202f40ba817902fe07144a086c901621f6c42a86e905de09cc138899713521ffa05ec72f00fe1bcc0a78051137a27243c689ff098200bc02b81950796298c168863f01621f6c5af8855017a098418382ee816f15441ce838c81630a4c486407f8de6053c02889c90f1a27fc260802f032a06640cf894d0e5e298c168851700fe128c24f8151016e01fc24f84a314c6053c02889c90f1a00bc4a6872f05a2200c45680b0816f18fc05b87fb09a221e40cb805707961c5c19d835b09520bbc116822f02b1065e1968333072a065c02b83cb045a08bc0bb8aab03420f2c36484d5043a0404599835500de15ac130823b08ca0a3c2628003015906864a0823304c20d1c0d0870e84670bb41aa82a70132026c38789f7175d065e2d48a1b013a1b2426140b78982015c1e582d1017a02dc00e8023004209841ac812501360a0c41a87eb09e613d40cb41a180de04020cbc6c915f105460ca814f00a2272412a8b5f098200bc02b83cb017e01fc24f84a30de61e344ff872f14c60b4431f80bd80ae0f2c05b809d01321d5c38786c9128102de07d822d045e2dcc2778177072a0e32058c4c100ae0f2c139898f05de20d43ab8151013a19e447780fb045a05da03fc5170466394c0ca814f00a22fd44e4825516be38a4260802f00ae0f2c05f8ea313fe33141ef800b0dca0cdc68686a90de620446588d3d137a1e343c48ddb1dbe1cbc53182d10c7e065c61f8dc50596344c26d80bd1a3e2e3c4048b830d16373459d88c71bc611e405b8e1506be2b6c35e86a101620f2c2b6882d045e13d429784ef00fe04dc21e838d0fd621445538139163502c638789410d921d5c04e81a1016209640c784cd0b6a13e409b8850834304040d08ae91855068652f81d7034108ce16882330316026c2f2423385a210f427c8af283fb276c31786090b99076e038828c83170a9c3f589f71501053e54c86ec80a306640cf8a91033200bc1e58bf5129a3b7c3978a6305a21bb451389df198a1e243c6833713de0f7c69e86f31a1a002c35481971b8a0db426d863f1ca630fc1658d13017a347c5c7880908562e0c59d88c708f202dc70a835f0a2e2b6c35f814300a200740118021028e3024128897515e62674279880680a3394c75186a106be376c6e68de31a2630fc4088cb1032a06640cf8143161e062c61580510a2e376c6e68de31a2630fc75181950796276c4b2856d01160d7433088ab073a0e54117832d01de1b742b9845304aa3adc5af866b08fe14bc34c40518e1e063c2da805103ae0684268814f03b625c427c83f5087a1fac04d85e48343145c70a8ea31c5238d47258a0512d606845a089e083433a8c7558ec510461b642eb84e3084a2e742af81fd08e61b8c37086dd17d218bc204828d1da6068475f40519be22cc441e80510aee1ac433141fd9d463aac41185d709c609ac21240b79bb637346f18d13187e3a8c4088cb10796253439788b312a21f5c40188ad0286244c4a58cff1c5214ac33f80ef162238d436586f90d4228144b5818b18561d6436e80b71d461be4502896b003a00840a38b990812201c37086d50a6e22a205bc0b70cd6026427a8077020102de6158d13187e2044658870f031e16d405b80030086040404e875d098e07f205bcea308120a3436a82b30b9a0ebc0d080b683fb15dc14741a19d6e0f9c2c7418b80ae0f2c0c584910fa62afc03c81a10e1e02fc4fc419785a20a4c486404980ee16dc080402f832e23e43fc8bf509ba145c4a689fd103e1bb454c8a7b13de061c1df802f07ce13cc1c48049108e)) (q (ReplayFast.packedGroup 6 0x8c40b383bf152a2d6428b81591746003c0ab83f5144a2fdc58180e10a0d07764ed8a5e81c329bc07040a58052002c381805b046213744fe8171014900a60ee800d00160094381805b02e61e8c1df878d10be250c54a823116b200a43db8a6302b22e8c1fa815716c20db42c2883b15f2166458541578ce20fd40b38517077e13040ba81570bb612a404f808f0382216c567882b022e21f20eec00b09ba22aa005c05b04620efc5ac800b02b22e8c00784d9144902962a383bf16b22744052418f8b9a2fa2052c5670aaa0fb40528a6f0a6a14bc070c7c9087a2a9c0dd86c9013e264c49a8636814b11f441f402989d20a9426980c307dd003602d82310e0602ba005c05b04620efc5ac81591206016c118815917460fd41df8703178e059c54a87a30dea002c1548a910b0a1f245ed85f910b62bf4553882b0b6a08843bf400b9d46394c0128e150e0633140058c3f08fe333434a83df0d5203846e28bc7102232c45de815f12fe1abc02d8231001a34f434585f10ac20d7c6ed8a9d02b22e8c4cf86530d7e1a846e68de30ce207342e485d30c421bd468987b70f5e02bc75b83bf129a22ac76f885f152a30ac3c0802903be045c3468a5f0da6075c70e8e37129228144b58ec31dae175c2718433173a157c7698ebf1d5627845a0886f09a22cd4052869b17d100a67518e15198a002c61f847f199a1a541ef86a91b8a20445de815f12fe1abc34585f10ac20d7c54e899f0ca61afc3508dcd0ce2344c09c83f514c63adc017894d11563b7c0b3851718561e8c62a8bf3159e20ec5f4808f063a2df470e8e37129228144b58ec30db2055c5d88255075a38a430f8b4105c227845ec80290dd5055e33883f5098205d42ed84a9013e055c46d415987e62f720abc85b154d02be1df8b5904860054481400d80b608c43818025077e2a545e3881f02e60444017855d129a27f45ac87a3115629ec0ab82b3037e04fc52081bb031e298c36480af080e04f444a84cd03ba17e40064157903e016c1188703004a0efc54a88ab14f605cc088802f129a27f428b80e100d2077c08b8a630ea204b412883590ee60cb4421891b108e21040a181f90ddd01a60b9802f0a2e0efc11887a3159e20ec047831d14c6225436481590376055c38b81c103860cb4436825504a20e541ce83ad051a05dc034412d851a055455e41118a2e14dc6048571077e1c3c38b81c3037e02643b7811709a603f441e82d100de09cc41d832d146e22dc25d40e180b608c41df8b59004a2ee446c82bd053203841cd8703178e240c09c867115be1c1c0fc88da80532cf4239402782720ccc38384aa804b1ed402d871d0d2608c408886070f46231c56783bf022e2d640b98025001e00445d14025961a27dc5a682e303e21dfc387825d054100364fb83bf07da254c40f8a270dda1e8c0068027004a00a44ef89eb0f0626fc1f9890304621e2c2e5878d0f6a1edc269810511022b3c2c686970d22295c52982e10d9204b2349c21b0d251c7602d8231077e0b4421e802f16b21c723ccc53707ce141a38ec69d054e27da08bc099022e03f2337c6090e3919b600181df095619b2088c5b312261e6433780b90221231e0628a92918b1d440aa4671837e2d6a17dc67105f5055604e809902aa07ba0eacc3f18a603f45f4809903a922e65a78ace916b1c3c324466d90da19b2366c9730d3d143e70a86cc8487143c12141d983be076433748398462134c08285cb0e1e001453682e1051e03563488bf2818b031406a43b987ea2a0208ac099022a0ee407e433384a6145c199451f90722f9a226c2710796147a223c447089a1b82459c5cb10c11c9e6158726915b3c3401741558d920552096c28f16da06ea091c123025a0d42455c2a515e90d9e49e83669153086c51547478daa3adc3a346539776231432948a78d4228145a5488f99fe1a62296c5330a5a2aaa43ac25305ad1ac65a486b0909f3a8c05586e713c239347558ac4909b023444748438666256c196808f12361e8c332483d89560d5241dc7a3160920d60e1804f00e120ae1ca839d154e2aac25684a88e430e2c67f883089d30a942744715877601ec31b87150fd519be3d1866e8d3b0e1c390869d0a011ab62ad86ac881b27ec533840c902f1a443008662901f026c0da48098f6e1452403c49515e51ffe239846b1d862f123ebc08f040902ae50e886e815302ac054818e86f312e402b83c306f11ec624a80448f2b1d744dc81590eb51d5e10e861f0ead0b6e16d88a508b91e267148b488f0b14dc3c2447997de16a423c47298c7e1e7c3d84373945e2a9c1b9832e8e3b2eec32985a995aa378a179c2f316120bba1cbcb351b8a16a45dd8b17072d09a670f8956802b005c00a87eb04d11c360858b70882f12542d041818e1e06041288133082d010e387828d00861922318c4c113fe06c43184439887213c45688a4d0c091b864d78a988dbb1294324432b86561c3a359c6e515351ac64f086888d3319ec339857a860f0e7c38642eb85d60c1c42c4695902213c2344c46b15c519fe1dd829316c90bae14982ea86cf28e410d894a86c31c3c1b08367145d19e629b82711085054e05f81528cef14dc1734061829a11340308288876f015c1db41b9953206e4254814b009612aa339cd13174919c646d877300de0a3220dc41f15f6106a330cab107e2) (ReplayFast.packedGroup 6 0x1c3445d8c0b020a2fdc33880cb0926130425580bf066101a637281730dea07343c6800b0aae15442ad805b04620efc5ac800d0e061e8c303893b0f6e0d9c034800d0016156c26e4069815e17242e986a30f5a244c3f1888703b201a41b38231077e2d6406280b9154a04145fb87eb01a6043c06781750142027c070877e80d32c345678bab022e056401f82a9139220942898751071227dc14483dd0ce22c7c04f82e7000a29bc096403f93ce2d842608a0703620a3413082eb05dd00363da800b1ca61c0c662823100b630fc1df847f16b2333434a83df001a3c342ad85511dbe34f440880691c2a145c3c686e502e632c41ad8bbd02be25fc345803f018602e41c1838513ee01bc05287730e1e06ec4cf86110ac2056413e84ad0ce2027c14685230156046c08c81768157204461f8cc508fe333434a8bbd02be267c689870f0ae23adc61583df12fe1a2c1af8e151d4607546e7866f0d7e1a840558e1d1c6e25244ab8a051d963b34534868908d21d9c5f989e1025a29b45a040ab884e2df201fc00b001a34f43818cc5187e11fc666869507be156c408805b046201a43728cb1177a057c4bf868b06b605cc3c685171c2a3b7c78683bf1d46394c08284d3133e18442b0803f1d6e01f406a8a690156016c11883bf09a61c0c005800d0ab601a43c681050a2e01f406a8a6902e600fc75b8e151a7a331461f847f199a1a541ef88110dca32c45de815f12fe1a2c1ad899f0c2215842e581cd06be3b7c7868ea31ca6207c4fe80a90d7e1a84369869f1dae3b0c4b58a051c9638d47148a6d05c2127409189c10b0220ec0ef8839051e05440dd88550d9209d45bf4123846203ec1a08a6d0ffa27f458e85b90d9205540dd8251107216c442140ab9bb605445988dc5138a02a63378dcd02a2371203ec0c501a6033c065852b065d00fe28b8571007e06fc59b4069801600342ad88111a7a3b7c2ab85511e1a1c0c6628c3f08fe333434a83df00b608c41df8b591d46394c3d689130f1a073437286f502e60764658835b177a057c4bf868b00d2030c05c89f7185618d408b87b7110e1a3471480291d6e344c4cf8611015634f46628c3f08fe333434a83df0ab620443728cb1177a057c4bf868b06b608c41df817312261e3405c8635133e18442a88557022e00a471487ad070a2d6406189f70f6e1a343038f0d1ca61e8c4fe807d01ce0354090811d023e02a44e08123056619c4352829682470a342d5812309be05dc22d842081531e8c3038b0d137e19244f480e080fb27f42ff881f102230fc662847f199a1a543728cb1177a057c4cf8d131d6e1edc3c680b90c6a08fc5868c2b04620efc5ac80c313ee0f7c4bf868b02e63b7c7518c5301fa2fa404e8dcf0c1211e40ab89c1015201f438786bd04ba1a8431b86d302721a7c76b8ec312d628147258e350c262df42528410815312a40dd80310d92095452984cf10b21294160824f0152076a0abc9bf0c921c3c1288af28157376c59f811117d2314c31780d510422cc45f786bd0d421b4c34f8ed71d8625ac5028e4b1c6a184c0ab81d680d3331461f847f199a1a541ef88110dca32c45de815f12fe1a2c0b986f50f1a244c3d68edf04620efc5ac8ea31ca60414269899f0f6e18444438e2900523adc0f88231077e05cc26987b70f5e172c08286e50f1a244c3d6881f13fa07e44a989c1015618d4090811f048607143878a2f02ee2b240344243895206ec01886c904aa294c2678859059a0ae42f941f984621edc08289130c0e1e8c3c189bf03f208c408280cf110107e631a8b0d02421634161864883e3376c59f81f1077e0d3405541f18c6a0354346811d166220845f786bd0d421b4c34f8ed71d8625ac5028e4b1c6a184c0eb81511185055e21388c28223376c6e78b9708f2378c3288e350d961be445340e188de28ba055c0d3019e043c3bf8a2f0e1e14bc285806988c2303c2104029888e15c429b836106a5003602d870300161a4c70a8cc5187e11fc666869507be1acc4088cb1177a057c4bf8d3d0d160d6c0348b3b0ac2376c0068eb702e607343c6894d1d4608c43d1855b09f613e427384ef02b23b7c531802901720e0c31b80a50ce22be426086c9132623bc3ad87510b6219b2037c3bf003e026403780fc8053298c6628c3f08fe333434a83df10222ef40af897f1a7a1a2c0b986f50f1a0d7c70a894d077e394c11881050b96134c33f8d13133e0b846e28b3f1b9a194c6f186bf0d4202ac1df8b59021600a43388c0a815730ac06a8b3114d2075c3698e1d1c6e2524502896b1d863b5c2eb84e3084a2e742af8ed31d7e3aac4f08b410156130c2688b35063a2a4443c818e814b1dcc1df85db03620bec146406f803201bc46d406993fa207c006800b02e61e3402d87030d2625341df823109ce13bc53180a5077e08c400c801f022e00a403440a5814a02e41c187730e1e06ec36483c7112a264c41d827303be23141a540a593fa2534006805b0e061acc349881f14c615740b9878d077e08c408285cb01f60b8405280d50222077c070411194c608c441d8069112a008c3a7815481c31d44147800502a90296578810b005100360b9805b0e061a4c118800d087615c42ae859103860444014c0b916f2032c08240258b3e046c2a5400b8f6a009438182310f46016c0058029014a02bc0b9878d1276))))) (q (q (q (ReplayFast.packedGroup 6 0xe2470a8d3d187e11fc19b857707161a2c4088cb1198a2ef40af899f0152074430885610aae277c0348dc51b9a01c475185171dbe344c4cc88bb072a034470e89571d9615cc2348467045a0414269804281a330ac5be8be918aa314c4ed88690c9a205c44d8b5702860bda038cea30a2e20446588cc51a7a156c76f85571a260efc61f8e151236132c13a877315662df470e89571d9616f4232846905ba0ba4052814312ca010c1168975106a160c0e48aee80d3145c1df80b704a60e6c4788b6500d2147c42585ef0ee6023c15a82bd0afa036c038811d0cc5029e071803b077e00bc5b580a709ba207415784830f55029e071802f014e159c29a8a6f07da2c0c16883bf071a0e545b58719016e00ec3208643001627f42c0848b08ee11f451780d107822f442b7820900062d4a068c05b0d921c040db40a78a2e038c168863f077e0e341ca8c13026e2dac38c80b70076207c01786410c86002c3d189fd0b02277c4f780d10a2e05b40b78aed014e16044fe8a6f032e14bc29a83bf00b61b1414580010ff20a241c48b59045a069c55582dd03b1029e27f850703ca029a068c0d113fa29bc29a852f154e065c02d86c90e0206dc17440d189fe141c1fa83f3077e016c439871501a2075417281f105ba0e2407a80ed06aa072438b81d8832f2f443af8741032d076622f82be81c7002c430403b8e3200ec07182d10d59038e00587a30c7900ee6ed835f1c2a3adc00587a300b63b7c0ec8d3d0dea18f447c82d10c7e190c45688110dfa05cc3728001104a253c61f85c91ca619fc662833719620d6c3c0847f177a344c2e98dc50aee057c3148c050c42267c3458611167e194c2b086bf0076279c5b087db098227ec42a80e30a2e1e8c31e82d10c7e05cc01786410aae15441dd891b1232243c26583ab0ec60a9c04e84d912ca06d40bf89f7036e0b9c3648a6f0ec21d5a071c82505a219fc4f387db10aa344c729863f187e22b470a80e30afe0eac32b864d0e7a30ac62a8be9172e387471b8949140a121434489e1168223ac35a403b9bb6204419b8cb1198a2ef40af899f1b9a378c70a862908fe15dc6898c050d162cfc329894f104a3b7c1af851704de2acc0a1827505722fa4615839f12c62244112873704aa1dfc3e7803a85733a8c70a8c5518a6276c317869108122eb213ac65b0c9e1c9a137cddb0ca61afc75186a1172e1f8470e8e291c6e255c42781950ff63b2c59a8bf917b1076600587a303b2190431e41d980160eec16182d10c7e190c0178a9f026e18cc2c082b903b2279c5b086fd0dea09d42e488f90ba61adc45e873f10f226344c7862283b3002c161863f0c860b441dd81370c660ae454f88d710221f1c1ca80b71ca622b43d18ea31a7a076437e4209905a0d7450f41a5834a09a42ea83d283b330fc23f85751a2618a43558dc509b630ac76f8ddb06be385475b8cc50b9233342e986950c4215dc134838b04de1a2c0d786010ece2cec54e85cd0e7a158433a81d9013a08244cf89d7076e198c3298dcd01ea08bc2d98de30ae632c40c7850e85732a7c005819514da1f0c15c89e716c21bd413a89fb13ea23e414787db0d6a2154475889d01c61d8a15cca9f05a218fc3768cc5001629b43e181950776235c6158e53187e22b46ed835f1d46204469e826f9c2a21ec23f85751a2618a43558dc509b61ae42b08edf1d6e3334278857707161a2c54e8bbb04de06a413a85cd13da19d40ec8cb1133e2fa46e6839684df21ec6e28edf0aca0a3c287826f03ae32c46f1860505710b0e00587a30c790b066668694832b29b43f2400d863a065400642b982be2f0214cca5d14d1078e0f18a0884eb078c5a842698356187c29e424f924610320ecc81102bd021e3b281d8802f005c1f9808680171c640054243854a156c3d04069873601a211fc3e90ada2fec31b41f98a2e1294129839b0666048c14983f1091e198401c82d683e30ba403d41d587861fac06081d483b70954129885483b3170414741d580c603ea0e6c2e1134e186c2bc418f83ae2e5c547818e82af3b2c6e28ddb1d4626dc13a8b570b6619346588c550bbe2fa46e68b970bd22cd4328826882a30f0c0a840cf952e033a0aac533078a0e42096cc2b17d1048e129851714fd045659f865281c3373433740cf88c61992057c5250a0102ae222844b074901be32b8c2a80d3094c28b833314fe0caa005c7b50015017e16082fd00bd003651d892680170efc006800b0e0608c402d855b0aae1bd40b9806909ba01bc2fc831d06da2a443ed84c1140e06c425480ab12360e0c269803e815712ac047832f10e2143405f80e080df016c1188703001a05cc034800b0ab6137403787b70f5e07342e485d30d6e1a8c057893b0f1a1e8c56781df015606fc0d881bb09821b241b6819901a61efc4cd8a630eaa033a055c231077e1e343d1817309ba01bc56781170f6e02bc49d80ab12360e0c1bf80e3020a172c2cc811d0c620e24146836d000a06643e088e707b902ae11883bf0f1a1e8c0b984dd00de2b3c08b811503861c5c38780ab12022fdc26080be822b08c41df878d0f4605cc26e806f159e045c05784a909820db45fb8751033202ac00e8abd025a02745318a6d019d038608a828c81a726844d185990fa2038a067c8c10f8102ae14684ab04c2240409588f680df0efc5ac80c50172) (q (ReplayFast.packedGroup 6 0x15c05b816b18aa314c08f81210d2e1364407818a82d702a40ac8517102232c461f82cb177a057c4cf89070aee0e2c3458dc51b9a18241e580570e32344c7868edf1c522fa402d8e350df228144b58ec30db21a7c76b8a6909b21d9c407816a8017244c0058a02831713644fb8289169a140c23787450aae29bc4ea86c904622f444a7893e82d713644fb82890a061d1453786c9168e0872014c3cb00ae12e4138853712ce20a404b8029054e0be409880c31229025e2a885110f3102361e58057017222940b987d301722e2c1e588bb0a2e056416e82e9176a089403c8143011a13644fb8c0b04161d14056814904a2025a014c3cb00ae12e429b896700a200a41b08231036e24fc000806082b7137425282930736145c0ac8253077209f20abc519044a050c405825915e503b60548f0d1dbe276c31780ec82830efc26e80a91e1a3b7c05c8491044a05cc5f880ed881203b43a3413782ee2dca076c3e7151a050c28b853b01da23ca092c0c1101d041626c850281eb240c4a040ed83da05aa071c2611801033e05c85f281531b940b9802f02c2015c1dd87a30e4a18f41188b590f6e1a4c45880a90f3a03d4531894d0a2e0564297853509de13cc27a8a951746038c09c86710d92029426084ad1326266c13980d3019e0cf425589cb023217b449740cf86a20274076875b13de1d444ef85b105522f7c2fc80ce81a70db4069883a814b029425440f5805e22c40b087250f46298c4a683bb105a015c31e823116b202a407a84c1020a1b244c9895d11de1d6c3a880030956052460585b10776056435d863711d2132c08ec69702b5041631e8231125a2e6c3d2870e81530fa405440f5846220b402b8a0703620a0a013c15900ae0a4c252839b04fa19c401340ed9336027404c875b16a6000c3a840e380ae24b457c8aa70fd60e4a052caa70149036e5aa81f881531e8c0b080a881a31fac43240a980ae0eec25c863d0c7608c40a5814d02e62d6450387eb0ae2099413e81c10a7214c441540a789821f3c4ef409b8a320502043caaf13b901fe69487751a4d01be011802114bd01a60d781bd10f5006e00c801b14bd016e6e28b7d0bd21942026c1950b960b8201dc78913c100de4ed8b3080170dc43ec88f8800f01a401d863f187e11fc72986410c8600dc4898eb70016156c69e8edf0b021bd437688f91522104c66287d90dca38a4658835b066e1c644088bbd0aee344c0af838b02e6267c3458611000e13744fe8ea3137e013401d80690ab619043d186f50c86160400389fd0a3e016c01b84130c7e23e43fc8389137e137416886e502e6244c30383bf0aae0a4c5098abb058e0b34331803105f20984037845f08ca1cec482406f877e1074560813f09d62d54335809b051a04744eb404d9b8a1bfc6e683d50c1211e42e9862104d2164c35e86a100de37144088cb11c523314729863f187e22b42da86570c9a30ac62a8be916fa17a43288e351c9628144b58ec30db21a7c0268ed680df215c434404d97661922003c03b00d2016c31f82d1006e190c2ad864100161bd420985810dda2a4437288f90e321e043ec89130b9206942e785d30bc615a42f0862100e2078c0e382d10ab6190432185810dea2a4437284130c7e01c469e8c3f08fe1bb419b857707161a2c1ad8811198a32c45de815f133e184447c80010e3205cc3ec87ad0aae15440178913009a0a9c00389e700861cf404e861f09b206d43f589f70276148c36480d0800f1904321858115221b9440886ed066e18fc61f8cc519622ef40af899f08fe15dc1c5868b1bb62cfc6e28dcd08f2104c714878111f21f6476f8eb71d460f6400389ef137a394c1538ddb167e204438c863f077e1f6400086410c86160445682d112261e8c28c84d900de06bc3b380870e7a232c04e8647036a09cc0c5831f06a101be6898c3f1d6e21ec147861f0fde1cf41c4876904ee26cc42b806f02ad001e68987190c82190c2c087ad1dbe394c31f8c3f115a0b4448986070f4621444ef80430cae19344fd873d0e92001c6158c55149202745f482b713ae0edc08880f50ae50136168855b0c82190c2c087a30dea2a44372807111f21c643ec87ad122601344f38b61141a2164021807f13f62f34326873d000e25bc0fb859d043e02a2026c6430ab6190437a841305a218fc2f986ed15221b9403888f902e61f641ec807f13de0efc28c832500622bcc389812512f613ac02680a681a329bc10e40a994ae1912053c66b051901fe38c86410c8616043d689130c0e1e8c428885913be010c32689fb179a1d240038a4303ed01c61498a13058e0b34018897a80d300ec168843d054e01a44fb809b05a21792034c3c3005e0b4434e404393be01fc42c403b80161c643d1863c806f385475b800b0f46016c01d80e305a218fc3218641115a30fc72983bf08fe207c05b86290e32029c2ad85570fce3b7c26e8d3d0dca0c74662833703a227f42c08cb10ff22ef42bb89bf13be20440b985170712057c1c5899f0d161844054856100d237146e6807100860dfc3b980d10e6e2bc440980370c910346751835f0d7e1a846898e151d6e034470e8e3712ae392c502868913c22d044b28a6d0f8629a2021c05b1d6e00ec07182d10c7e22b472983bf016e18a405386430ab61f9c26e87a3103e1b94320858113fa26fc0b9831d0ff2) (ReplayFast.packedGroup 6 0xfa460485170972015c1e1856d01f603fc37080d30e1e00940a58903166e018c08d81190a06036c296407d9d6e05cc03e82e905ba2ed4112884d028613644c88251015901f604488ad0a2a08c403e40899b8a37346ed8de3073e38547298225109a050c26c899117e209441098409051a255c1068bd480db02e40848089020201b446a40cb8196002c37a872d01ba02e41d140dd93ce2a4446688868197032c1548960819702e4451800b0486155c0ab86f502b605cc5b084c109ba1bb41cf8a6d0786015c0b08515116608c408680ff01ba07040e280cb02a5056e32b865b0afe23e20abc0b9073e284a0a2c42909e1050649d89e313ea277a09bc82905de2b9c22e412d894a21d2095ccb1066e0b2c3d989cf187d047632a8bbc822305b40a68940821f29b40ca829a821b06dc25486c90462225a004c7b7001103d61498b6481db16ec342868081b7127c31540d380ae12e4604823f11fd033e327864d0afd03164ed862f166d02d62d8811c81530f341c8400b8486002c372408d9c520232005c1d30015023637c80711c6901e671486bd06bd01c630985a90ca101862ab8166807f315434b8c52804f26cc2e6801797b2072a005c00b007e005c38c87a3171619fc06081e71206009a014c4a904c21c3a005c03f06be38a470a8dc51962241c61f82cb0aee0e2c69e868b10222e2c6628bbd02be267c0708e351c96002c6ed8dcd1bc62a742598b3b0ac21af41e58e53140a1214038802903ae00dc6f78df11856258405c839f05b621340b9806080531bd45c580a907963c3476f8e2906f6278434481731d6e1e140144071815205647298811196230fc1658bbd02be267c1af8e150796344c7868edf1c523a8c3f0896b11323aac4f080ed06f62fa40eb8c2b1bde37c44b080b90fa601e43f582db13ee13640c44061882a2bc201bcd13172e075c0c78be9035600da01fc03f1576002c38c80e30c0e1e8c1e5805700e20b440f38acf161a045c0b9870f0db9010e0b68670807f244c0058b8b0796015c02180b9114a018404687e3141a195c0b98861046200fa046c0a9008601841e580b900ae01e41a6869d0aae08ac02b83cb017222945c586f502e602341188515127e195c25e89ef02ad02363e980b900ae031453a8aa3021a043c15089d509b211ba030c0570552209406780c504621bd449f40439ca61c64005860717161e8c69e83cb00ae018449d86f500860aa4548882512aa190441d893f13862c3411887b702e6272408b80d3071209cc43588f70062105409588b48087394c69e8811196230fc1658b8b198a2ef40af899f1856002c6898ddb1b8a37346f18061090e063c71489070aee0e2c3458b3f0ca238d437c8a0509662cec23c891301520f2c7868edf0f76164c35e84850086007c4ed878517b22fa475b80f4808732c44838c3f059634f4259857707161a2c0058b3b1bb6204438c8b8b198a2ef40af899f167e37146e684791c52244c72980610f76121c2c986bd1856344c6f1818f0ca238d437c8a05090a02a45b084c100a2279c49d8173141a16d43f187ad00861bd41e580571e1a3b7c0468029046208b475b85150e7a1a24326809d13c231545a48be9166a0c2c187806900de2c8c387864902ca04da030cc2b122602a46ed8cb1120e30fc165857707161a2c4088cc5177a057c4cf8b3f0c0e1e8c2598b3b0796344c7868edf1c523a8c030801913b61e145f48eb70222171c50180b50c821f6418e40618152331406d8eb712aa025c153806081b73a8c6588907187e0b2c259857707161a2c59d8ddb10222ef40af899f167e37146e684791bc602a47868edf1c520d7c35e86a1025a0d7c7518c3f19620f2c68988111c522fa462a8c530d2203b459880db12d504b65cb805b022238d420486f90036281407acb350d61036e0eb8a050c261f72046c7e3007d01861e584b90a6e19e443b801500a201841b080f4801732c44838c3f059634f4259857707161a2c1e58d13102202a47868edf1c5227f45c58cc5177a057c4cf8611001638541af85610d7a02346e2881f16c237340708ea31c6a392c21f8e53140a25ac44c8eab13c20dec5be814101da04b203ec057017201f453a408d80160f2c02b829307362664430823102e62d6426e80da801732c44838c3f059615dc1c58d3d0d1612cc4088b8b198a2ef40af899f0c2202a43d189fd13b20f2c6898f0d1dbe38a4303815b1b8a207c5b08dcd0dea3a8c3048bef011a30ac729800b02e6051400c836f13b61e142e386bd17d23adc350805b0da638d437c86cc828b02a40ad808d1ca614244ec8cb1120e30fc1658577071634f434584b310221c645c58cc5177a057c4cf86111b8a37343048bef103e27f45b08ea30dea1eb448986070f46344c7868edf1c5200a475b835f0a2e056435e86a1028a0d7c6158cc50796015c61f8811196238a41688af703ce18dc5678a030f6e19c434686d30d3e3b5c761896b140a392c71a805b17d2314c31780e707fa0a320a2c16b054e011c50085f30b6a2c34192858b0fbe23e401885810ff22d0c3ec89bf0712232c1b8871312ea051457f416b82b6207c4fe8b611d4602a40468e5313b232c44838c3f059615dc1c58d3d0d1612cc4088719171633145de815f133e18446e28dcd0c122fbc7148c2b0dea00a475b835f0d7a1a840ac85170796))) (q (q (ReplayFast.packedGroup 6 0xbdc0b980c3018227dc28c8a9b0e5e0b444e18bc7010625340a18a6305ee015c11182f704863b7c7298ddb1b8a34f44088cff01062f1c19b8d07198a30ac65886050d3237346f1853f017620c43458b3f05660bec26d8611057a0f2c61f8eb70946127c1958e29010e03a4117822d1a2600dc037808d1c3e28147188258810f3adc54d8083198a1cbc5e38cb11a7a0bdc4088cff066e341c61586050d32376c29f80bb10621a2c59f82b31ca60cac7518dc505f6136c30882bd00f21a84043821b14c625341e580f31c52127c25182f704863b7c6ed8dc51a7a204467f82d1178e0cdc6838cc5185632c430286991b9a378c29f80bb10621a2c59f82b305f6136c30882bd00ae30fc75b8ea3045208840c181e7125a0c3c03086c905520d9418587dd140a344c01b806f1c3e38c40c08409061215ca079c0c3018227dc12185190286015c0ac863709b22c7c0a480f30652096c210802d025204ca043ce2905ee090c76f8ddb1b8a37346f18d3d102230fc7518c2b1c2a0d7c3ee8a051572344c01b806f0076021a111c9f9083e04bc387811305d219243b581e7125a16d43db84a90d9213044cd889b135a26c43e88222866316dc03b80fc80e7092c03985c480cf01ac03381fe826704cc179432b95360cac396833b06390cae24f84a305ee090c76f8e531bb6371469e881119fe020c5e383371a0e33146158cb10c0a1a646e68de30a7e02ec418868b167e0acc17d84db0c220af41e58c3f1d6e385419580e9045e08b4689803700de3874373815b140a0962195c2f71ca630ac0418cc51bb634f429f8cff01762f1c19b88310d1620446838cb10c0a1a6459f82b305f6371426d8611057a385424f84a305ee090c76f80c3018227dc6ed8dc51b9a378c69e8811187e3adc7518cff185601841af81590d7e18dc3508b1f0292344c01b8a5f00de387437382fd16322f2c4f28ecb14d22ae413b8947100228ca12ccea306be07240c082590811029e4a6872f0286029c2c28827104a0c7437a880509a20b9a191ca7f0116092c28d84d90b590c3e4f781831496277a053c0a709510c2e5e68ba911ed0c0e61f8c2b0d1e00fc19142fd9a2601bc373815b140a0d7c0c042fb8176054a17bca9915361bb203ac0750b850bbe48986030d0619a2175ca690aca26ac114866685d308a43d38190825b0c0409642bf80360afa12cc573072a0962159cc3f19fe37146e68de300b601c453581a103ae315462982b30d2221ea037cc3f00dd06866e28dcd1bc60682173c61b02210b8e5ec82e316690b961cd836285c72acc22082b485b70f0c31b838683bb050c5e941a183422df2037c27500dd06860eb81dd034101be67f8c2b166a01bc03482b312b22cb20d5c1ab1661062e75b8e3d06de189c3f4818a835706ac2e6406f99fe2cd4037801b14be2c8416d42e19776194c037801b16422a2208dc11b15550b7636387970de2135a096c03902590b6e4ed83e085af149c39942c3886e110c20f42bf966a0ad667f85c70aca20bc15a42bd97de11e418188be84eb33fc6158605174a09d215cceab140a059215bc673085500fe01f8b9084eb1d640d48274856b2e944008ab28537165476b42918b9a150a143c699151219d4141c62f164109de36b89dc84eb33fc5598b91034109be3f583bb071d09a602e82f283670fac25c874b0fd6282a0cac3bf0921063e49081b282d71afc4f286a11d561b5c75f8ed9031d059e0b38eab025605ac0ca414b8296115c227418195723b5c2eb86bf13ca1a8475581811d7e1532105cb190dce2814105418996322f2c0c4425986120f8a11fc5171709065e3698196843f145c19a420b950e05920d3ce1f034d08262ff8612810f1b5c04341f1940a2aa424286d716ed065e09589e5084a2aa40cb41a59d4606920b2cea302c907be05f864b03c7128420e41d98f6e1e3a0e9c1ef0e7a1b241188ac6839f12e441441cb8d7e38743508b190dce1b4c502838083133a8c0ab86e30d42245c0d2416582ca208c2eb811d031210920e3c8111819062e7518e3102b628140c58ab91d561b5c4f2812b1c7e10cc47d811d14d226220dec11d0849063e095818e834f055c71886a102b6069a0a2c811028906be35e8bbb0d421f740d3c6d3140a2dea0d2ceab0315063e0c78432832f262408e41959dae10940c7c5d70239062e75181651046175c08e84330313138c36b816708b23ada0c2ce47079d060623586d482d711ac762416792d61b520b2c96b1d89056e71b8e4c82af38d436141558aea1aaa0a9c5750d5104ae78685ea823b3c345694111811e0ce2052c0a5153104364ea8a98821306140c040ed8dea2a6a06fc11d153503764048a9a81b7155c0aa40d38f6e2882065c29306f102263948a9a81071bb454d407d89320a1a036c29101bd018e3da863f01d90036006800b06761cb418e404d94da0132012c4950e0a1232006c16101960f0c03680b9114634f42ab8c3f08fe15d455d8dc5039e3b7c4b082a7054202dc28b839f1c2a3a8c68986290d56136c3728cb1025620442bb838b0d1617c42b088b1198a2ef40af899f01c201f405c88a31162032c1e1806d0aae02dc55d851707ce12e401286ed00161c943d1802f0c7a130c11881730dea003406940259812009438782310222218460581730cae196c04188e304aa2ed41888b56804b) (ReplayFast.packedGroup 6 0x346c615853f017620c4019842b007e150a071cecb1d9a16f420484650232046a002ccff187e0b2c6838d1b1856038c544857b000a2c843178542828f0f2c0ac80f5070e1a7415389f709b2049207ac0c1018613645c6405b80b62a6c17b829f010e1cb407a41338dda1b946628cb1028d03d619d831c810f07e4129839b06c627da02dca9b00b60cec396831c80b7021c153805b06fe04cc0a18dc51536146470a832301ea331437640879536021c19d872d0639051e7518c2b0a7e33fc17d84db017630fc16588310d162cec2b08d071a26346c6ed8a9d05c21afc350860504ea01bc34c8156810f0f0c0a3838f153638541ca8087198a1bb2043ccff187e04cc65882cb1a0e344c68d8ddb00b634f46e28c2b0a7e02ec418868b153a0b8417b88111ca6156c76f85570aa20f0c02b8eb701ea0ac414c808682af2e5c70f820a828f016c1c180c30266050c6e28a9b0a321bb437b86f5198a221c70a832301e904ce54d86e48253021419489f881eb33fc61f8cb10596341c6898d1b1bb601cc02d8d3d185614fc05d88310d162a7417082fb09b62cec2b082f71022156c76f85570aa23adc751860500de09d434c8b971c3a1b9c0ad835f0d7e2f2c21f8ab902ca1b5c755812b030a109408e85d71dae3b2c2de840914d2251c00d88010bcd016e099805b052610f202dc13305ee04a469e8243102232c407a8627028e0a8415384d91ca6016a0a3c133087903d60948d3d01e904ce0618073018227dc0ac87aa82532a6c372411585e206b4198405b9bb63714615853f19fe02ec61f82cb10621a2c54e82fb09b62cec6838edf153601cc28c8eb71d46344c08a85050dda3314302806f04ea1a645cb8dcf00b60af470f8b19140a2ae40b58e31063206d208ac073169903f60fb859d0eee185439e40f599fe30fc65882cb1a0e0bdc03982431dbe20447298dc5153630ac70a80fd05420a9c3d584d907ea27dc2908637036a0c643768cc501e903f603983c3070e0304061823f02b2136207ac6050d323a8c615853f19fe0bec26d80bb187e0b2c418868b167615846ed811502ae1a846e68de31a2601cc03780371c3e1b9c0c5818881e733fc33d82b681c70b2c6838c2b1a362a242bd807f0521029e247828d025223da039c073014e0b441e580f4814f0bdc54d807302e60f2c252872f0286015c0718231126618f43b582e90b4220640ce80a681c71bb41e582490a3212940a18057053e038c5ac8bc70a4a0a24383833100860a32053c2c905e101de1e180f480e701cc54d872f02860bdc02b8519005e0f2c03b82f702e501de03b806709a501de54d802f05ee0f2c28c872f0286015c03b80a701fa08c431e82e9033a1c3c0f7814704c203ca07ec2f700e6029c6898e2900ee3714615853f19fe0bec05d8c3f1536090c3768cc5058220c43578d071dbe0f2c408814300ae3adc6ed8ea301fe34f45e3868b196224bc2f88a9d0c0a09d403784090d32373c58b82bd00f2023421f8bc90da62ae476b85d709c610945cf8ed31d7e3aac729803a80cf08c43b5890b00ce040a079c4f30cb1029e03b8a9b005e0bdc1e585190e5e050c02b80a7046218f417485a1033a1c3c05f810903c5029e54d80a70e5a0cec18e40a799fe0bdc02b8811153601cc12186ed1a7a2f1c6588c2b0a7e33141608d070c0a1a640a18077079603fc49784091bb6371405d88310d162a741598edf1d6e385472980879bb633fc17b8c3f185614fc1608d070c0a1a646e68de305f602ec41886af0d1617c454e82bd1d460d7c689803700de072a03bcdc5185614fc67f82fb01760bdc61f8a9b04861bb466282c110621abc6838edf0796204475b8ddb0946127c69e8bc70d1632c42f88a9d0c0a1a6415e82b31b9a378c03b822f045a344c01b806f1c3e029c61f8c2b05ee2a6c69e881119fe14fc12186ed198a0b046838bc71962181434c8ddb1b8a37346f18077006e344c0378e1f0dea1bdc116822f017620c43458a9d05660bec35785f1057a127c2518edf07963adc4438e150dce056c7298a05010d029e714808d1c622f2472980879d460d9412c8b13030101de6ed8dc505ee2a6c69e881119fe30fc615853f04861bb466282c11a0e2f1c65886050d3237346f182fb017620c4357868b0be22a7415e8edf1d6e3a8c03b8a9b010e1cb419d831c810f0bdc54d802f0486394c61586ed198a376c6e2853f19fe02ec61f82c1106234f43458a9d10222f1c6588d070c0a1a6415982fb0d5e17c415e8edf00ae3adc7518e15010e385417b8a9b005e090c72980571bb637144a68d3d102233fc61f8c2b0a7e1bb466282c11a0e1cbc5e38cb10c0a1a646e68de3017620c43458a9d05660bec35785f1057a3b7c75b8ea3061e1bdc37a8825063a134401b85f51c3a29a417e4087814e070c0df840906ee068470e8b19140a06043738d1300dd01de71480791a2600dc037808d1c3e2f2421f8e3115721b5c03b821b1ca600ec7558ebf1046175c2718425173e3b4c7658409081e096c50340779dbe38541af86e3030a09dc729847280e7030c0608a9b05a20f2c041814305ee015c28c8243010e01dc28c80c305a21cbc0a1823103ce03c43b589ab09b213d4000831d00e61f3436840778662136412589f902e60f2c079894d04520c3c2c28825063a16dc03b89cc81e7242c03380fc810f)) (q (ReplayFast.packedGroup 6 0x19dc02a84d88043008454d8003009218fc39787b50b12171410c806b012224dc507404980060bdc04181730091015625c8055054e0ec2024c3c300ae12e447185270972008c131825114aa0bcc0d9813115c1008617b8003089a2a6c02480211dbe000c17b8e15097237144088c091a7a0054729805b03ca2e2c481813306de238a02dc00300920f9c33b404985ee000c54d85270286302403384fb00b6022c2d6832f06fa0e0c024405b89721bb402d406789723024100806705a2288c0f28ba70106016a033c4b900ae302410081430a4e0f2c00a86370e5e020c02d80670ad9016e47186f28043000c17b80d90ab60054152807a8007000c01082f7053e01ca01ac6670f7208a40ce402185ee000c0108a9b0dc90086252851905260e6c0438be1025a05bc01a857c803713041764003803614640798dc500b6376c17b8ea3185614fc67f82fb0176344c0c1855b07762a6c69e8edf0c7e1ed426d86e51962204421c8d071062346c3458b3b153a06946628605174a1a640948dcd057a01e4046843f004213b437d8e530006300c03a40219d46060c00d80f31a7a30ac29f8cff0176156c54d86e5196210e4418868b05f6371426d8b3b1bb62a7417b88111a0e069466286050d320af403c8dcd1a26346c5d28129011a10fc0a18edf0aae15447298a050006059400c802106d6080c75582131566083c59c803a80073adc7518a051572059436b8eab025600ec212811d0bae3b5c0018408834b2a6c376418383062a6c396833b063906262568b72830738546ed8d1319fe30ac00d80f315361b9465884391a0e346c69e8dc50a7e02ec418868b153a0b8417d84db1676158417b88110ab63b7c7298189198a18145d281291c3a0d7c0c1400380060afa0c1ceb71bb63a8c35f86a11632281455c81650dae3aac09589e5084a1b9c08e85d703063b5a0c4ca9b0dd9055e2da8156803703cc02d801b129a0dd454d863f0e1213ec277821b100a06243f8827307760d4c190401b985603cc3598cb105ee204454d81a50dda3314302894d00b618fc0a185270e5e1ed43848a631a7a270c37b86f509f6183c40289ab0f22023c00d87bd0c3a2dd426886190eba0c74548827b0ef221e43c087d10f720a3a0d2c0f30d6611d424082f70912156403e805b1536068e0a185270832094431f87090b120644089808b06e6085c2e241a18a4e25943b9828c83073b2c766846708d226d4171410981160dca079c0f303c207940ac87eb0d4d03ce0a3805b1536060c08480f30c7e1c24402808f0c1e086c28c82f70e5e1ed40b9837514c61b941dd8913129a050c190879101661bd43f889ef152209cc4ef898f165103ce54d81090dda331461581830dca32c4302852705ee20440a1805b0c7e1c244d58d3d003733fc17b8c2b0a7e1bb466281c71a0e19ec6ed8dc5017620c40798a9d1c2a0b8417d86af1676158476f8d13174a04a4729801a816726ac0598045165e19a2084c05b15360bdc31f83bb054a1b94384852702e212540a189ab0b461ec43888191051a042413088f6833b023c402401b9d463adc1af8e290fba385470e8e3117962ae435e843f03022a0c534840904ee068c00d8473056a2cf20c5c72b0575060e0a3818283130cec1ba831c8307016c0ac8a9b0f7a18fc4a68a6105ee0b745f2861d0e5e1ed4364875d0286090c38481730c1e29cc3b8877b011e18645ef87810fa21ee40cd81c3009e1f3c33e81b682f7244c17b8ecb05d6100c50a87430b6a08ea0b5c22709460e7453c4157904a12f2094cddb0af62054077411b8a4e022c1ae832c822b244c48d8964814f349c694862512621dec1d4405b85ee0f2c053805b053e021c54d829300ae1b9450982c7059a00c417840f58a7e33fc05d8831180a0a0c0a240738a4a12941298129002627e202dca9b0dca376c6e2807305ee34f4615853f19fe02ec61f8243022a2e2c66282c110621a2c54e82fb09b62cec76f805b1a2620447148eb71d4632c4202806f04ea0af46e68079172e023470f843f179238c455c81650dae3aac0958425023a175c76b8ecb1d9a26d44d984690b9a2f6407a836b100229a208ace531bb6371417b805b014e344c0398d3d1536090c28c83cb028601243728cb1000a37346f18c2b0a7e33fc17d84db00662cec54e82bd00f23b7c4088e29187e3adc751811b0d4215442ab815702f605f43768573198a01bc1598037034d03d6238835f030902be5d28302814f2a6c0a183cb00e6146417b80570182030c4fb80f503d6129412482930a4a0a5c20d80af12061b942378b1f0aae1c1c5878149014e0bfc08a40f580e60bdc02d80c1018627dc68982431dbe2a6c69e8c3f1bb63a8c615853f19fe0bec6e284db0dca32c4019800516762a7415e807901ea15442ab8e530d4205ac26c815881eb03d40ac416b9bb637346f185191a26050c7518cff08de055c4ed836b1356150c1108ab301de27cc59a808d00760ae20abc1430a32056c6f18eb71d46075c0468a051572059436b8eab025600ec2128b35023a175c76b85bd08122d74001815682b7297c4f9820d1119055e22482b482373b7c08d8cc50dd9046e7518d13000a00cc6e28c2b0a7e33fc17d84db1676376c54e82bd00f21a846e68de3187e01bc01b803b011a28140d2403f9c2a0d7c0d7403399fe30fc1658d071a26) (ReplayFast.packedGroup 6 0x34f426d80bb196210e4418868b0be2341c40887e7198a181434c8dcd0c1211e476f8eb70bfe3a8c7148e53007d01d617b8003000a002454d801100821544043815915361b940a186f7103e27f428c87fd0c3a018c536807514da187401e87b50dee207c4fe83bf0c7e26fc4a7858102e61cac16a82a3180e1d7436487a905022c7c31b82890fd6224c26585b510c501d6579841f04aa04bc51e80690e621cac291894f128a095c19f899d0b7e23843a6817308be16941478639161e01d40bb4087801230ac29f8cff05f6371417b8003000a2a6c1df89fd0f6a004469e84db01761b94658843910621a2c2f88d07102201043f38cc50c0a1a646e6860908f215442ab803d02861bdc40f863f0a323adc7518e29010e00f476f87b50dee207c4fe863f0bfe26fc4f7894f0b021cac30b8c070e7a1ea414081db0236394c01f8ecd14d226044be821c810f107c03f87310e56148c3fc894f14de277c3c0899d02e61e1c4f589b108be2c3c3438177039201d203fc1430a32107c579812f0ed605cc0ee811309da20b203ac08f072a0cba034c1430f6a18fc603876b02e61d74022811303361712020c009028d00f64fe892b01a5004631f855b07da234460382290f4e05c424a84170b6a0042004c009000a0bdc0018a9b0c7e298c4fe894d0dca15740b9870902862c3c02281910e46071401981a1007a058c2ab84f9034500f60a183bf0a3206840b584ab072a05dc416895d12ea2672019c03d06ea0c72008c1430a320fb43f989c7100e095409784e1022a044a004c2f700062a6c002872f00c61ed430e8a610c7e14644a686e508da15740b98709028601143918c070eba066c2e28974800b30ac29f8cff05f6371400482f71a7a136c40880111dbe2a6c61f8ea30066344c010868b0be201a42ab85510dca1f9c6588cc5000a09d46e68b170c1211e40468079087e394c02040698012051a020ceb71d4633fc5028ab902ca1b5c755812b00760104212403380062a6c01989fd11121bda019ce15185614fc67f82fb1b8a002417b8d3d09b602ec54d801100661b94658843910621a2c2f885610aa2155c4088edf187e3adc751835f1a2600146e680e10d7e394c35087e7198a09d458b8e1d1632281455c81650dae3aac09589e5084a1b9c020c11d0bae3b5c7658ecd0b7a119c4d9846516ba2f3c5b440338012051a00cc0190ce9004617b8242801f2a9c0d0400980d22534001881f13fa0bdc5318009007a2a6c37281870e5e0c744df81730dea221c45482a3077e234c1b8815900ea0fd427c86370fd60e1a004c2f700d2000c4fe8a9b0dca20446898cb1129a1bb46628041006637146e686091c2a30ac29f8cff05f6008435785f10ac203845318edf187e3adc7518d3d04ea2c5c70e80091c5201e4046835f1c6210fc5e58ab90dae021c7518e151b8a30ac29f8cff05f60bdc68980210d5e01a4001881f13fa2a6c3728cb1006617c42b08811129a1bb46628041001201e46e68c3f1a7a09d458b8609011a10fc75b835f1c3a38a47188bcb15721b5c0708173137e3b7c05780c30022003c151835f077e3adc3f580d10996144c03f8e53030102be1518143000632c42938a631a263adc6e28cff185627dc4fc841f04a22e842df8bcf0b9a2da4371818513ba394c2394087863a22543fc86c1133a394c7518eb71572385470e8e3106be000c67f8c2b150606044ee8ecb08e6119c2df80870dc501d60a1851900ea107a043cbcf0b9a2da203fc5c70812222c09e811a801301a4001881f13fa0bdc397802f1386050c4a689df13d61bd40b989bf0f06061c37687fd08da00245ba82790fa2133c5568a11123a293c52888830ba2183436d83d503521bfc0ef827f07b619a40cc823480eb15740a185190832086c017872f02d2166c18f809d0286146420c812f005e1cbc5318351069e09cc27a8a3d03ba0a3c3b589b30ea62652034c2f7054a2bd2033c5bd0ae60f5c02ec1c9072a2402020cc2b0c0a33fc21c8d071a3602ba010cc3f185614fc67f80bb1062301407a8145003301fc5c4400380060bdc22682f7000612e4010851907ce080400c82710a6e0eec28181e50fd60ec4020805c8033006454d872d06760c7202dc33b0316221a00ecddb1b8a00146e68de3187e33fc61580ef003a276c2a1402180b60bdc001801900422a6c31f81430e6a1c241ba8173063a146429b8067038606fc1dd8271097201742a082f280cf1f3c0ab877e80bb0eec13884b907ce052c24d878510ee2374210405b80322a6c37b86f5110d008617b80030972015c00a80210386016c31b82710f3609a44eb402185ee000c00c801500420154024405b82da019a024c2010cf20a22010c17309722a6c02b801500420f0c10086ed0e5a0f9c18e8527100609cc51a82a70fd613645c0859f11c602fc21040218c6e080200eccff185610e46838d1b1b8a04a40eb854300d206aa00cc00305ae006417b800307d20f9c024401985ee00840018a9b00322a6c37240198de6006400e870f02860fa402784b900ce017431f805b0e121f3a02dc4b9009e006400e870f07d2019c02e863f02861c240c985b500b5017602784b9078618dc138879b05e601740814067829a020c0db405b87d2013c25c827100aa154c179828905520c4442981db12360d8a010c00305ee00841f383e90093)))) (q (q (ReplayFast.packedGroup 6 0xc74102809d0fb6191c3ca81e90fda0062033c01500f5012602a804880bb006c1fb898480572fdc3f5802b014213f202dc05d104e016a02ec9e700b9018e4c787fb05a9017659385af00b501462da818c809f1b7c16f401b8036051a019c0050165006e54d800306ce00cc3768a990e5e00bc5e3801b13861bd43da81730e121474531814302d62b5c307808f010a1e4401283f50e8a1c2c42d86c90a6a26ec3af8a9106da08443bd814113f600143e880b280372a6c00183671c2a3714615853f19fe0bec05d80330dda2a6466281c710621abc69e868b0be215841af84dd1bb62a744088d07178e32c4302867b05c21afc4478edf1d6e013c0018a9b058a00bc39780330dda2a644e18e53187e13746ed8dc519fe30ac29f8cc5038e341c4088d3d178e32c4302888f1b9a378c1b38e1505f602ec41886af0d1617c42b0835f153a19ec17086bf00ae0eec76f89e71d6e344c01b806f1c3a1b9c58c8bcb090a2794554827708e6056400d8159058a00bc39789c300ae0eec531893b13ce09cc47383d1145a25dc4b4805105522fdc42a84c113f607dc179405185da1a9c26083f516161d1200dc01b055200fc5fb401b8d4e0fd43a2870b0d920d1400d89f0809f38a43ee8e53140a1214020cc3f1bb637146e68de306be38546158d13006e01bc54186e30ffd00fe37a81410dee27ec49384d1145a25dc2a48bc30d9e215444e80a70bcd00f636482b1113d00ce0418243153100663ba880c801f003c54c4013818206d2008cc3f19fe30ac143869900322a22007c1c3009e06da002c49f082a0174555400380060bdc14f8073094a001412989f8800b094c172400380060bdc0028013006614641f38a9b0c7e1ed40a1881f0dee003c59280110c7e24940ec872d0c3a244c40f81430f6a14645f587310df602243b581730f520c743ec86ef050229642674011909214dc2a8855717d61b94398876b02e600f44f7880b0b1e0da4587804508a6114421a88df0765003e009800305ee00140198a9b0c7e1bdc40f81430f6a0f9c3728011109219dc2ab87310ed605cc01e89ef0f9e164418b8045001d00f64fe89df130e262c18a85808067000c54d801300660bdc001800500262a6c01e86e50286149c31f870902e600fc02089ef0f9e29f439180450e2e0944146808b03fe01ac5074041903e29ea01fc00507ce004c54d872f0c3a2994001806305ee001401e86e50a4e00fc4f7880b08aa01a201fc81f14f500f654d82f70026001431f83e502e2125403e84a70dca050c18b85270f6a1cbc38481130322022c0ff806b0432024449b8373077a1972010c36904960f9c0a18317181214643f382c3086210b42a2850301b615440f2890312820424387401385ee001401e820110220f9c28c80131dbe30fc6e28ea3185614fc67f82fb0a6e140c69e81e51716344c26d8cc500421a2c2f8803f1962101413a8dcd162e182423c804100a22a6c396833b0639010603c808d087e0efc02080971ca628140b28eab0076015c25c827112ce1fac17c814b15ba04c41ab8c5316d101467518c2b0a7e33fc17d8dc5007a146400283e70006004c29b8d3d09b60bdc68980210d1617c4281803f080a37343048479171633144088c3f196209d458b820906be1afc70a8e1d163210fc60481e504023b7c1df8041012e394c50281651d5627943738057097209c43f5814b05f203141ab83e0807f2a6c372403d8006004c01e83bf05ee001428c83e7040214dc041803f0aba000a01fc369181e0144387803e80a30efc3358a7704da18da020c4b700a100fe0a1881f14f615741618173101610b44a0403d953600f400187f70e5a0c7201eca9b007a000c00982f7000a155c04186e507ce149c0a1881f14f6157416181731016026c587842d14b625040e181a0807b00141f38a9b0006004c17b80050dca08042938143103e0efc4fe894d14f615740b98bb110162c3c125842d0c6e036c04a402582b22eda009c00505ee0f9428c80d90ab6125c0f2802480232b0c2ad876d0741002625885590a7202a2002c00500060bdc0048a9b0dee207c4fe863f0a323adc6e28ea3185614fc67f82fb0176004476f8143102234f426d86e5196210e468388310d1617c401e80410fce331430286991b9a182423c803f1226222403c8e530d42004c4a984f713be1e040bd803513d61b4c0958425023a175c76b8ab9140a02345be80751566344c5d240138012000c17b800513fa2a6c37b803f111201041df87b500221b940a1881f0c7e14640ac8013122600f40a187b50dee207c4fe863f137e253c2c081730e56185c5148c070ed61cf446487a905021bba009caf3083e2cac03f832906e21cc439580130a461fe44a7890314de28f42df806680eb34a44c189310502063a033c2ef051d00fe615853f19fe0bec6e282f7000600140048a9b13fa004469e84db01761b94658843910621a2c2f88d07102201043f38cc50c0a1a646e6860908f2207c2a8855702863b7c2ff8e1506be2eec35f807512a61bcc4ef8781137e2c3c4f58067007e0d7c70a8003000a00f475b8ea319fe018c7298d130d422e94369812b084a04742eb8ed71572281458c8e1d16fa2acc4c18563126100fe03a80410aa2155c17b8003000a002454d89fd0022050c3728953137e1bcc5878067185614fc67f82fb1b8a) (q (ReplayFast.packedGroup 6 0xcfc05280fb139612b41c1886d117100764f28aa90dae04ac212811d0536175a00dc67912aa08043f5401986761cb418e40138cf638a434c81291b9a023454181f080232a6c01480190ab6000c26e80190ab6004c00d806b153634f41af8011077e080429b82710f360d2a008cddb185614fc67f80bb198a071c418868b1022341c6898d1b0022371417d84db0be23734304847900f238a43728cb1003a01bc0468bc9090a000c2ca8eb70da6344c3728cb1003a20446628ddb1b8a01bc70f8e311dbe00cc1b3812b084a04742eb8ed71552394c4f240339d6e344c4088cc519fe30ac29f81c71a0e346c0088e53008100a63768a9880372a6c00d86ed1531006e00c8d3d185614fc67f80bb0006004c49d855b1536006c3768cc5038e20c43458d0710221b9465886050d32371417d84db0be213746ed8a9d057a01e46e6867b0dea1bcc2ca8eb7077618fc37b8edf0aa2155c28e8d130f6a2e94094808d00520aa441289c91522394c3958617140a1dac39e84850da600cc6e28cff185614fc0e38d07102232c430286991b9a376c05d88310d162a7433d8d13174a04a40468a051d6e38a40018aa91506183c56b89130ef20ca401a805717fe00c443540339dae175c2718425023a13e41b384c9098e1b243a2814302b2183c56b820704fa0844047891b006500a600c8003002624ec4f3855b15361bb426e86f3077618fc2a885570a3a277c260803f09de0d9c3848589028626ac02b802902fe12a4174822d000900fe00d80191536000c4f3855b002624ec4ef89fb0282371467f8c2b0a7e1bb466281c71a0e34f440886e51962181434c8dcd09ba376c05d88310d162a7433d8d13174a04a404682fb09b617c415e80790de6165475b80630036006454d80030ab6004c6e28cff185614fc3768cc5038e341c69e88110dca32c430286991b9a13746ed80bb10621a2c54e867b1a262e94094808d05f6136c2f882bd00f214bc2758a6f1536279c2ad893b13be27ec26081410de613746ed86ed0b2a3adc1dd8edf1a7a15442ab835f1c5214746e28057007e14bc26082a313761d140ba89410fd603dc55385f2807f0c743ed8855007e244c21787bb008a2acc729805b0562022c04c8ba706ba1ce41028351041e09cc374899705e21b243a287ea80c72a6c4f3855b1276277c2608ddb07763b7c69e85510aae0d7c714851d1b8a20b4014803f0fc6244c21787bb10aa01147298ab300b500a61dd882d00ae05e40be8b730f8a03e4014405b940a1214369812b084a04742eb8ed7155200ec0a1815b16690116498889d130500fe70a8e1d1c622f2c24286d30256109408e85d71dae2aa472989e4803701ac009853710ee0eec3c280190aae15441b084b904e221dc3798ae50371004e001893b002500563738b448027371400180190ab62a6c00a84dd1bb634f4615853f19fe02ec3768a99198a071c418868b153a0bec26d85f11a0e204475b8edf1a26346c009872f0d6600bc1b38cb113863854302856105c22e9472980550252387402e8a05090a006c54d872f005e187438482bb0dee134435a831d0222201200dcc3f00de1b9c1af89e5155209dc239801b104a209c54d800306ce3854017872f1a2634f467f8c2b0dea272418e84d116ea186c2fa811112d22ad443d880507121efc3b587f50e9e173469485e680370d9c70a872f058a279c3768cc509ba376c6e28c2b13be00fa009c0190ab62a6c00a86ed153234f440880730032000c54d85510aae016c0098143153618fc372861d0f6a29b428e8003104a209c39586f304721dac39e8ad70c1e081c047821504220014059804512360682009c0151d6e000c00c8a9b0ab6394c6e284dd1bb634f4615853f19fe02ec4f386ed153233140e388310d162a746838d131a36016c70a82e110221b946588605174a04a470e805d140a165476f82fb09b617c42b08055090a1b4c0958425023a175c76b8aa90f7a29b428e89df09821bcc37b8063134e004c1fa813b0a061b240a4854f134a2d9c5ec85870f0e25a44b689e511ea215400d86e680272a6402b83c30c3a006454d87b50c7e29b4001855b09ba147400983c900ea2a6402b83c305e21ed431f800300021f6c033885500fe1e7c3d4878701f901fe1e482f1114216742d282b1159e02b43eb40758e560b543b5873d0d92183c0078aca80e730ac29f8cff05f6371426d80bb00061bb454c8cc5038e20c434585f109ba376c54e8d071a26346c00882bd0b2a3adc76f86e50dea32c437b88870566385402a8e5300a3344c00e8e1d00ba376c6e2806f0dce2814242835f032d006e053890880272a6402b83c3028615442ab851d06fe0a9c3f58323002605fc07c84a8802b01ac54c8201000600642ad8a9b00a200541548954802b00642ad800313ce277c1008015003501ae54d86ec80a3279c40f82d910ce1bcc42a82550fb60fec18e82a30fd60a2413e851312360142034c0130fd5019e31b85db01a203e4009405d86be2c6200dc01b024a0a2202ac35f0d7d012635f89e50d42059a00dc9fd00a9006602e8a9b00362c54001894313ce020c54c82010032207c16c886710aa09543ed83fb063a0a8c3f5807a8033000c54d801b01062a6410085fb0a3a005437a80490dee005431b85f7059e015c58a872f1286279c53284d100ce1fac1518085036a) (ReplayFast.packedGroup 6 0x344c76f800f06be001400980071536002413587a30e62079c54c800b0786015c026823114da1f0c43d86f70df619042c08d3d185614fc66281c70aee1c843458dc51c2a1b9420280e11b9a32c4076893f1022054c26d85f10ac2139427b84fb187e394c6898edf0972073c13881fd17d22df470e805d140a007441289e709ba1f6c00c401d9d46116402486e7166a376c0f989fd137e008420f400f9d6e007475186a1004a31540fe85cd0c9e193409f8bf90faa003c42840259d462a644088c3f198a38545f48b7d1c3a01745028ab90dae006c76b8a6905320e544b2401d8012209454d8a99000e0f0c02b89e706da13743ed84c110aa16740f081e50fd60bc200cc13710a9004e54d80130dd900561f4863701462ff2009c00700262b3415382a109b1004e0038013054e0a8426c4013953600140fd80130f46001c398863d04620f0c3e48387073a019406189f717ba145c4fb8507076a2a6402b807b1206027c37081bb095a07040bb4013801200143d180070e6218f4118851704d62a6400585850dea253426184d1003a0a2c000894504aa0194061863713ee024c04f81751761003e4f784cc801300241218a9880132a6c37640059716001400783bb1bb6000c00485951d6e2a6c7298c2b0a7e33fc17d80bb000e371454c8cc5038e341c41886af002a07840f28b871a2634f43f585f1153a346c00980251532001c00781e503c21fac00c40259dbe013c4088cb1080a18146e682bd174a01e4094808d140a1214369801b1dae2aa401d806f00ae00942768173147e2a6402b87eb07760564416827d0c6e034418d8325051a03e401881b0803704ac2eb81bc802733fc54c8c2b0a7e33140e38d07002a344c6e2800f1bb602ec4188b87153a0bec35785f11a7a000c00485951d6e2a6c72980051c5238541af85610d7a006c76f86e5102232c43028ba50025006e007800703ca07843f58a990033156c4e982670d4d005600381e103ca13ec012400f8006001c26e876d0ab6078435383ff0e36099a004c0050012006c5c58a988013000c26e800515361bb454c817100fa0022002cb8b1536006454d8003001e009c26e8c2b0a7e33fc17d8dc51a7a136c54c8cc5038e001c05d8831170e17c46ed8a9d0e6200a43728405057a37346898d071a3620446588605174a04a403880550aa2155c27d81e103ca1fac53685951d6e3b7c7298e151c3a014402e863f0f6a18740448c070f7a08e4502876b02e61cf43d484850da604ac212811d0bae3b5c5548015028600146f780fd1be1001659a8ab31a4e17641088159000a09f455381908053001c0018a99001e07840f287eb05b6051c26e858515b213041338a34804f2a64003802703c207943f58954804f000c26e800f9532001c00181e10eda003c013855b13a6099c16d40278ffa29b454c84b50ab60f0c16d8aa107fe09040b889e71276009c01e8b1c804f269c189400f800e2a642ad876d092a0eba004ca9900ae0eec15284b504e200242578027140e003c186822d08961f12013c285151a2a6425a8265051a112c29883050c59005e37a87190399004640f8232800f2a6c00380110e5a0cec18e40119162004454c800b1535001e00388b104862a62003ca9b0022005c00386ed1531005e0058a990dd9001e008800702c2015c00b86f70dea009c53285170dca1bcc37b86f509a21bb400887250f460b4406080c303ce130c06e879d146e27dc548834300022dd431b8a31026a04e457c81490d920eb43fd88790f0215ac12a852913261f444da841908ce13044de8793061e0a3c158802c804f00bc00ec0570786134439284c310c203743ce8a3715220d0c1188b75146221e43c087d10069005e37b86f50e4a28ec49340078056004400e8017103e1c6429d800713fa1ff40fd80290c8216043c189df0f1a27ac127810f004e220a014c161028e15440ac87fd13fa29b445880570786050c38c851d0f46145411886f300c22d6401489f712a60fd415380c3008e26fc1c485b900a6172c4ba81bf03a500ae5c58a98804f24744768762802f394c6ed8811003a3a8c0088629185614fc68981550e32147476f8e151b8a0f0c02b8d3d04d622c426d8c3f198a071c2bb87210d1617c42b0802705a202dc0198eb7009a051c2ab86e51962037c0af899f1b9a03846f18055006e1a8470e805d140a059455c8eab0dae00540958425023a175c76b8ecb1d9a16f44a38469002d009e70a80110c5230ac29f8d1302aa371469e84db0aee1c8434585f10ac222c4662826b187e376c7518edf0a2a1b941188cb10de6037c0af899f1b9a03846f18055006e1a8470e805d140a05947558015004e02ac01540279d6e2ae436b812b084a04742eb8ed71d963b344da80e5004d00d638c80ff009a035405a828e80570f9c281401d89ba2e2c54c8e531bb6004438c8d131dbe38546e28c2b0a7e20440b08c3f0786015c4588cc5038e15dc39086e51962037c0af8d3d03a21a2c4cf85f1153a373415e80e11bc601541af80371c3a0174502848500560b4401986f514da013447c80cf0f1a31543e18be910f62cd475b801c8057058402b83c30a2a08c45ac80610f461bcc45887190a3a051c2a88029005627dc2058513018616d41db834110850076373801c806708044aa879b00d100a628a823100ae0f0c281846f0692))) (q (q (ReplayFast.packedGroup 5 0x13041b6401380ee0304061829680232a6c376400b95362a643764007800a0f0c0098011002a001c0098a9b00ae002a00ac39b025a048c1998127123d004600480110005004e54d86ed1531002e39680090006001437b836d082621fc5e682ab04ce002a003c00500322a6400b80191532015c00380051772155c0a880c10186002428e839b077e07ac001893b04a6050c252812d002627dc14b8107043e29bc3a28423064e022c3648bcd0ade005200cc6ed1535004e28c801313ee041200bc3bf019609c425c878504bd001e002801700320e6c54d80090006298c3e48083153214740f5855709f613e4017883300ae0f0c193800700120044001400785a60bc447b84c104e629c436486c50e8a09f400384d10ded001e00086f7000e2c0200cc009000622bc51c80591535005e0028019177224341cd824d0a3a12fc0418a99000a012c1df81eb0aae13bc27c801b002e01b4074811901ce062411e401b81062a64025800501d6005a00cc009000628e410d83d1153500561698c11123d002e163827c8013001400482d102a1002654d80050736002c37a86f7110e006454d800b10c21bdc37a88870de61ecc54c8231000a0e6c26e801509820e641498009078606c425482f10aae017a00cc2530a2e12941dc829303f20fcc13e4017860200e4442401592762a6c3d1800516c220dc28f8bed06d9002e54d800b11622a62009c3f308f5003e0218a9880130f0c50b400789ce1cbc00382e7048d001e10d89431472257a002c00715360014396833b063900160028a9b00162a64376400795361bb454c8173000e002454d80051532002c009826b09ee139400780151d6e204470a8c2b0a7e33140e3857702a6371469e84db0e421a2c2f885610786015c2a8855709da13ec61f8e531a263b7c3988019153600240028a990016004c003826b0786015c5ac8a6d09ca13dc37b87a313ce137400b81f503c207545ee863711d20a2407d84cb0a260d1c1a085b505ea0cb440b819e80333a8c3728cb1080a373407080550d42006400380131536001454c84f717ba09ac1e1805709ca1e8c39882d1070618dc3b9809f125a2e6c387886d022e2b3a00cc0fb0ada03fc026834101c61b4c00d8ed71572281402e8e1d162e2fa462a81fd0242047c07281ed098a043200ac3c31532015c25c85dd17fa111c50381d50e3e137452a80150ad9003e0028231000e1cc454c8a9b001629b43e1801300121e8c076893f0ff609ac0f383c300ae013437b86fb0c82160470a8c2b0a7e33140e3857702a6371469e84db0e421a2c2f885610dca101407080551b9a32c441285510aae139427b84fb1ca6) (ReplayFast.packedGroup 4 0x540a7400d8fd60a241d3826f048a217406b85a68003005c00a80090006002c54d86ed15321f4c4fb802f028608943978a630f6a05cc37a86f70022053c4fb80150a322a6c397800900060a24000821b0019006600b80150012000c0058a9b0dda2a643e989f7044a1cbc00e87b507f224dc0b986c9163e0eec3f58289048a00642fe401d80122a6c3768a99002a000c1e180b900ae007411880ff0036053a00ec0150012000c00e801b029d00760048a9b0dda2a64397817300ae000c05c83c3002e005400587d313ee089453180ff0202135404e8b1f0eba1fac144860b048a006200dc0150012000c0058a9b0dda2a643e989f70a321fac144860b048a2a9427d80b0803313ec066401780122a6c3768a99005e000c11280170172042c2cb817317e1005e0048003119e05cc5f840159536001c3768a98802713bc3e340018fd60a24000825d063a2b2c30b811103fd00463af875d0d92185c58f87ca801300142ad8844800f0024003400d84960c1a005c519010100260068a9a800b001414e8002800f2a6c00380030ab6001454c815d07fe10040028003052a01ea003c0050006156c54f87191515000e00180050525000e00280091536001c03b82d10022002c00f80230e1e015c1e18003002605240b6800f046e250407480f1139a)) (q (ReplayFast.packedGroup 2 0x6002855b077e17f415682af0cbe00540048003044a2a6c28c822b0dda2a6400b80190776000405c8057032a002c11880ff003605b405e800f0192031c14686e500262a4c3bf826106a6155c1b0400b80122a6c3768a990006000405c8195002a002c3e989f7005e050c112872f0efa05cc00680090006) (ReplayFast.packedGroup 1 0x1000e2a64001800905420012004c00312c1001e54d86ec800b001c3e984d91035))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40008800400200000800800200000000008002008a480000460200080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40008800400200000800800200000000008002008a480000460200080000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40008800400200000800800200000000008002008a480000460200080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 45, 53, 54, 58, 79, 82, 85, 87, 91, 101, 115, 157, 171, 183, 205, 218, 231, 235, 250] 0x40008800400200000800800200000000008002008a480000460200080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
  · change Q7.OrbitH7.ext p d 27 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j7.mp hpred)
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
  · change Q7.OrbitH7.ext p d 39 ≠ false
    have hv : Q7.OrbitH7.ext p d 39 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j16.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j11.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 57 ≠ false
    have hv : Q7.OrbitH7.ext p d 57 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j19.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 85 ≠ false
    have hv : Q7.OrbitH7.ext p d 85 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 20) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j17.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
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
    exact (j12.mp hpred)

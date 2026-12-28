import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x17e2ec5789f)) (.fork (leaf 0xba16c2681d) (leaf 0x120890))) (.fork (.fork (leaf 0x720d412815) (leaf 0x1de3b4758e3)) (.fork (leaf 0x19e2444788b) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1e234466851)) (.fork (leaf 0xfa1b43282d) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x12620c09803)) (.fork (leaf 0x1de2bc5382f) (leaf 0x14d86a))))) (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1a2334658c5)) (.fork (leaf 0xde1a433847) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x10f19b) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x1b235464859)) (.fork (leaf 0x1ea1d432855) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x17e2ec5b8b3)) (leaf 0x1ee2e45b8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1ae33c648c7)) (.fork (leaf 0xe619431823) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1e23bc678af)) (.fork (leaf 0x1aa25449815) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1ea35462895)) (.fork (leaf 0xf61dc39833) (leaf 0x10de14426))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0xda19426845)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x19e32c4784f)) (.fork (leaf 0xde1b43584b) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xce12423843) (leaf 0x110a1f)) (.fork (leaf 0x16e2bc538a3) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x116a2b)) (.fork (leaf 0x2022043f841) (leaf 0x128649276))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xb956b236)) (leaf 0x1722d454839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 102 [101, 104, 98] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(bitC h 12 1 1 (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 91 [92, 89, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 106 [98, 122, 74] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 53 [54, 55, 37] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 2 5 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1c631461883)) (.fork (leaf 0xfe17c2781f) (leaf 0xd159b244))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1e23b4758cd)) (.fork (leaf 0x14224447889) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1e635c69893)) (.fork (leaf 0xde19c2782f) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x7a0d416825)) (.fork (leaf 0x1822c4578a9) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xd219c32829) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x15a2a4528a3) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1c23746a8cd)) (.fork (leaf 0xfa1ec3986b) (leaf 0x1398c2))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xb155b2b4)) (leaf 0x3d85f0b816e2c84b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x19e3346588b)) (.fork (leaf 0x1ca1d434865) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x2023c4748b1)) (.fork (leaf 0x1722644b889) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ee35c698c7)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x2023e440879)) (.fork (leaf 0x1e62ec59893) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1c2344678cd)) (.fork (leaf 0xf61ac2582b) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xd214424809) (leaf 0x85)) (.fork (leaf 0x1da2f45688d) (leaf 0x160eba572)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1ea39471865)) (.fork (leaf 0x13623445883) (leaf 0x13065927a))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0x11e88c)) (leaf 0x17a2ec5a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(prev h 0 3 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 86 [94, 70, 118] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x2023045f8b1)) (.fork (leaf 0xfa1742681d) (leaf 0xcd593242))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x19e2bc4780f) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xfe1bc35867) (leaf 0x1318b2))) (.fork (.fork (leaf 0x19a13425845) (leaf 0xba1340e80d)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1da3746684d)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1be27c4781f) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1b632c4d85b)) (.fork (leaf 0x1ee1dc39867) (leaf 0x138840))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1b235c6a8d3)) (leaf 0x1ee2dc59837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1a232462889)) (.fork (leaf 0xe61ac31823) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1131ef)) (.fork (leaf 0x1ae27c4c897) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1e61ec39853) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xf61cc2d853)) (.fork (leaf 0x1e62d459893) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1de33c4784f)) (.fork (leaf 0x1d61bc35863) (leaf 0x12e82c))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x2023fc70881)) (.fork (leaf 0x1722c454889) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1e6394718c3)) (.fork (leaf 0x18628c41803) (leaf 0x12c651278))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x11d80a)) (leaf 0x3e85e0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 91 [89, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(bitC h 54 1 3 (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ca334628c3)) (.fork (leaf 0xd619c32863) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1da3ac6686d)) (.fork (leaf 0x340580a012223846010) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1ba3646a855)) (.fork (leaf 0xee1d439853) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1622b41882d)) (.fork (leaf 0x1822c4568a9) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1de3446788f)) (.fork (leaf 0x1d21a433849) (leaf 0xf15db256))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1021f43d86d) (leaf 0x124e42274))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xb5563234)) (leaf 0x1822e45b8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1b633c658c3)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1ee3cc59873)) (.fork (leaf 0x17627c4d893) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xfa1d439835) (leaf 0x115623444))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x1be35c4f897)) (.fork (leaf 0x17a2d452895) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1e234467851)) (.fork (leaf 0xda1ac3284d) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xd613425843) (leaf 0x79072)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x720d419815) (leaf 0x1ea39462865)) (.fork (leaf 0x19a2b44888d) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x11f88e)) (leaf 0x1121bd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 57 [58, 59, 41] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 1 4 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 90 [94, 82, 74] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(filled h 56 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 10] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(pinD h 6 1 (by decide))⟩,(bitC h 29 1 2 (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0xc21742a81d) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1de3ac718cb)) (.fork (leaf 0x15e27c4788b) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xe21bc3584f) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1322240c809)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1a23346288d)) (.fork (leaf 0xee1bc33847) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x13e26c4b81f) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1ba36c4d85b)) (.fork (leaf 0xf21dc33837) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x2a0340380600a213024010) (leaf 0x1be35c678c7)) (leaf 0x1722dc53897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10210d) (leaf 0x19231c62889)) (.fork (leaf 0xe619c31843) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1fe3bc678af)) (.fork (leaf 0x115195) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1e61dc39833) (leaf 0x1348b8))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xbe16c2784b)) (.fork (leaf 0x1762d4598a3) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x19e31c4784f)) (.fork (leaf 0xf61b43582b) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x18e19c23843) (leaf 0x2023fc778df)) (.fork (leaf 0x1722a453889) (leaf 0x15ceb2294)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x14622c41803) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xba16c2984b) (leaf 0xbc5712e0)) (leaf 0x17e2f45d89b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 51 [55, 59, 35] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(low h 40 [38, 36, 48, 56, 8, 104] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 0 (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 51, 99] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(prev h 3 4 (by decide))⟩,(up h 93 [94, 95, 77] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1c632c61883)) (.fork (leaf 0x1021842f821) (leaf 0x123816))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1da3ac728ad)) (.fork (leaf 0x16224446889) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1ba35469855)) (.fork (leaf 0x108a0f) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0xde19c17827)) (.fork (leaf 0x1822c457831) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1a233c6384f)) (.fork (leaf 0x1d21c434867) (leaf 0x12b826))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1c237c6d8cf)) (.fork (leaf 0xfe1ec3985b) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xb355f2bc)) (leaf 0x1722dc5a8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1d636c668cb)) (.fork (leaf 0xda19422825) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1b22644a889) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0xf21d439865) (leaf 0x114621440))) (.fork (.fork (leaf 0xc214427849) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x17a2e45a835) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x1c2344678c9)) (.fork (leaf 0xe21b435865) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x5702e)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1ea3a472865)) (.fork (leaf 0x15a2444688b) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xc3d802fe)) (leaf 0x17a2ec5683d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(prev h 0 7 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 90 [92, 94, 26] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(filled h 22 (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(prev h 5 5 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x104a07) (leaf 0x2023045c8b1)) (.fork (leaf 0xfe17c2d84f) (leaf 0xcf597242))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x10d18f) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1b635c698c3)) (.fork (leaf 0xfe1bc3584f) (leaf 0x106605262))) (.fork (.fork (leaf 0xba14426845) (leaf 0xba1540e815)) (.fork (leaf 0x1822c4578ad) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x12a824))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x14227c48821) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1021e43b859) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1ee3cc6b8d3)) (leaf 0x17e2dc4b837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xda1a432825) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x2023c4778e9)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1be3646b897)) (.fork (leaf 0x1e61cc29833) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xde1ac33863)) (.fork (leaf 0x1762dc59833) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1d61bc3582b) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xa212422809) (leaf 0x2023e460881)) (.fork (leaf 0x17a2c45688d) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1e63ac71863)) (.fork (leaf 0x15226444809) (leaf 0x13d84a))) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0xc05792f0)) (leaf 0x2f85e0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 1 (by decide)),(up h 96 [92, 88, 128] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(prev h 4 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1ca354648c5)) (.fork (leaf 0xe61ac32863) (leaf 0x124898))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1da394668ad)) (.fork (leaf 0x1a626c49883) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1ea3646a895)) (.fork (leaf 0x1e61ec3a873) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xa213c25847) (leaf 0xee1cc1b833)) (.fork (leaf 0x1822c456831) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x19e32c6384f)) (.fork (leaf 0xf21a432849) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x102145) (leaf 0x112a23)) (.fork (leaf 0x1111a5) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1021fc3d85f) (leaf 0x126645274))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x11b806)) (leaf 0x1722dc54839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1d633c6588b)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x128820))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x14b68f28a)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1c23646b859)) (.fork (leaf 0xea1cc2a835) (leaf 0x11762726c))) (.fork (.fork (leaf 0xc214426849) (leaf 0x1da394568a5)) (.fork (leaf 0x16a2944a835) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1a233464851)) (.fork (leaf 0xda1ac2682d) (leaf 0x130830))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x640a813024043084)) (.fork (leaf 0x1de2c45782f) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1f23a4728c9)) (.fork (leaf 0x10e18d) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xc758730c)) (leaf 0x1822fc5d8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 35] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(conC h 8 (by decide))⟩,⟨(bitC h 17 1 2 (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 90 [82, 74, 26] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(prev h 6 5 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x17e2ec5783f)) (.fork (leaf 0xfa1742d81d) (leaf 0xca58d240))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1da3ac7186b)) (.fork (leaf 0x19e27c4888f) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1da1b43284d) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x18620c21803)) (.fork (leaf 0x1de2fc5782f) (leaf 0x1686c9590))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1ba3346584d)) (.fork (leaf 0xee1a433847) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1f23d4798d5)) (.fork (leaf 0x14227c4d81f) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1b23544c859)) (.fork (leaf 0xf21dc39867) (leaf 0x1378be))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x1ba354668c5)) (leaf 0x17e2e45b897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1ae31c61847)) (.fork (leaf 0xd619c31843) (leaf 0x12581a))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1aa2d44a815) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ea3544a855)) (.fork (leaf 0xee1cc29833) (leaf 0x10e615428))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0xde19c27847)) (.fork (leaf 0x16e2d459893) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1de33c6388f)) (.fork (leaf 0x1d61bc3686b) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x2023f46e8bd)) (.fork (leaf 0x15229c52889) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x2023846e8a1)) (.fork (leaf 0x20220430841) (leaf 0x12964b276))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0xba56d236)) (leaf 0x3703e0600b91682a04c038))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 79 [80, 77, 15] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(inc h 2 7 (by decide))⟩,(low h 92 [90, 96, 84, 76, 124, 28] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1c631c61883)) (.fork (leaf 0x1021842f859) (leaf 0xd259d338))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1a224447889) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1e636c698c3)) (.fork (leaf 0x1de1bc3382f) (leaf 0x10960b414))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x15a29416825)) (.fork (leaf 0x1622bc54831) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0x104117) (leaf 0x1a233c6588f)) (.fork (leaf 0xe21a433849) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xca12422843) (leaf 0x3e83f07c0f51e43905a074)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1ba3546685d)) (.fork (leaf 0xfa1ec3585b) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x101153) (leaf 0xb255d2b8)) (leaf 0x2f85c0b71642984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x1b6334658c3)) (.fork (leaf 0x1ca1a432845) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x1422644a889) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x2023fc4087f)) (.fork (leaf 0x17a2e45a895) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1a233c66891)) (.fork (leaf 0x1d61ac2582b) (leaf 0x12f82e))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x87)) (.fork (leaf 0x1da2f45682d) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1ca38c52865)) (.fork (leaf 0x19626c45883) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xc357f23c)) (leaf 0x17a2ec5a83d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 1 (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(low h 122 [121, 124, 126, 114, 90, 58] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(bitC h 40 0 0 (by decide)),(prev h 0 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 5 4 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x2023045e8b1)) (.fork (leaf 0xc217c2d81f) (leaf 0xce595242))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1e6354698c3)) (.fork (leaf 0xde1ac3382f) (leaf 0x105e04262))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0xbe13c0f80f)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xeadce252))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1f23d4728d5)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1ee1dc33837) (leaf 0x11de34270))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1ea3cc6a8d3)) (leaf 0x1ee2fc5b8a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1b234464889)) (.fork (leaf 0xea1b434865) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1161ef)) (.fork (leaf 0x16e27c4b893) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1be3646b8c7)) (.fork (leaf 0x1e61cc31853) (leaf 0x11161b268))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xd219c32863)) (.fork (leaf 0x1762dc59893) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x1d61ec3786b) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xb212423809) (leaf 0x2023f478881)) (.fork (leaf 0x1d22e454889) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1e63ac718c3)) (.fork (leaf 0x15224444809) (leaf 0x12d653278))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0xbf57723a)) (leaf 0x3e85f0bc1762c84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(bitC h 54 1 4 (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(inc h 4 3 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1aa334648c5)) (.fork (leaf 0xce19431843) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1e23b4668ad)) (.fork (leaf 0x13625449883) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1b235462895)) (.fork (leaf 0x1e61dc3a873) (leaf 0x10c611266))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x720dc1a833)) (.fork (leaf 0x1622b454831) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1a233c4784f)) (.fork (leaf 0xe21a432849) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x16a2b452825) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x125643484))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xb6565234)) (leaf 0x1822e45b839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1d636c678cb)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1e638c59873)) (.fork (leaf 0x17627c4d88b) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1b235c6a899)) (.fork (leaf 0xea1cc32835) (leaf 0x1368bc))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x17a2d44a835) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1c2344668c9)) (.fork (leaf 0xfa1b43584d) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x610a212422843084)) (.fork (leaf 0x1de2c45788f) (leaf 0x1646c1580)))) (.fork (.fork (.fork (leaf 0x7a0d419825) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x13466127c))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xc6d8623e)) (leaf 0x1171bd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(inc h 1 6 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 90 [94, 74, 26] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(prev h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 18] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 6 4 (by decide))⟩,(bitC h 29 1 5 (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1fe2fc5789f)) (.fork (leaf 0xba1542681d) (leaf 0x121812))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1de3ac6586b)) (.fork (leaf 0x19e2bc4788b) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1ae35469853)) (.fork (leaf 0xe21bc3384f) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xda1442684b) (leaf 0x19222424809)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1da3346284d)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x1298a2))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1be27c4d81f) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1be36c4d85b)) (.fork (leaf 0xfe1dc39837) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x106151) (leaf 0x1da3ac668cb)) (leaf 0x16e2cc53897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1b232463889)) (.fork (leaf 0x1c61cc33863) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x3dc3f8780ef1cc3385706e)) (.fork (leaf 0x1ae2644b893) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1e61ec39863) (leaf 0x110619268))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0x1a233c2884f)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1de37c6784f)) (.fork (leaf 0x1d61b43584b) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1622a452889) (leaf 0x15d6b3564)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1d6394718c3)) (.fork (leaf 0x14624c41803) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0xbd5732e4)) (leaf 0x17e2ec5989b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 54] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(bitC h 39 0 2 (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(prev h 3 6 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1021842c851) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x16228448889) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x620bc1682b)) (.fork (leaf 0x1622bc48831) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1be3446788f)) (.fork (leaf 0xf21a433829) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x16a2b4548a5) (leaf 0x155ea4290)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1c237c6b89f)) (.fork (leaf 0xf61cc3585b) (leaf 0x13a844))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xb4561234)) (leaf 0x1f22e45b8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1d63346588b)) (.fork (leaf 0x1ca1b432825) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1b22e44c889) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0xfa1d439865) (leaf 0x114e22442))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1de33c5788f)) (.fork (leaf 0x1722d44a835) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1a233c64851)) (.fork (leaf 0xe21b43582d) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x6604c)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1ea3b472865)) (.fork (leaf 0x19a2b44688b) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xc4d82302)) (leaf 0x3783f0600bd1682b04e03c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(inc h 1 2 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 90 [92, 74, 26] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(filled h 37 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(prev h 5 7 (by decide))⟩,(low h 94 [96, 90, 86, 78, 126, 30] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xfe17c2d81f) (leaf 0x122894))) (.fork (.fork (leaf 0x720dc19827) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x11518f) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1b635c69893)) (.fork (leaf 0xfe1bc3384f) (leaf 0x107607262))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x13e25c0f817)) (.fork (leaf 0x1e22c4578ad) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xf21a433865) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1c62cc51883) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1021e42c839) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x1ea3cc728e3)) (leaf 0x3d85f0b816e2984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1b633c668cb)) (.fork (leaf 0xea1a432845) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x2023c4778b1)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1b235c63897)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x13583a))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xf61cc35863)) (.fork (leaf 0x1e62dc59893) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1d61ac3184b) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xd212422809) (leaf 0x20238460881)) (.fork (leaf 0x1622b44682d) (leaf 0x1606b9296)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1d239471865)) (.fork (leaf 0x1922a444809) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0xc157b2f4)) (leaf 0x1822f45d8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 19] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(inc h 50 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(prev h 4 7 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1aa33462845)) (.fork (leaf 0xd619431823) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1aa2644a893) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1ea3746a855)) (.fork (leaf 0x1e61d439853) (leaf 0x10d613424))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x20230440841)) (.fork (leaf 0x1622b448831) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1be33c6584f)) (.fork (leaf 0x1d21a432849) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x107145) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x16e2a4538a3) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1be35c6785f)) (.fork (leaf 0x1021fc3b83f) (leaf 0x13b846))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xb8569236)) (leaf 0x1722dc4c839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1d636c658c3)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0x1c23646a899)) (.fork (leaf 0xfa1d432835) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1722dc5a8b3)) (leaf 0x3d05e0b816a2c852094)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1c234466851)) (.fork (leaf 0xe21b43282d) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x17e2bc5382f) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1d239464869)) (.fork (leaf 0x13e2444788b) (leaf 0x13f84e))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xc8589310)) (leaf 0x17e2ec5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 2 3 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(prev h 6 7 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0x1ba1742d84d) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x1de3b47586b)) (.fork (leaf 0x15e27c4888f) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1a233448851)) (.fork (leaf 0xda1942682d) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x14620c11803)) (.fork (leaf 0x17e2bc4782f) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x19a32c6284d)) (.fork (leaf 0xde1a433827) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1f23d4798e5)) (.fork (leaf 0x11419b) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x1f23646a899)) (.fork (leaf 0x1ea1d432835) (leaf 0x13783e))) (.fork (.fork (leaf 0xe214426811) (leaf 0x1ee3cc5b8b3)) (leaf 0x17e2e45b8a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1ae33c638c3)) (.fork (leaf 0xe61ac33863) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1aa2d44c895) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1ea35462855)) (.fork (leaf 0x1e61ec3b873) (leaf 0x10e615266))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0xea1942a845)) (.fork (leaf 0x16e2d4598a3) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1be33c6384f)) (.fork (leaf 0xde1b43582b) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x2023f47a8bd)) (.fork (leaf 0x16e2bc53827) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x2023846e8d1)) (.fork (leaf 0x20220438841) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0xb9d6c236)) (leaf 0x1722d44c839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 46 [45, 38, 110] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 90] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(bitC h 12 1 3 (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 53 [54, 55, 21] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 126 [128, 122, 94] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(inc h 2 6 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x19631c61883)) (.fork (leaf 0x1be17c2781f) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1e23b4758ad)) (.fork (leaf 0x16224447889) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1e635c69853)) (.fork (leaf 0x1de1bc3384f) (leaf 0x10960b264))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0xda19416825)) (.fork (leaf 0x1e22c4578a9) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x1a233c658c7)) (.fork (leaf 0x1d21a433865) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1ea3545a875)) (.fork (leaf 0x16a2a4528a3) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xfa1ec3985b) (leaf 0x12163b272))) (.fork (.fork (leaf 0x2a4348390560a814c21012) (leaf 0xb1d5c2b6)) (leaf 0x3d85f0b816e2c853036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x19e3346584b)) (.fork (leaf 0xd219422825) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1b22644b889) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x2023f44087d)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1e2344678cd)) (.fork (leaf 0x1d61ec3582b) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xd216424809) (leaf 0x7)) (.fork (leaf 0x17a2b44682d) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1ca38c62865)) (.fork (leaf 0x13623c45883) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0xc2d7e23c)) (leaf 0x1fa2f45d8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(up h 103 [104, 101, 99] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 33, 57, 9, 105] (by decide)),(prev h 0 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(inc h 5 3 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x2023045e8b9)) (.fork (leaf 0xc217c2d84f) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1b635469893)) (.fork (leaf 0xde1ac3384f) (leaf 0x105603262))) (.fork (.fork (leaf 0xda1342580d) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1ba3344684d)) (.fork (leaf 0x398370680ce18823026) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x14f69752c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xfe1dc33837) (leaf 0x1388c0))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1ba36c6a8d3)) (leaf 0x17e2dc53897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1b232462889)) (.fork (leaf 0x1ca19431825) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x114a27)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1e61ec39833) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x20238440861)) (.fork (leaf 0x1762dc598a3) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xf61bc3584b) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xa212423809) (leaf 0x2023fc60881)) (.fork (leaf 0x1d22c454889) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1e6394718a3)) (.fork (leaf 0x13224444809) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0x11d88a)) (leaf 0x3e85f0bc1762a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 96 [94, 92, 128] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 6] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1ca354628c3)) (.fork (leaf 0xe619c32863) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xee0dc19817) (leaf 0x1da3ac5686d)) (.fork (leaf 0x12e25449883) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1ea3646a8c5)) (.fork (leaf 0xee1d439833) (leaf 0x133836))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1622bc1882f)) (.fork (leaf 0x1e22c4568a9) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1de3446784f)) (.fork (leaf 0x1d21a433829) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1021f43685d) (leaf 0x125643274))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xb5d64234)) (leaf 0x1822e45b899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1d633c658c3)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1e638c69873)) (.fork (leaf 0x1b627c4d893) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1f23646b8d5)) (.fork (leaf 0xea1cc32855) (leaf 0x13683c))) (.fork (.fork (leaf 0xe214427811) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1ea2f45a8a5) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1a233c48851)) (.fork (leaf 0xda1ac3282d) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x2102202402803004)) (.fork (leaf 0x1de2c4578a7) (leaf 0x1646c1298)))) (.fork (.fork (.fork (leaf 0x16a0e41a833) (leaf 0x1ea39452865)) (.fork (leaf 0x19a2b44680d) (leaf 0x133e604be))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xc658523e)) (leaf 0x1161bd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 59] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 57 [58, 59, 25] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(inc h 1 5 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 90 [94, 82, 122] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 90] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 6 3 (by decide))⟩,(bitC h 29 1 4 (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0xc21742681d) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1de3ac7186b)) (.fork (leaf 0x19e27c4788b) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ae35469893)) (.fork (leaf 0xe21bc3582f) (leaf 0x103e00260))) (.fork (.fork (leaf 0xa213425845) (leaf 0x15222414809)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1ba3446684d)) (.fork (leaf 0xee1bc33827) (leaf 0x129822))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x13e26c4781f) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1be36c6585b)) (.fork (leaf 0xfe1dc39867) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x2a0340380600a213826048) (leaf 0x1a233c668cb)) (leaf 0x1ee2e45b8a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1a232463889)) (.fork (leaf 0xe619c31823) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1de33c5786f)) (.fork (leaf 0x13e2644b893) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xf61cc31833) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1762d459893) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1de37c6788f)) (.fork (leaf 0x1d61ec3686b) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x2023fc778bf)) (.fork (leaf 0x1d22a453889) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1e63ac728e3)) (.fork (leaf 0x18622c41803) (leaf 0x13c848))) (.fork (.fork (leaf 0xf61742d853) (leaf 0xbcd722e2)) (leaf 0x17a2ec5989b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 51 [55, 59, 19] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(low h 40 [39, 38, 36, 48, 56, 104] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(prev h 3 5 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1c634c61883)) (.fork (leaf 0x1021842e851) (leaf 0x123896))) (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1a224446889) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1aa34c62855)) (.fork (leaf 0x1021c437851) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xee19c1b827)) (.fork (leaf 0x1e22c457891) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1de37c688cf)) (.fork (leaf 0xf21a433849) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1c237c6b8cf)) (.fork (leaf 0xfe1ec3585b) (leaf 0x12363f272))) (.fork (.fork (leaf 0xea15429815) (leaf 0x11a804)) (leaf 0x1722dc5a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1b63346588b)) (.fork (leaf 0x1ca1b432845) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1b22844c889) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0xf21d439835) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xe214427849) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1722d452835) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1e2344678c9)) (.fork (leaf 0xe21b43584d) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x5d03a)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x19a2444688b) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xc4581300)) (leaf 0x1fa2f45a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 19] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 90 [92, 82, 26] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(filled h 28 (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(prev h 5 6 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x202304588a1)) (.fork (leaf 0xbe16c2781f) (leaf 0x122814))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x11018f) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xde1ac2782f) (leaf 0x106e06262))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1622bc56891) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xe21a433865) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1c629c51883) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1021e43b839) (leaf 0x11f637270))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1da3ac728e3)) (leaf 0x3d85f0b71642984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e07c0780b) (leaf 0x19e334658c3)) (.fork (leaf 0x1ca1b434865) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x2023c4778d1)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xee1cc33863)) (.fork (leaf 0x1e62dc598a3) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1d61ec35863) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xb212422809) (leaf 0x2023c460881)) (.fork (leaf 0x1da2f4588ad) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1da3a4728e3)) (.fork (leaf 0x19226444809) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0xc0d7a2f2)) (leaf 0x3e85f0bc1762c85509a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 71] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(prev h 4 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1ca354668c5)) (.fork (leaf 0xd619431843) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1ea3646a855)) (.fork (leaf 0xea1cc29833) (leaf 0x10d613266))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x1722dc1c837)) (.fork (leaf 0x1e22c456891) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1be33c6588f)) (.fork (leaf 0xf21a432829) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x103145) (leaf 0x2023e47a8b9)) (.fork (leaf 0x15e2a4538a3) (leaf 0x1596ab292)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1be35c6789f)) (.fork (leaf 0x1021fc3b85f) (leaf 0x126e46274))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xb7d68236)) (leaf 0x1f22e45b899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1d633c6584b)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x1288a0))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1b62ec4d893) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1f23646b859)) (.fork (leaf 0xf21d432835) (leaf 0x11762744c))) (.fork (.fork (leaf 0xe214426849) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1ea2d452835) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1c234466891)) (.fork (leaf 0xe21b43284d) (leaf 0x1308b0))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1de2fc578a7) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1f23a4728a9)) (.fork (leaf 0x10f18d) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xc7d8830e)) (leaf 0x17e2ec5b8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 2 2 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 90 [82, 122, 26] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 87 [83, 95, 119] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(prev h 6 6 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x17e2dc5789f)) (.fork (leaf 0x1ba1742d81d) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1da3ac6586b)) (.fork (leaf 0x19e2bc4888f) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1ae354698c3)) (.fork (leaf 0xe21bc35867) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x12222408809)) (.fork (leaf 0x1de2bc4782f) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1da344668c5)) (.fork (leaf 0xee1a433827) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1f23d4798b5)) (.fork (leaf 0x13e26c4b88f) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1be3746d85b)) (.fork (leaf 0xf21dc39837) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x1ea3946a8c5)) (leaf 0x1ee2fc5c8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003405004) (leaf 0x1ae33c63847)) (.fork (leaf 0xd619c31823) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1de3ac678af)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1e61dc39853) (leaf 0x134838))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0xa213c2684b)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1de33c6384f)) (.fork (leaf 0x1d61b435863) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1622a453889) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x2023846c8d1)) (.fork (leaf 0x12622c41803) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0xbbd702de)) (leaf 0x1101b9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 22, 38, 70] (by decide)),(up h 99 [103, 107, 35] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(prev h 3 3 (by decide))⟩,(bitC h 27 1 1 (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1a632c61883)) (.fork (leaf 0x1021842f851) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1da3ac728cd)) (.fork (leaf 0x14224446889) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1e636c69893)) (.fork (leaf 0xfe1bc2782f) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0xea1941a825)) (.fork (leaf 0x1822c457891) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x1de344678c7)) (.fork (leaf 0xe21a433829) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1181f5)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xfe1ec3986b) (leaf 0x12263d272))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0xb2d5e2ba)) (leaf 0x1822e45b8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x1d6334658c3)) (.fork (leaf 0x1ca1a432825) (leaf 0x12789e))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1ee3d479873)) (.fork (leaf 0x1722644a889) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1da3345688d)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1a233c66851)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x5602c)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1da3a4728a5)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x13e84c))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xc357f2fc)) (leaf 0x1fa2f45d8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(bitC h 57 1 5 (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(prev h 0 6 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(filled h 21 (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(prev h 5 4 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x2023045e8a1)) (.fork (leaf 0xc217c2781f) (leaf 0xced96242))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1e635469893)) (.fork (leaf 0x1de1bc35867) (leaf 0x105e04406))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x7a0d40e815)) (.fork (leaf 0x1622bc568a9) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x1f23d4728b5)) (.fork (leaf 0x14227c4c821) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1c23746d8cd)) (.fork (leaf 0x106a0b) (leaf 0x11e635270))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x1be36c6b8d3)) (leaf 0x17e2dc53837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1d234464889)) (.fork (leaf 0xda1a432845) (leaf 0x12689c))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x2023c4778ed)) (.fork (leaf 0x1ae27c4b893) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1e61cc31833) (leaf 0x11161b434))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xea1cc32863)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1d61bc3584b) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xd212423809) (leaf 0x2023e470881)) (.fork (leaf 0x17a2c4568a5) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1e63ac718a3)) (.fork (leaf 0x19224444809) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0xbfd782ee)) (leaf 0x3e85f0bc1762c85503a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 96 [94, 80, 128] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(prev h 4 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1ca334648c5)) (.fork (leaf 0xce19431823) (leaf 0x124818))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x13625c49883) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1b235462855)) (.fork (leaf 0xf61d439833) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xea1cc1a833)) (.fork (leaf 0x1822c456891) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x19e32c6388f)) (.fork (leaf 0xe21a432829) (leaf 0x12c828))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x1ee35c5b877)) (.fork (leaf 0x3483905a0ac15029442024) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1be36c6789f)) (.fork (leaf 0x1021fc3d86f) (leaf 0x125e44274))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xb6d66234)) (leaf 0x1f22e45b8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1b633c6588b)) (.fork (leaf 0x390360680ca18822024) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1b627c4d88b) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1b235c6a859)) (.fork (leaf 0x1ea1d439865) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1ea2f45a835) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1e2344668c9)) (.fork (leaf 0xfa1b43582d) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x2402803004003004)) (.fork (leaf 0x1622bc4782f) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1e23a4728a9)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xc758723e)) (leaf 0x1822fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(low h 82 [84, 86, 90, 66, 114, 18] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 1 7 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 90 [94, 122, 26] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 6 5 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x118a2f)) (.fork (leaf 0xfa1742a81d) (leaf 0x121892))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1d638c6586b)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1b6354698c3)) (.fork (leaf 0xe21bc3382f) (leaf 0x131832))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x7a0b40e80d)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x19a3144684d)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x17e27c4b81f) (leaf 0x14ee9628c)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1b634c4d85b)) (.fork (leaf 0xee1cc33837) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x107151) (leaf 0x1de3ac678cb)) (leaf 0x1ee2dc598a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1d232463889)) (.fork (leaf 0xe61ac31843) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1101ef)) (.fork (leaf 0x16e27c4c897) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xf61cc29833) (leaf 0x110619430))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xba16c2a853)) (.fork (leaf 0x1e62d4598a3) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1be33c4784f)) (.fork (leaf 0x1d61b43582b) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x101147) (leaf 0x2023fc78881)) (.fork (leaf 0x1722a452889) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1d6394718a3)) (.fork (leaf 0x18624c41803) (leaf 0x12be50278))) (.fork (.fork (leaf 0xf61742d84b) (leaf 0xbdd742e6)) (leaf 0x3e85f0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(bitC h 39 0 3 (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 91 [89, 83, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(bitC h 54 1 1 (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 61] (by decide)),(prev h 3 7 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1aa334628c3)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1a22c448889) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1ba3646a895)) (.fork (leaf 0xf61dc3a873) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xde1ac1782b)) (.fork (leaf 0x1e22c457831) (leaf 0x1518f2))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1be3446784f)) (.fork (leaf 0x1d21e434867) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x102a03) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0xb4d62234)) (leaf 0x1722dc5a839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1d63346584b)) (.fork (leaf 0x1ca19422825) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1ee3cc71873)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1c23646b8d5)) (.fork (leaf 0xfa1d439855) (leaf 0x11562326a))) (.fork (.fork (leaf 0xc214427811) (leaf 0x1ea3545a895)) (.fork (leaf 0x1ea2e45a835) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1c234467851)) (.fork (leaf 0xfa1b435865) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xb613425843) (leaf 0x6704e)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0x1da39462865)) (.fork (leaf 0x19a2344580d) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x11f80e)) (leaf 0x10f1bd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(inc h 1 3 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 101 [102, 117, 37] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 90 [92, 122, 26] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(filled h 38 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 70 [69, 102, 6] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(pinD h 6 0 (by decide))⟩,(bitC h 29 1 1 (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x18e31461883)) (.fork (leaf 0x1be17c2d81f) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1e23b4758e5)) (.fork (leaf 0x12223c46889) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1e635c698c3)) (.fork (leaf 0xfe1bc3382f) (leaf 0x1328b4))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x14227c1081f)) (.fork (leaf 0x1622bc56831) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xd219c32849) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x15269d28e)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x139842))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xb0d5a2b2)) (leaf 0x3d85c0b71642984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1d633c668cb)) (.fork (leaf 0xea1a432825) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x2023c4768d1)) (.fork (leaf 0x13225c4a889) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x1358ba))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x2023c440871)) (.fork (leaf 0x1e62ec598a3) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1a233c668c9)) (.fork (leaf 0x1d61ac3182b) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xb214424809) (leaf 0x5)) (.fork (leaf 0x17a2b45288d) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1da39471865)) (.fork (leaf 0x11e23445883) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x11e80c)) (leaf 0x1822f45d8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 47 [45, 15, 111] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(prev h 0 2 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1ae324638c3)) (.fork (leaf 0xe619431843) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1e23bc758af)) (.fork (leaf 0x1aa2d44a893) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1ba3544a855)) (.fork (leaf 0x1e61d439833) (leaf 0x10de14266))) (.fork (.fork (leaf 0x19e14427847) (leaf 0xba15426845)) (.fork (leaf 0x1e22c456831) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1de33c6584f)) (.fork (leaf 0x1d21a432829) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x10ea1b)) (.fork (leaf 0x16e2bc548a7) (leaf 0x159eac556)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xb8d6a236)) (leaf 0x1f22e45b839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1d636c6588b)) (.fork (leaf 0xee1bc34867) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x3343684f09c1362484501a) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1c23646a859)) (.fork (leaf 0xea1942a835) (leaf 0x11862926c))) (.fork (.fork (leaf 0xc214426811) (leaf 0x17a2ec5a8b3)) (leaf 0x1722dc598a7)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1e234466891)) (.fork (leaf 0xfa1b43284d) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x11620c05803)) (.fork (leaf 0x15e29c4782f) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1d239454869)) (.fork (leaf 0x15e2444788b) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x120810)) (leaf 0x1fe2fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 2 4 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(low h 77 [78, 79, 73, 69, 109, 13] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 91 [92, 89, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2bc42c7836c871f291c50a43899dde128c778438791ba2db446d438595da225c5c5889487073d241578f4a86fb28bc42f8a1486bf1d843af8294847324841be40a582a608e41af4019803202921c0c1cd05290dfe360829486fb247c14a41b7836e2ba21bdc8e111c62bf21bcc84311a50dde23b8b4308f10db657881e506d90dd646a8b8b11a50dc63eb8aea86db15d42b14369945e0d9e523836590be28521b1c75715e10d86157859e86bf1d5c1aa435b8abe2bc2051c65d01450d6614c83411082236a1abc47308f6021424f829686ab2acc3cd435382a212321a8ca9114f10d2e0d88ae88683239446f8298867b2bb42f888e511350cee2c7855a866f269c4d88afc866725c41994335873a0e7c149424f849e2534199c97505310cc62c785910f410cbe07e80ff052d0cb65518a910ac50cae483890b0529093e4a4824f12990ca61ca839105250c9e1cd839905250c967b58f7a85cb0b946d5432385ca36a2190c2e51b4d0c7e1728da4863b0b946d142b5856a330a18dc2b519810c6615a8cbe862f0ad465e4315856a32ea165c2cb19690c4e1658cb286230b2c658430f859632ba186c2cb19590b4e1698c9686170b4c64a430385a6324a17cc2d319210bde1698c8e85c70b8c62042f585c630fa179c2e318790bc61718c3a85ab0b5461142db85b6304a177c2db18210b7616e8c0485a30b7460142c997ea0b241688be685db0b245f142eb95c21ada174cae10c8d0b3657182cc81472b8c05142e795d21c4c5b6871085cb367c0008da085bf1e9c3d487ab0f5a0a6447d88ff15f90b660d68ae885af27544eb829485a7322c14f8c8c859732a465581538d86054c57442c799322c9464d42b5996e0a9c65c400b988a002c17082e318ea0ad46198c4118a2002c63b8c5718c10ad66338c29163a30aa005c2e505ce0b8c62182e1186a0b7c61382db18320b6416382cb05a60b5c15a800b1ef23ddc5d4400b80162eda15ac2b517890b5e16b8bce85a70b4c5ee42cb85962fb2163c2c717f90b6616c8c0a85cf311462a42e598ae3192164c2c917a20a6c5e942c985922f52171cc37054630e2170c2d505be309216ac2e105c60b5416882c917ee2fe45f88be517ce2f845ea815917a50b8e16e8c0685c30b6c60a42df85be0b7416c8c0885bf0b6c60b42dd97fe000c60042db981a0a7460742d9858e0b545fd42c785960b1c5f542cb85a60b2c5ed42d385ae0b4c5e642d785ae0b647bb8f75174d0b660058bb485af0ad45e142d5858e0b445f442c785960b1c5ec42cb85a60b2c5e542d385a60b547ba8f7317490b560058bb285a70ad45e042d1858e0b245eb42c785960b1c5e442cb85960b447b98f7117450b460058bb085970ad45df42c9858e2f1c16482cb1ede3db45cf42cb80162eb2164c2b517750b1e16382c91ee23dbc5d042c980162eba163cbbd056b2b8c5dc400b95be2eaa004c00916ca002a159c00916c6002a157c00916c2002a156c00916be002a154c00916a6002a003c009167a002a002c005161a001a153c0051616001a151c0051612001a001c005160e001a000c001160a000a14fc0011606000a14ec0011602000a14dc00115fe000a14ccae515c22be214bcae315be2bda14acae115ca2bd2149cadf15c62bca148c00b15ba0022147c00b15b20022146c00b15a60022144cac300150a1e55d800a850b296c005428394b2002a139ca57001509ae42a8006849f214c003424d909e001a118c84b000d08be41380028453209400142279036002a112c81900150886409800a84171b5400342058da6001a101c6d1000d0806366800683ff1b2c00341f98d92001a0fac6c7000d07be34d800283bb19ac00341d98cd2001a0eac667000d074e332800683a3198400341cf8cbe001a0e6c6390005072631b8002835718d400141a98c66000a0c7c62f000d060e315800682cf189c00341658c4a001a0b1c623000d0586310800682bf187c003415d8bca000a0adc5e1000505662ef800282af001c2ee800482ab001c2ed80048283001c2eb80048277001c2ea80048257001c2e980048247000c2e880008243000c2e78000823f000c2e68000823b000c2e580008237000c2e480008233000c2e38000822f00242e2800a81f700242e1800a81db00242e0800a81d716f400440e98b760022072c5b1001103862ce800881bf166400440db8856002206cc42700110326212800881870b7400240c185b6001205fc2d9000902ee16b800481730b4400240b78522000205ac28f000102ce146800081630a0c00440af82ce0012056c165000902ae0b18004810b0584002408382be0012040c15d000901fe0ad800480f70564002407982ae001203bc155000901d6090800080e7047c000407181760012037c0b9000901b605b800480d702d4002406981660012033c0b100090196057800480c702b4002405b81560012024c0850001011e0418000808b01fc000404180f2001201fc077000900f60398004807301c4002403780de0012017c06d000900b60348004805700b4000402980560002013c029000100960028025000d008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x31a4192cc4718b106b65f081ac85eb2f7c0d642e3864a0b8c17a8f6085c70b8c7b44325864a139417a8f5e89cb0b8c7b343cf879e3c842728f16879f0f3c79544fb89f63c7c2728f1489f70f3c79444e189c23c742728f1289c30f3c7934323864613ac753432385523ad2190c32109d63a92190c2a91d650c7e18f84eb1d410c7e1548eae86330c6418f84df1b910c7e27a8dd6863313c46f24317862e0c6426f8dc6863313d46ea431789e2378a188c311062e137c6e2431789ea374a188c4f11bc10c3e187831109be370a188c4f51ba10c3e2788dde85cb0b9418785811b1d0c3e27c8d9c85f30c8c17c85811b190be627c8d9a85e30c8417885811b150bc627c8d9885df0c7c17785811b110bbe27c8d9685db0bb418c82dd19420c42176ccc519950b461688317061e0be464f42d1998a33220d6c2f1035a138417782d105da13ea300c9d30d561d3c2eb44d98f4e2bb43d587ad0f520a6426984d889ff15d42c184fe89330a740508498824b0a7c0ba814b024917fe14e863d0c75021e14e808d010d16fe51783648ac72bac4008550883f107c4c383ea8a5b0a7c21b812f0249143614e80a1010d0f5614f83d486ef12841bb400980122b32252c5ad14290dae28682ad094a0dac29645198a32002420c85ab0b7d05a615384a1028e06ec09a81688abf2bc42b18b510abd0efe1df80f6817b0a8c05e45fb8e1a2ba22fcc56315e1156e2ad8af08acb15945784007800e20722fbc70f15d117d63888ae88be7000441642af855e2af22f7c00510b116d615985b48bd31f5457545e78fa22baa2f2c2a30cdd0a8600082a08bc7227c57645e1913a2bb22efc29f0249177614e808680630a6c01841b383662ba22edc2a702d11766156852c835f06bc574407d800601f22ebc29f0d3d0a2e003828a8bab225457645d3912e2bb22e8c2b3158d173e44d8aec8b9b29f457845cb80122b322e4ca7715e1171e3eb8aea8b8b29fc57845c394f62bc22e0ca7915e115762ae8af08b7b0a7431d45bb8fa62baa255c7cf15d50c0e00485be85e712942558afa85bb0c0c16e8c8318f6041463c42dd85e6315c62d8c4505b90bf617e8305052516e6203899907d105165748145037606da2dbccf90e3e33ea21ec43d052516ce14d88610c1a179a2d8c103019d169e50c8b8d142113ee27d8bf287ff0ffc79f45a187fe3cf2179c2f318e113862708c1e835b06b4616459f907626944a4459d91322bb22cdc215164e08622ccc51d0a1a2bea2cac137015e085a2c8cd470f5e35222c6ce6112ee398a194c32907fa0fb22c3c72d03be0a6400282968b0336141408d828aef35546a38b3b1a9115be70988e71c29158640087ce8aa319e43e7454b82a2125229fc3350acd14ce51481f48a570d0426c8298836b06d4574452785021fec574852100be0b62291c14d0ff62ba228bca8b150e2bf2285ca4709122842282c97312de2bf2281c909121a0cee19d8af089ff242453d43978cb60d52170c51b02de139a16ac86d0bda225a140caeb0502201457442d3872e2bc2165c29b0bcd0b1e576885f144e227a15ac913121e0a52005c2c709fe0ad416582db194e0b4c0058c4505aa313462b8c5e8017315c1708c6118e6002c64444ff998a333a163cce319c213fc1638cd289ff0b6c651831306360c2e6628ccc85b70c2c27f82f318e60b6c1708c6289ff321c1798c6f18ce321463d8b1f18f10bce16d8c5718bd0b761648c4885b70b2416a8c4e85930bcc27f850305b60b7427d82c88a07138461044ff835a30ba27dcbef00c22fc227ccd91000e364a27acdcb000a3732278cdd915da218c6ed44eb9d36107c74e44e59e1e105c78843ff87fe3cec2bb8f3887ff0ffc57842f59eb60acc7ae42e39ec600247b242e185aa314c17181ad05c230ca16ac2f509ca138416a44e5835a30c2270cc1b0132307226fcdbd108e36fa26ec43106ad097e57481bf00a20d2a0d8cd4704be35220d6cc290cba30aa03ccae9035a01e40d844d9906a227a269c9a313422bf2268c57714ce1592264c7ab0f520d02126c8dd11ae0934302829883eb28645c78a12831f2ba438681f5031e0a62262c947172a253a0facae9082207d438644c395d2201c36084108983077c0c944bf95e229dc5ca8a7c897b158457844b5939a273c14a44af90be2bb2254c1e103c60a4a24cc1e3010d122e12281e102520862244c87310f20a52030c61100c22ba2242c4f3087611ca240c43508ea11be24f84a1052d11b6228844f0525118e27684f715f5117647c8903053110be4a68b87129d10b603d80af092510ae12382968853025c06644279302261414c4425853218f4199894e8847084c58b8216882f28c45764377826a0dda208c70915d11036250813508f1102e24b8b290921100e4988e38880301e414b43ff9e722a4c79d43fb90ce275450943f98f762bf21faccff1a29092e6a3824b1a910fce32787a087c320d414c439988660e621edc96d16e625aa1eccae9036e2ca41a543d58d521a7a1e7cf23055a3c920e9c1cf03a61a521e5c27901f10f0e14c883512a10f065558ab106f50efe58d80f2877b0fa45a783e4877738dc72443b9948e217c50a42a99d520aa475543b5948e28721d6cf4507590ec621c855c87070e0c7a743ad87063d321d5c43306d90e662b98564872f159459b855a86db) (ReplayFast.packedGroup 6 0x20dc2f1476b8ed6178a04ec58f0acd022604e80888fd713a457d4009955e00223f4c0970f591f967718ef68fb3054c3d147d79a8e1ee46a447d58e26102a1f9c34109920fca164cc570591119e233849485eb010c06641ad85ea010c0d647d39be2381a3e8c37b0df500e606880390199070e67c81c319f51f3614b86a70076065a3e5c8e50df11f2664d813d19311a8e16b86a28f8f12445a284948f8b3b3c77147bd8f7a0a623e1c09308dd0ade3478adf056d1f0620b87928f7f33e43968cfa8f77347c69347b795d21afc2fa82030f491ed657486bf0f46080c2fa47b1806a065a3d6c13904211e9e2ba85668f2f2394382478f93aa1e3a3cacd470f7a3522213ce61084e398a3c9c13908f107e63d081f90f35002652180088f2328bc50941d992a207644a4478f905e17ca3c6c52515d11e2e34781828f130c0417d82928f0f027c05e478591ae2e2446c46058c0a235a1dcca2f07711e0e67c872519f51e0602881ae8e2b3b6c1c486671dce3be438a477f85560a4a3bdce8b134a3a323b8cdad0d1e36ba389c49d0e251a8635085d68edf2acc32d839703f21e8239fc7a70e7d1dae5b385e08ec72bb441d82c68ec300ec14b46458c8a0332087cc7b18f2043c08a82968ebb175c14a46a3852a1a8c2eb473f8f5a2bf239dce591cdd022604485dc8e7339bc7414737828204ac0b2818e8e6b017436146eb8dd61cce19989688e630d0414c884111b91bae5b986530dd51c9e1fe83e68e4720dc2e7472194720cf238fced31dce3be238ec41b07c91c6678c85251e351c5633784eb0706189418583ad06351c4e24d8afa8e23210c41889cd0be51c3e3d582988e1b054c246470b87d62d241f347099a4e34ea37cc6f917121c22382caed0be21c12384c607148e2362382ca2f0df716745c285ce8df3181c52388d68def1eac3d046f595da0d0414c8837058d1bce2f682948ddf126c28784948ddb1eac32987a08dd70ccc14c884112d91ba62f582ca8dcf1afc3d487a28dcb082c0ff87a287872bb4513883b0307174c0c185e2849f093c199864307851b861998299106a253a36fc5790ab90b8627982e08a13142427346db85320ccc321894e8b3f2a842cf46d985960a5236bc1ed03d61a6236aca430b951b4e16582d6832f065c591819c8d270d043db86928da307a40f386988d9f05c4149423191a6235c118818e8d9b17b41654437886e10d414946cb806a10a2226c9d9089a2bc2364c12d0d8f05342ef46c5948e2842325c8310be517fe3f087da8a5714ac576443d8c9617fa21dc43b087910a613384288d8700d40b6803087330e6457846b983da07ac14946b795e215d40f3855c8d6b099c04680cc8297052c2ef46af8896112414946a983262cb40ca46a7837606fc14b469f945e07d234ecaf1151a272c2e0469b8ce216f234cc30706120a4a34bc9d113a60a52349c37b0f620d02348c8430be51a3e41e8aec8d0f26644a4468595d61f842e3468395d619f425546818dca171a33fc25d041d19de06a8b19019d19ce04a80d0863f3af4748831e8c93399c73d46219c7a395a30fce3d1ca1187670c8e2e8c3737b470144f99bda3822278c4f909e118666a68d628c2f35346b446158b2e34da309cd231a6d18466918d3c8b0f161c68a42f785ee33c22c0ccd719e113d617b8cea89bf335c675431d863a1884729431d863a187c71f431d861e1874718430f85de160470d42ef85de13d470242ef89be0bbc187831d1b69137e26f8dee85df1844177861b1af5184630186191ac9180e2d786171a9d16be2cb86151a71165e2cb86131a49165e2c386111a2d161e18a86031a010c5617b831519d90bde18682f719b114a639281d70b0d139657588010cea1f3a052c65d05020292159c7eb0566268c51d8a9f158d0ffe40787f4864b270432442d195721ae215ec5290579029e2cb80a6857316bc15c42c9859231ac16884e519010c36164830d064a31b21e7c3cf07fd188e31183fe8c4f0f3c313466f8c46189a336ceed1dfd19ae7758efe8cd33bb477e46679dd63bf2332cec51db1198e7628ed68cc33a1c191465f9cbe39d232ace5d1ce9194672f8e728c9b397473946479c6e392a320ce0f1c4918ee7088e248c7338447134637863237e2172cd6f05c918d66b882e48c6735146ac46319a863562317cd451ab518b668e8d2e8017002c686462b8016342a164c62b0592312a315cc4718b90b8e7a982e286373d4417143139ea63d5a185cf511ead0b6e16d8cf485db0b6c679400b85b6002c67b42dd85da336a16dc62b06160c6c18982dd05b63292315c2ed19bd18a61768cdc85c73d5417143839e8e0e0a1ffcf3707fd189e79a83fe8b433ccc2d046259e6216821e7cf0d079d188e78583ce89f73c2427d44eb9e0e13ea270cf0309c10c8e74c832286433a5c19042a99d2a0aa42758ea285530aa475846219c76187e716861d9c2e160670084f589be37aa18ccdbb06310c5e6dc8316862336dc18844f19b660c3a26fc31d09e213d46d884df1b8113d627a8dce89e313c46ee42e59b020b9217ccd7f05f10bc66be82f089f335e4177431d8c360c7427c8d770b02361a27cc4f91b29186e6b086199a96185e69a86159a42184e689861199fa180e674831585ee3352186cc7f05a10bde2728603062a0c3464e8c7d05ed180e6628cc689cb))) (q (ReplayFast.packedGroup 6 0x261c47449c399a616046818d050386339426f49c1905e0ad42f949bf855226de2c68e6a910f025c10846659a8e09646a446338ffa12aa317c6330c5e351c6a48d3f167634ca331c6710cea0b5a330c6610cc90c8e191866486230c8c33142f185e20c42176c2ed1a0d1dc616d8d088ccb221c3324319910e3b5218bc3170ee20c646fd496b862e37da490c3171be90c8674283208f1b292c3c64743896a1d0a357c0150d5d201e09089208b0f04842c3439185f60e444034853921225aa3c7c85315d51d2e433878e8e23219c388469b8e9618fc34d46c982d61b2216ac2d515d9152e2c7854a928b160c552487f80ae2512363c4470d8d215e42b8ae8801326e400446fb8df62bb2174c09905d1160631485808e8b027c07a45bd8e8a16f243ec87f10fa0a524dac83b144e174a4d6ca910b8526a655985c2934f1114223829293431d342e0499d95e211b42ae4997951a2bc24cac83b15d9261e7418320930b183c2084743852a1b043a1897c8d5f1abc402498393062bc22e2c9cb151a1712118cae90ff608c24c1c90915221d1c408498192122acc4b44979921225e24bfc90915e125f635585d68bef1c6c2fb497b953e17424bcc2d712d72a443a38400887f10fc22082928b7b18fc2de495d88360fc24acc0430ba5255607a8b1301ed254e3308662929b21a4576494582da204a4a0c315111a0fd40e18ce4927703d458a80f8842b016c0328214911739ac154c88b1cfe0aa249cc931095501b60368071042924d6034806f042924c63aa875305291e1e0118021003610ac3c3492f80460084087492795361742492c5bb1702179a39cce590e720c82490c4b5106617ca48fc56f15d919267098b4d1c290c7e324831e923b2bac48bc7fb0b8d244e30788d6921f1e845bd879e829312840a487c690c7218c57649038e260434089846e80d708440358216920334cc2c888ff9a76354247ec57f012e086a186cc5706191c7e27588870e3d23ee371859c91f3018c35348f3807606fc0cf4787865e1e1a215c245085523c61c985790acd02ee24680bb092923be1fe86ca8e2f2ba438b86bf0be923b6578858f03ca157a475c919123a0a522dec91d0cb216f2293c5230a4d0d7e575829506be19ec25542f38202040c179832e8fd713bc3f545779aae15dc6998d3a8faf1f5c3ca829891d3221c76948d98fc628dc2e848d58a2a1232466c5150929230633e867b052922f604b80990d0d22ee32e89628d8f05d436348b98eae10065598a80832b066c0ca8400914b229457548b78ffa1e6a029c053077d0e061c08aea914b1f842f348a380a603da241c5df090611e20dac9bd12d906ce57481b3162606d244fc12d113b099c108489b95d60a043ab84aa913321942f9422f845e2baa44bc27905b10e063fd8682845f1fec342406381e6018c078415d82ba08bc1c0426b8bc6060c13582988a1313a428441d799f233ec0eb81df052d020e1088083042922560a98490906f04040818afa8f9304a40a185de87632bc42b983b08ef701bc034820e861b206c18647198aea0272366c6750c161b322c3c6970c9513d652088e30f0906b63e48ce5035a315c27a8ae907ea209c2c342dd8f92339c5748cd303860b746778d028e2b1c6438a46238e32188a330c77b0cc10c7e41b877b063d138638c84e085531dec15446298f9218a2278c77109e10c463b883108c071f240d686031ad10c5e3b883168c6f1dc431b42ed8f920bb2449c7c905b90bde0d687c905ed0b6e3e482da85df1f243b881ad05dd18563e481ad0c2916be3e481ad0b5d0c760d687710f920c72187c1ad0f921dc41878e2e912306b43e484f4911f06b43e486031ac522363e481ad0b0d0c563e481ad06290c363e481ad06190b263e481ad0591165e3e481ad0b2e34f2316c00b0c5919be38c866e879f1c641e746278e32189a27dc71909f513ae38c84ea8ccb20dc3324663906e198a190c77b06410c8e3bd8e890645222e41b8ec0910f20dc76148858b26144420e827d0b560c0a441c0ff00760352440c14f0bbd21ee2678417142921de57584e510020a5433884aa90df0a5c23782b108e906560ca803d033515862b08aea90d7034c58780d090b7252c5c2894c90b3245448b829490af06bc59781b690ab351c12e8d4890a71d5c1b8485195e21d5c55985c8909f194c4b347cf95d61d5c57587fd0f9d213677785251de1212e4d789929093025c04c8948908b033c58b80d2907f024c12382188fd315fc3f4483d9c0e379c6f8482d870618941d6882c90731e745be879a8c57216c430829480171f24315800b19ca070a005c2ed001520de75b844d1d711c6678d871910151dee3bd8aec905b3d64171482b80c6016c06848298a26139a413c5b719a52096289848c904700d427988218272065240fcae90d7e1c942fa404f809e00cc018452593fe27f414c440f8a4a145450a44098812103c57d481d8a4a145450d481b98f6041463c41ab8356056c14a478b95da26643c5481980b2204a40bc9cb150120565598ab70ac9204e01a803090232bc455985c28def193c37b480f95da23dc51085e2809b00cc0268030901b145427347c1944e1f02405ca4715d1201e15588048d77291c30788d28d470a5435d86a2900b0b14150472395da0d0439182988feb2ba438b86bf05cd1fbe57683410532) (q (ReplayFast.packedGroup 6 0x15425abc3191dcd11c623b8b5708e12d8e773832111d12d066698ae919ce070c5a04b619c0e2d0a5afcb4d142a105c5a34b5984ce04e40cd826116b2070255dcabb04963542108c5530a720842088c11112052d7612c85da96b3240c1fb8b0696ab12841798b0696a735ac17c44b19dde12c47784ac7886611bc56342178272085a5a7cd0315952d3650a8b9b14212d2e3df87d6968f10cc18745298a5233ea5a1ce1d159d2d0626f83f4967f079c0f48292967b010c2e94b3b83d21e2259cc3f51a510676096819c966b20044c24b3387ea184a597cabb1aa20fd442a81d68b4313841d6c5a107592ca66f98e06964f184c30c4b259c3a2b3c7204b2195aa00143eb4abb9a522aea586c8e91e5e2c3258fc2f11a52359c55dcd33120234ec55d4b1d9caa222a58dca8d15012c666b382f0962f0084012866503ae354458ac3f51a5234ea045c08b0bb92c46215821a961b3b9c77c857189d620b2134c2690ae12c2e199873105320d045c488350bdd2c2657487fb0fe92c1e422803b0f8621aa292ceef0a4a3bc2500ca0115d10b2e10a82950c160b2a579c83b144e2bca582c67108792c0e13b80f2960321fc19a414b83d6052a54fc99910d2264a54cca9f15322bf257fc33507c91a6e14a86578cae1a6a57cc8010ac22dfc2dd4af796de093a57ac4050b692bce35889f48c3b186c30e4aef92ea216a4d0caf115222682573c86914390ec6578839307612b966a387af1a912b8e575875712390c7618e858d063d2b8609885de95bf2a142e1475b8eb62b7636085d695b720ec4a3484f92ea213a56cc7590bcd1cb66728ae911221cb2419c9050dd51a46419869095af13ec41647f1944e217c50e472d87ea209c4a042d185a21fc2392c7250e5a0a620f0c12d03c12b566a38a7f1a91207e09685de8dbf2bc41c986de8e2f207c38b819a809704e453e40338066012a569cae90c1e130a568caf10ad216142b246258c4a0eb254bc5690ada2bea549c843070d29f62c18a8d08e51c5654b83190e29250653e8c45128106b66228a7d03591dc654b87148c3b2a4c30e4603988a29f430146479526191a1ddca9307750bde62282f68c2b311453e86148b5f311453e85ae863b2a4c53e8c450ee20c72448cc451121223e6228a7d111d22366228a7d11190b2662282c887eb29f41fa459794fa31142cb462d94fa18b2005ca7d001634746984383952e0e0a1d6ca9707592b3e5498e32959b29f468d4acb94fa3462564ca931c69098613081bd03350ed651389cb10be0ed2563c1390aea11f2562c3410f092b0e14f83348097012c0184ac195e2159459c855c8e1f1ea43874abf825e177a187c1390aea11ca13ac275020e1d12177ca7d15263114177861d0c920c3a416ca970c4e20b255ec24b1a65149625882a30a492aee6a98d1f0c252ae653e8c4511220fd40e14ab184aa2bea30bc61705e11d7e3af89d713b52a9620b8a129547289c4e58a12828720ec52941278286049c2ef46499bfa192254bcf41156e3d0a549ce29121a38aa2bbcd410aed2a2e2378063082a10743894a7f84ba096414b414b825e052a53ecd0f0eb2344253dcaf10ae60e4c2ae47598eb22baa52dc11b0c1a296a52acaf114aa156a53cc47b164e11da53bc9a515d929c601f829694cf23a47734a17945e285a367c1730d9d186630c84f0842f15d410b483f827220fa532c4390aea1e4a41fc267107d298e1f68b4b07d5298620d83e894bf106c1f64315988a319c40d831492cb259c5cb896494bb0a5447585f294b712243c2430d988a0c3252cc9211c150ec62b9843907622ce42b24899923222623c9c4f30f25295e1fe83ea90cf219c436829494ab2d5c25e4213826e084a529c99912a1252e04c8097129529460ba81770669104e20983f707d1293e0b98171066900be01d802f0325293602185e086af0a5c1588356949703fc50c4a4185e235446b34a3b85523b3a51bc46f0f8128d62378894946704bc2394a31829e14b2178c77105e113c63b884f085f31dc417c46358ee218d2172c77105c90bbe3b882ee861f1dc41874a1f80ae00c250cc03b0ced180636086008803246c20048d582a61b0446a8ae886a32bc44888350941b2bc448d85c892fb273c4be47bb826e128423c45f19aaa15dc2c887ba8a57273c29944b395da0d0429585f10df512c625884b3052d277e20b89df089a11ca2fbcae90c0e17da505c7b716e61ed2504c7fb12620a5436087a48e7b33e439e8cfa940f21044b883da8ae315c42da46e182820554370471b8e360b9a501c7df0fce2bf2500c6070e3617ea4fec09301ad27ce575875713911e1e049878693df054446a49ed8492090c57d49e7802e004419a49e58f1a0d4a49dc09f12751fe613785c68ea31f743fc85c68e9f1d3c3a8829493c73b3c3f2445d9c26117470a49e18ff62baa39bc7370df116560358595052d253620b894d14252776290835293b72bc449185c88ee335d41378d7285b71dc416d888119dd0b6e16d8d06910333e467d8ce716663392393c5ad088f0e4c39341e183c2111c44049d9812e099c1088b35041d274e57689990bc527461f8840507ee2bea4e4caeb0ff612aa4e3c847058a234a1a9c58f06a524d60b98818842b19c433a8294838307040de8afa817b258c5c8896480db24d403682150179271672c8ee71cde) (ReplayFast.packedGroup 6 0x641fb840514a20e7c2ba8439174e2b8419a8a1f018a03cc4aa827f014601940338b030b0a0d8241ccaed0a361b1c1c28b8d0bc11f262218aed14a20f3443485d30086287c4228335065e079c3e446c983ce1b223d2c1c3169d17ce33e867b11820ad443e85f28bab1754576479d94061e2e3fb85c68e3b051c46645d586ba217447385e288d307a404342cf8126035212ec905132226343c5896d017a0ccc32e82a716e1095617f871c81970ae4167405d90fa264a027cc0b181e072c3fe82ff0b5a196c28d843914a2139c234845709de2bb451785090aea152c570833500ba00c4209804304aa294421c8ae1066a017417f8031009e146c2d684e708ae152c23483a107262bb42ba868f0eb2151446684971806054c42380b9052e1e94049825d0f3a2bb417f8971083629842dc80cb0baa083c472870e8f3b0f6c4de83e90b72032c4a8894f16de083a12ac56b0abe2adc2c58afb04aa054c2498847017a26ea12ac79d10720954211441988320fa2607cc0b05fe16b420d83e4981b24c4319406d812601b2605c90514622bb203ec11300f9302615c83a491ff349c47f8b1880f301e45ca4c07980a2e52570c17503ce05345704c05817202fc1ae493b81fa24ea601c14709421f1a5e1c7570d2e2f0a31ac2450c6912660bb817509320a4a50ec1750525072e0e58aec8c6b04dc21141cb839621a451789990d1e178c459863513ae2872363c05f0836239c1ae41cb8396155417f85ad0a36294460187571566139c2a3855908ae11a43e3840b028e1b1c0a980b9066a22dc027805d052e106c1978063014a2552601c1cb0aaa294417f85ad0a36139c22b854a839716b417f841b07c907160e281cb052d18d642f8909175a047442189d50c691d1607e874496eb179c5ba85c685f3354417c4c0182d20a5a5ffc613061a2d025fec44d14212d2e4908b4a97f7289c42f8a1a97f301ac14b4bf78fee1e8a5facc5706292fce00e801b003e1f325f8ce210c8d2fb6278861517d92fbe2b78de897db164430c4beb90760c3a4cac9950ba5228641d88a0931f263c2554be995da217445485e28c3b37f42b7861c97cf1e5442a852897cb09940674be38ff609bc2e34be1967a03525efc6c106552f761fb841507d52f6e1fb85b095770fdc389417982f203524d8cd1f1a66296c3848aba8e57181c3958504901326c455a88090b95201617d88049043099c4104af58076064a56ac7d700062b522bec7e30b8d0c4e2be8af485c70c4c1714bd990d2285257bc6c1118125a64b48b8912cd28c633c8af683d707ac5184bc18ff61d045e048f183ca23c25ebcaa115dd1cae39585fa95df190c5774bd583b209ac4a8463d92ea18f442d4bd39cd60c825e8c96b1c1514360f6850c979f09bc4414bc18d7e1ea45e04bcd86821cc4303878497972dcc3d24bc982e2207a5e3c6bf0f4507860b881e0978b1d04387877c8637160c546855c86170c2c18d4bc3951a10025e0c7a516e61b9a5dfc90116312ef65c4884e9777190c32985e497732d6c2ae4691939a1a420bec17d07b12ede13381fd01992ed630384108e6f1cdc5744bb38592137a5a5ce0b165f38845654abb95762cbc6a883f5000a2d2a580cb0107cd175e4e787530d4a1af42eb4b5986420c8a26ac4d516b12ea66f38ba8937f18844df4bb19a3e349c3088aba85d7210c1754baf9cb639ba5d6c8c117452eae423840a83b733e40ed8cfa975313e45a1856e974f10cc2ba88ec96b32bb43c68b5f10bd2be6319868b09852b2633d8ba289e3347c2d78619157a13c236acab50da92ac62bc88ec94a7266452989c196de253a432c2650e2515ae2c2856b0abd06c66a38d4903622ac2294c52919f11c9667c872519f515c618c8ee707123be43368570900b0e74402463590ca048c4e043178c6a0c5a172c2e5062d18de31a863687070b9431b431387060c4a185c3830615191e5648646959b2b247234acb95923912176c2ed15990b6e16d8acc85f335b417c4a5b9a0a2b2a48ac49d16b118ce3198aea8e9f2db457546a38e9e1a8a2a8c55115d5218657c8aea8d23241c348475f8ebe2bc2403c11914b51fb608e88068d5f00443574587823a161a3a5c43102de13cc406450184de1fb20a5c441029510d62d18500872310d41c846cd90c21b32175c9150e950b3642382cc827b04f41754ba5807603fc0df805100f9167e1fe859e94af0e4c52b4ba39332212a581c83716062bea5d0c8671429014e07f80528eeb1ddc3ba885a973f02342864b9b84ce1eb25cbc39307fa1c2a45bc65b116d0afe2ba855c85430afc1504b95865e03ca24cc0a101e1026e04884988117026c045488f82da05ac14944f1911e13c25c9cb5114c12e466ae8b18970f0e7c5c34b8b8e821f6a5c3c335087e052a5c2c7fb0e8212aa5c1cd510c2d180e7268e5485e3180c1784b818bc22e342ea4b7d8b0615b2587c575087e157257bc9b3153d1b8657b86e08f5b15d43d6445f87ea184222ac45508be06660cd8b0f03310b7616e8aca9387270c5654b798b8e2dd42f34acf9c3e2b3a5bbc2810b8d2dc6197895493432bc416b89a08ee323a43b84b23889a10cc4d045b58b223542177cae919ce070c177456d88f62c8c23a45018a0215b420282710b692db63a08633842a18ca5b4ca9115e1052e0b5814a96cb09e407845518ffa)))) (q (q (ReplayFast.packedGroup 6 0xa5c0a381b292b30184469445783761a9c1978095812a21aa022c04505250bf617e8456925b2a3c34b8a80924f023c43545e995d61f743fb85e891eb12440a9875c890b04e4242435186a22bc21d7caed10ba12ca16fc3af11ea0b7a3d2c62915d2339c67787a48be3349c6a085f091ef13cc09c86a702de0662461c9a515d916d624482ca8b2f218c5518aec81b715ec06d42f1861a18a46778b4f1a52165c2da82f0913b15ec3c9487d9df220b6275882c90570ff44ae482395e215d4219855c8edf1ff43b747e583c21a623d9c9a507fa2f523b5c0a116c91d7e04680788e67107420a81c08c3b319c40d88908c2f10c423787928bbb1ecc34945af9bce18722d2ce6b16c50c9e3a084aa8123003419380910bb915c63ab85c88a2f099c41144f1886e102a277c39313b50abe28b82ae821311bc389805104ee042407944e990e22302271cc5718ce206c27844dd9db63b447718efb0ed5133e76d85708977266c49342f1861a18a46778b4f09be0fd45d88d1f0b5e0bc455e861688273b6c7688ee31df6189c18586250dfa13ea1e0c1f90e65006617f8018800f1fdc00343af8e7e23dc16f43a395da28e44ca43518b1e0d6a15cc46f01530b0c24b4047826e128423a40198152011c02f82b915e2226c20d80f301fe018c08080f10cba02dc484801908622a2c3ab810d156613fc54684dd08ea04dc14b82c315da0ae45788909021a106c28d87e5099616e4209431390ba2e8a12ec63500d902de27785a504da0c4a054c04705721f3c57840478862011a03cc1391139011e43e80470836017c13c82b915e2242403183bf0032146c12e815101520b1416180b7026e300c2508079156e0e8c23b40a981520d74020846e80f313a42778053106e11bc1d7404790fa0ae457887570836017c00c851b125a1a7402383c1125a106c20b84cb15da16e42678a0f15da006415c8af10eae1a74023841b00be146c086858300f2197432c80f101ee0b5c13f815b09761bec16186c680f32acc3ab841b00be104c42382c3109e0d440fc87fb00f1133e15c892d10a10f062738a790b4a16ac24d849f094212741798b030dca25541fb826f0fce1f7c32e8aed108a20ac5178043052e0dbc1ae885f108e1bec1e088af0179104e5598aed0d8e0aec499896711862602023c41b00be2bc427184cf14f2126c24f84a1093a0cbc079895504ee09fc4e880470a122acc000875f1182104c53084050e2524b615c890915e121f643e82b90eae2bc243ec2b915e2198c55984be907316b412a42b98b5a10e415c44bb8202040c197813708e611d425d87ea8117022c14947c984de1b92045cb3f01151ab63568bc48dcb017c5bb80f288b31164211467f858a2cfa0e5c28103951716049867e8b271ff45c5451983ca34ca26dc3bb0c9901e61408078893309fc1814457926a0a4a105c20b17961b92212c64317890f863fb85048287241454a89730285093e548824e875f162424a43a5967e0afa1a8caed0682178c38283e085730bfc17042b79cd628ec37e401985fe0062089caf10e9a0d42036c42b00da0a5a086caf10eae26a2063c151119902de13c805f0a36106c24c80f300c629c40dc4049821a044c14b4019816e136c00c80b7018e01220e3caf10e9a26b2063c0c702a209e402f851b0b4a16ac20d83bf180e1f2408181c71805031e0a8827900be146c2d285ab08360efc60381010206300c06381c68197032c15b4019857200643ab8af0857300645788ab3003212fc57889d513ae18ca0e3c58909322c0c0e381b884f7030c05c80a8816f02dc00c8aed10d22bc4484827b13aa275c5d6427b95e2242442840b78092006457889090a3609ec02f827904aa106c60280f1016e0ea415b80a105710e8e2e28af084f70064578890910a2198c3e7425d8b2609ec28c4183810a083a054c1510925012600c80490152106c00c8af11566242428d868f00be2bb44cc8457108e213c517805f180a1a3c576899917d2097444d80f1180e19741538965017a262c13540a995e22acc3ab89090b8619e44d9865b130224b43f289928093012400c8982809320e400c8af115661d5c48480490b862a342c18851089a16ac2d2851b0836017c60284cb0fca1eec603832f050209dc07b85c70cba029413781f9018e02a45028aed12121a3c1d789a505aa060c15d82d711be1092054ca5f10560ea402380a901450af65bb80f0857330241d140db809e083a054c2b7057a02a2063c0b3016e0d7424983ed01b61c4a024c01915e22424559875710fa146c20d805f180a2bc4484825514c202dc1d482b705720e941d1808d008e01244aa832f018e020a43ec5830b8520e600c8af11212214433187ce8fcb283c42847c98d1e02cc576899908ad16f633d85bc8ed720b427d86fd9db60e243f242af855e2bf234dc24f066627022eac32b0d3514260bb8a1c88af2bb41ae885d11ce0aea00cc2ff003101fe03f80ad03650aee3b58aec803316b400c41cb82a61bf416c40c58fc2171a027c25b04ae0a5a00ccaed003226640278aed00be1a3c28d841b180a28bc3e4404f88722bb400c89990aea072c2ae86b703d22bb402f868f0a36106c02780b30baa2d9c41c404f95da0a4c42f8a2f02ee256450f4019809e072c28d805f0836301421c825514ae298405b8a51056e142427382bb08ae) (q (ReplayFast.packedGroup 6 0x1640c5803083bb183c26183c483a70f944de86750cb61fec30486950232046c1ba862b0b6621043c283591112111c38781d303ba1b6c4a383310ac90f1632b848906f10c5630789bb06ea210c26185d4851b238c470828d07f21a4a014c9c314ba2d04575831510c61fec61c87590b8e09bc3688b5f142a02d409c8417167e00a4354431599a6270c52e81c307ea315c18a87590aa230e44e18aeb14ba2d040f28cd303860fd462b83150a6e2bb43ac8c45086630e44e18aeb14ba2d040f28cd303860fd462b831510fe2cfc576885f073a183c3fd8759080a24541ce800115d61d641e2865b0ff621dc36088b706aa310a48ac3e50a8216b42d484ab142a1a3420b89c7122a102a622cc4504de2de2622c85f10fe2cfc1ce860f00022bac3ac83ed137a039c1ba8605019e21dc420803b182a23e2621cab705a514de2198c3910fe2cfc5768537138629745758b4119a6070c1fa8c57062a1fec3ac8679095514de1ce841b10be0f9441c85370b4616a450a8417122a1f02620c30706122cfa57fc7890e6a2bfa61fc85f179930f642f87309877017c20d80f09873291c16e8a5d061a2d0211ecab704790e661c98398912f2ba40a8889691f3347c0f28d271aba34cc69d8b19164235420d0c1a111f12e466778b4e8ac71d642b18c6718ae250258fcd5d16a524064808b9094bb07946ae8b1e89d319ec33e84e914b930de3c48b6295eb008c012801f0ae62e8a55dc4051575077e0ef8af4986b2a4442d437993760de42ea4c33920a2542618ca4710ea2852617c9af1086258a616cd3f1aa930ae4fb89fb15f92c9e3968b2696c337f42b78b608e5f26bc375472999f233ec394872f15f9261652389848fb71fdc3ed4c298eae1732573ca2715cd06e602a81bf037108f60a9823d116d309e0b288dc83f31ff432d81f8898f11342638aa4943b219c50e4c2590ea1b12611c6b30de130166028af0957f2a1c55485c2930b26145744195832a2afa610c1bb032d0a8615282a0983f2adc55985f89757242448682be899f39342c68e551cde39ac4c382a90646133a179c2f3094e12b441b477d8b061e4a101c20104061df246dcbab11b521f6773866910f93076283849b10c9306e1bb82b100460252438c87112d904c60988017167e15d403549398ff624e2227cb3f089e0b4a0e8c7a303a21e6a5ddc4330e2611e217ac3fd05e90e8e2f683a294e31c3c1998bbb053102b60568a7098332bac3fe80c58e82031260bc41d106d297614a884314b9305636087fb0e1e2dd2602c9cb1809304e42080bc9823051c14b4c0f8666210448289ac981708e445c4c09948e1fc2603c3090065301654785ba97d71bb439847f1896a1fc25f4c3fd01292ef61848307177a1a62158c37705612f8e16b8af0979701ac30b4bbd829a10ea535c30910fd15962c18a6b0ac910ee149843b157d18164728604828b2bb44cc899480af2ba40b6827900ae05125dcc58f086605225d8c7590aae17225d6c5ad05fe20aa5d4c28107350b363ac874d0fd1032e05980cb05992e9e3298975156624245de898096372acc58d469190e61a4225ecaf1177212f258dc90913962c6a5d1c43305630a5c23782b0973f054c0a8879a97331a3c5f5482b872620aa5c2c27900be06e25b7c4f306ed02561978095052d12e612484b906c11fa613387e8966305bc40642bf857e2bc227fc57509fe2bc236cc2950c121b62176c2ed19f20b6c4498cd3166233ea1c5caed11ce0e2a138c4a104e10c9e3fe832695932f8c575488d92162b2238cc1e50e310bc644682f0874b0e945784b0f961e2bc2579caa115e517764d78b6e851b0a342ee409183d202422cbc2ff0b2d082e0ff820a862724141894ae188962b822bec57d15d52ac65c28aea8ad715ac57845c195622bc22ddcaf10b9a2e642e0439b8b762baa047c39b011d2dd65e587a2924b2494575473586021cd249acb7515d5078e0f18b9e860b0c1449a49d1974e2bc2402c4491009195e4858656883f101c20f4111822239823d2c9d10f492e3600f801b03ad2e2e012802103ad2dfe219854a8ee33b1c3b84b7780860332595c46f0a951d463a88aea943b272c50e4a6d8eb2160c536855c89a32adc26849b797522bb22b8c57115e10c864db83208dbf2bc459f86de890b15fc155848495af1a3c2b64a199dee3cb456b4865892e2cac2494271893e0cbc50c827110c91c9e34c87269007200c0044b7185fe2d8a170c43905c12dbe4de8a6285630ac42b64903848a05a2088c9771cc5042e4818111021611ba50cca190ce611ba031c41b00be018a5b3c0fd0ce52b165238ac48d431af43504a318c1a291c1ba4241855611d2083c905146101c613b81070515019e0388067048116ee2dd8b7f09552cb6133813910422cb40c941cb83962d9659681ae96c70ff452f4abd944e2bb254ac1050d291436578891b021a2e74428408f811e1432545c2c313b928ee2c185790b9928765138a1293a32d3c2db89c29383141c2888836936703e4079865d137a2acc48d896292cb259410780ab00f6215a26ecedb06323b9c26e455b956e2acc2ad40a9865e0bcc05442b985720a5a178c2f1163126b64d783da9353138c30c898b90aa075a38ec29708de1c7245dc8bb01f125b64d7837892cf09e449d496580ee020442b488784ce221a4aecae90d4e) (ReplayFast.packedGroup 6 0x6fc14087d9036514e629c853d07c92a7618684e519a5084e1228212930b33944c241af965e2534029c6491c0d00f620d8052805b00f401681ae879724f471c40a18142017c19783ca898313cc2604a798d1e294a53bc78d148e2ba413c815100a20b62530c2d70d8929761fe842894b710c453c4881917e22cc2f1430d861a2d3c52d88810349083632d89dc840f081c10680cc80fb1a9c03e82968cbf38e47208e5b0cbe133a16cc2d915d128e63a0822e85eb025c17a4a3588be2904489824b136928065a781c293fb2ccc0e148258afe2762222c445058a20924f2c51310c90e8e1d18aec93bb26ec05e49c7834a2cca4e1c83b1332178a30dc9af0c3526d66998b328f371fec3cd49b19a760be2164c2c9169e296c4408bb2930b21fc6778a5b09ca334c5d940418b022ce466985b70081137e31684de92d72bc4219836d112f22dc45d862f10e6225a17bc87f05ed25367118aca9283388c56646479c46191a49cce21159906b64b581ac924325ac7064919924206b248ac9211c19244e6a98b18920334fc6ab42ed85da34aa46cc2ed1a59002e176800a85b70b6c69548bb85b634b245bc2db001518464a086108c2725043094581928234a2186c30d0b0118a6186862885930b242c041a382de2ef20d0c1a3034103160628aea889f113c57847498e92305236cc2150db1223642e888c82eb13cc4a6412982ea04a22d9c5b315d1142e2858af08bef05c42fb43c5829a0f1243ec919185d074e0e98af0897315ec25c481f953a236238cc157181d14b6219871882d705ac296439590c60e522f2c6530bc91e962268bb08263003c09840cb8172032a172cd5d061a18a416d8c671032206c3d2881f05ca1d045a9887d116e25041178cd29097217442548b799ce2ba4633881b1571137e31784de913f217c362489796a60b9226fc4df05c922564348a1291132614574487f859218a243ecd2d1a5215da43bc443166121ce69985911859207e0058d2d0c5d2066633881b05ed202e1768d1f001634ac31747db88620c52345c68b052d1dc613789348a5b053429645af8b5e2bb239ccec70ca2254c39c8770872b1e3426b8a1482fb2ba404a845704f2292c028817c81370e5404d478194ee0342391c41b0e450246009809083972ba4140815303951dae27986cf09cd18d60f286348ebf025c2bc872c8e7b03cc4de88ba8e5b079c44f472380be1daa36dc015001a2cfc3af41d597022bb20e7c1cf03aa1e8221dc6cf08751b2602883ca8d2b030c239469393ca202a2efcae90a42054431c827900be2d922d5cae904f21e02228caa115b504fe41d8aec825304a409f84510bbd106617f85ab08311a2e09b842b11f91a263a087dd0fb5193e61388d28c3721745e645e58c861eac4ba85e48083070c5744037806e01041df451d92462bc2210cb43159e192430d430388421474181463b971a1cf4590463995d2017c29088968c570b144ee41218242046408f8aeb118224e2304caed14721c8a2fcc28d17ee0dea2fbc451103d16ce5008b7b0bed15963c685151699158e5788909038d0b665b282d8880b13cc202454f91d221f229bc9b515d9148e07f803b01ad146634785d2833304e40cc450b95562b7a283c0fd13f913965748ce50b6e2e4226fc5f116a5133659a8ae88987101c385448984f224021f0cb750ffe0f82223c5070a222bea202c43917310fe6396861287eb218c20b84cd14250f160a9852308210c56161849f10c908c622586c883bb06ec0998b5c83b70ff41f341d38aea10cc2fc41ad8c7218ec3248e0a82f7355428c8d3e82f3106c57f4075845a08d40784029805201d40b9817a80eb206c03a802919a6315c18689c314ba2bac5a08941148e1fec633817b02da05e20d2c30d09bd05ee62b830d13862bac52e8b410ff605ec3ac881b19a625046338b3f00022de425584e50ce21a240f28769141105ee18689c314ba2d046ae8b1900ea347c0f282671a4e34cc69d8d511a8e07c444188f915da217c3e5417983a621cc1e24123872630da03ac1e9005201d40918789083607946ae8b190866334c1868aed1386160452e8b4102f2153c1c983a114c22bfc2038ce509be05ea0bcccd318ae206c4a08c6715d60c345a081e50ff607a403a878908361d6452f83e5080a0fdc2a085a909561a2c0bc878d0a422d142088ce5112a137c1fa81db0e2505e61868b4100ea05e40b681a505260b142464179861a2d0466985811386099c6998ce509be0fd458b89b119f202a40fe817882f70fd44d88cf90f061efc0bd8b990d35048e669881b061a270c52e8563168100a618680288063196c4dd86948053270c52e80290062319c40d81ac8063270c5758a5d1682334c0148ce509be0fd43df8b8d11f230e4219875900621d642a840318062218c09188630eb20c041188aec82472cfc17d823115d900c657580310ff61d640ee8b3f0956074c34586710d1a048c40c850b10e60c52118cb8d13761fec4c2860f12261aec11884c9108e0a8c327833114690f163ac84ab03a6284434682290d750c5611488d283bb1fec00081d38eb22be4255418b8b4616a457d40318f7e2e3447c8aeb188200c42d6839d07ce101c3df87830eb20f940c5841b03a62bb20c5c39d0b5a0f9420d831515d900c662085ad0f7e2e3447c8cf915d62cfc14d81dd1052))) (q (ReplayFast.packedGroup 6 0x38e42b78dfd0b2234cc62b8629116e18c46f3815719a60c3445d88730c6e19041dd800703863b6c2c687411c9a193458d88b11e5e339c0d28b39066e1fdc37b8df11cb22d847378e41130e2d6472a8e6b05520c64773866d08260c7c30f85af126a1e3a141c08d0d3105665768aa10e8224144cc85bd02b20c4c361816317aa19f447184c907c21af43884157895e2bb40038a2710be04fc55087410fc21acc19e842502ae2bb415987e10e82050c0b185c703fa11f20abc2830fc22bb4513885f14d6145424c844315421d041538157013208c41338335110626545ee80fd02020cbc58d82d30b0a118c56382a507490a0e259835906820ccc14c8b8913721e142f7828313f207f426944af895e04fc5768a27115a1c9c52b48b197822b12456caed13322cf452e45cb9492172a393c3fd072608c4393892701ba11a2212c155084922863a08c268dff1bfc4b6481f9be2207a43bc6791275207e5b08e408607162c13f83028fef35745df471191d61c4414a47f1955a1bb23c7c81b18ce35745f641b7836606dc3c689588f1738e472084ce8e470b840bd40098ffe002219bcd330b2226c202ec33700b9177e52a8af08343148420d8a8b0c56054439185df0342223c5c247158d1e11d21d7caed145e0eba353c4a313e91156218816f02a21ae404e843b0d4e115237bcde715da37f42b78b4a875f2bb44cc83ae8d5b315c2d7863f0c311a1662b861c8c7f18744fe45659be22d822a7c9a312f5143e34282dc88fb1ffc1bd407d86de01f2029c93900a6250208ec11b023a1d3a233c0230042006c5f4445d835a07cc1dd854e88a710cc2b284610a95049e22581268783291c5a641f39bfa2f440f9424d88a6119a0ffc9d713aa2db2048c091052507f63ee878a827704ac09d845c83f70a043c741f7866605820f9cb2f17de06ba003c00702f72bc43a68c0482cb242455983c082c7270c5764159933e207a05fc8bb02f62c7a003c1ff03ca2a840ff875915da289c42f883b000e182c5d886570d56273c2eb897d086627d40a984a302ca1fc2003caed144e217c39f815903fe018400386ad017e2f740b141658f1a234424a8ab70499058e28a849903fa07dc368844f132a21dc2c2810108c502fe03080070d5a07fc1ce8b3e800f05640ff8aed1bce289c42f883b02ca315c31488191402164445d817b163e22dc69986310c6e24640038bdd0e7e07f40fd81f303ee2cdc441899501fa0404219843515a205a423782d3052e162c5a281c10a1e13f42ec80bf08f9001e7808e4d0ade1cfc79786910b1a2a8473b8393073e0e741d08e3902c62f5c1dd8dfd0c9a29645978e591cde261c1918715055239ac72a8e411686381c6f88029167e1f84359829b0c7e0a5425a85d7000d13760fc8bea856b187c154831f09b905665768869144e05140ac883b1332178c45888ad0dee273c4e688c105691bde5738aec89771f8c51284ba83ff07fc5764207840e0cd425e422f967216044488cd3045e339a353c0890d4d10f6514843c8d87266461945d58cba072a21ec7e118450fce10a843c82cb059455c41ff88661cfc53d83f303fe273c4e683f308661cfc7268a7b1c723cbc2c68c570c5201840e1816b066a0a6c39a86c30d5a12d42ea8de71bfa0f7c780865918ce20642b78e77140235744b58641077619344e88c570c5222ec40d874110e62aac52c8b2f1cb239bc4c383230e2a0aa47358e551c822d0c7038df1177e2ce4448857519ce307c37b41ff87422f5c219806102d60cd43568bfb000e1e3457989ff0a9607fa31fc63f02c225c45e246f78dfe1e6a1f9c73f104509363a087fd041a2dac37b83f3118a093239fc9cb10a507fe0ff89fb13ee1ea441d8aa10e82082c3fb87ff09a6254440f83e082c708c40bc41618c7e242c42d415f91820c4a003ca2710be0d0450d8a3d1486231446583db12de25cc199816102c6057c45089a309a61cfc3ee800697631a445d846ad86121b0a0abc13b02ae1ab2620c32d0ca60cc2383c0610f1a1c1c16c4c39866a14b252acb8714a90ad615a8a9e88bf117c5ad4c3788423902617ccef1401309e39f8b74982b1d3457842e185fe16b41704c0f8e460a4a5fbc8410bdd2f3e5a18940849f24241274bbd945e28521ecca27096a284a0c4cc03057105fe0c4817f07b112662c5841d093120f65e8883c835f37c40d74bb18c16175215bce55056d28ce59c845e835f24840d74a23947a288c50a4441888228ca5c0c7ff05bd019e03387868d93007c00e832f0d912dee4dc85ca96cb105c0fa4365882e0d94576451785261b3c28b463995d205bc31c4a5b88de296a342c8010d0a334c1864b5d92122a025acce4d0b1a39547378e6b16b10ec62d683b0929b15d412e483d907a25325adc24b1481153e72c86511cde254c4c3854e968b162c2c28afa9683211c1c347db8a261f6a59dc0fd059d2cd63dd835696332bac33c8860932b03543c0804313292c5e4398d1f0be124566f8891495f32bc41f286b716760afa56fc267027213cc0b788f295b702643c04acf979e171a566c6990e952b2e1758aec824b101c1f4400f801e1ae409244f99be613e255cc15f0b9d1e7e279830e891f123c5ad8492830702bc0c141cb8f42243c0e5879e955735745a947d99e5e151c796445d88ba2bb229ecbf100a6191a0dfcae904be) (q (ReplayFast.packedGroup 6 0x5f63f0874103420e7c1ce888f02fa106c57f85270b8d05f60d0839d073e223c1c98e39121a3c0415980071bce34cc633887f116e164431887410b1a37f442f856f06d216fc5118a4319ce33bc50088bb10e618dc32083bb04ce08c46ae81fd066a2d4c2828035143e1bdc1e4817d0c8a30d20d0c1a1145e217c207849917ba10d415987e108661d0420d805f0dca0af4080824d0cba2adc5a281cb055a171c5c087ff03d90686517885f081e126450a879117ba3c040e182b30fc2001c219874106d2288c52181b71c7215d46ae81fd124a20540d0850512122a441fd8ba713ae216c3bc876d03561bec37888e10682081415741b788660ff42b98af508ce09c4047856d007603fc1d980d2831314840c441a386821c120a6c39f086613cc5988515036e068c0a6853b0a8a1234065844083db1c1426c41b789e61a6459841a19a66319c43f88b70b2218c46f383830ade37f432083bb1e5e163473b88231c9a1ce437b80bf169e315c40c417d9e5e39dc7268738826b099c09c8b3f11f903662168168811f25740c382b080af05442c784350866217c2b983fd00ae291c1b28c1b174a239c01b80d9137a09c41c388470921015e047814b15ea10cc2b98057012a05f453b8ba514960d9401b80d904ca2eea02bc13500ae12841208292832310cc42f8a2f0b7e103c53b8b2a82f7181426e415f885204e45aa819108f1050e2198573072602740f681510b1e2bd442f83fd17ba295c105841d04f2115c138856d0a961244155878d108e1ae44478bbd06ea00d40db81970e061fe2077c9bb0ffa1bb40fc83fd14ae03bc04a800309ba1c1c1ac411d85ee2d3a02ecb9314bd001e003817b02be1cd42908aed144e017418c86b9023a195c0a181a116a2284c551844d08a60d420d0c00702f6057c2908aed00ba047432b8143154605ec0af805d0e6a0c6435c858f0bbd050e4368867096a1aac22a411d86321cd40d08c0e80bb2bb40038a2700ba195c08e84b51426217a02ecaed10be163462b8629116e164469986311bce070c40c8b4f117621cc31b800700ba35745a9891918ce206c3a0822f177e37c4490853d02860ff471c81af0ca20f4c73b840704061cfc7978aed1076289c0af85211e0214dc2f186c7108e393472c878b136e081c485841302b60f62103c83b144e2a842cf87b30fda175c0d58412828705ec02e8b5102be080c576883b144e297c482899910d22cf4103405d82be080c0bd82f502be106c57682030b72001c0bd882b1076289c48284bb0b7a21a40a185e310d21d045138bd914260f6414289cf0cfa17a402e42f588361cd41f282310669081e576883b154210a44a482670c89080e101800715da195c431811d07b1080e0af8863000e2bb4513820300861bec5a688b28407057c431800715da20ec5138b4d0406101c4404203800e218c5768a27142611340af8b490e8205ec10185a30b52081c080810305e609342c28b450382148417a848f029a1ad43c442f5867213f42ec424d85e6148405481470f8d081e3e480ce840705ec0af873f0e6a081a0afc73f13a2001c3488aa10e82057c32b87fd0cb626ec3b88aed144e20ec42f8b4d14260f645218a3d139e19d4305824d0b6a1a2454a87e30086035433b8505019e0264203894682bf001c39f8f2f18ae18a445b8d330b2218c46fe81c31e0220645a788bb185a2bb46f3885f0ade057c31b83c10c8239dc673861d16720cdc52c8bf11aba2efc6f88b6100a6080c1fe865e8407001c2c68aed0ade37f462b8629116e34cc2c88631038620645a788bb185a379c31b864110be0f04673861d16720cdc52c8bf11aba2efc6f88b6100a619440af8e771036319c39f8f2f1e021124576815f1cee217c41d8a270e7e3cbc3a08aa11e021f84359833d084a197c576883b144e217c19e87e104ce2a8421482f5167a10f4304893f040511266698bed0b5e390c72d84ce840f08c45db820682bf1a440af89cf0891115641d8a2715421a9c5bf445187761942225c1c3167235745df41a188960682224ca2703e90fb61a6834507d9104e3a08d331aba2ac46738bed114a334a18cc4490c550ad6669830c8507101c1d1424d842a164a105c9bd135e295a104c335074905665768de70ac9001e00385ad02f5055e3028730819b26ec1ba400f970e1152003c17b0872001c28a8b7f001e0334528845b101903360f280cc801f14542c781510dae0c2418380cd066a093400740cd8a2a2dfc2c784610acd001e00385ad02f5001e391800715e22acc2b14007895e04fc576885f144e056418c826f000e17945eb89750c8604144868451132a26941f382310505001e5768741154204fc2578a27000e055c18c87e3019a238447287dd10be056473b8e390ade37f42c88d3318ae18a445b86311bce334c18688bb10e618dc32083bb03863b6c2c68341109a1ac45e08ce7034a2ce419b87f70dee37c43288b611c82396c73789870646199c10489f5139627344e78f2f1c9a1d3c72a878f1cd616bc15a420984161ffc61540cd84de2bb442f86fb0bc6010c4d285b1019a033c104810115da217c53585150932110c27684f705e62d1446d88cd083e053419a420984121aa218cc4af027e2bb442f8a2702b20c642f289750c860414228823104ce26944ca828316010c66257813f15da217c51381591cee) (ReplayFast.packedGroup 6 0x1d040fe41418b52126209ac4f306c904a61728aea81df0ec457840bf94722baa05ec1e7025102a60488610814b079c2fb409582821c62048c30d0b010026004898280e328bc3f0854e80a7334c18640098012014c04889d080af1f8c515897a80a7014c3148d5d0e82002460c850f112e379c45d887316a624640488f2f0b5a3c047268007071210cc76d858d1cee3b1c02b809500ae001c219858d1db60e24726800900a630642d68f010122357431487410a1e22ec4398b53112e379c48c80710e6a15cc1c88b3f0abd025671c83bb0c9a254c333882d1df23b9c47489871cde39640d780290aea157a038cf2f1bce2bb473b8ec71bfa15bc52c8bf10c9a254c333882d1df23b9c47489871cde396437b89391c722d842b98df10052157a02bc0090cb61d043fe83310ed22de2029c0530e6a015c029873500e215140b5833480e3162c21a858500a600243a08ab70cb61ff419887af02d208f429089bb13ba304c423870f091e000c24f8071052d015e02b82310669015e5cb8aed0012130c02b843305a502460ff885280af1d043b7865712f2214c12786750bfa17ac43686d280a739346f38aed0386002473b80071376015c576885f001226ec7268de7000e0e2476d84350386196c3fe87410b2234cc2c68e771d8e2adc11e85850b160cc40fc86ed017a304c0bd87af108e022c387878d148e05a42478cd30006339c16e849f11260a5c00581a5117618c459c8873066e18dc3fb80ef00e238e40a687d900a5015e02b885f1376196c3fe87410cae25e40b286750121015e1cc8e39012a24340a68a071e02217c2b78dfd0b1a18a402b830d169e334c67786cd19ce183c52387cb0e920de204ac43305a5024630586e880e32f740e0871304ca01c2045caed10be068c14c40579e5e164469988b70c6222ec43986370c820eec39c8b2f14b202fc0e940539e021172004c00915d90116028873c801f07942ba8b108013011413c84330b1e002401e893b031100260228d5d000e070c2b7885f1bfa0e2476d8c6710fe206c2c68e771d8e315c40c8a011176003c2d685a905ca3c0402b86411c720eec726864d12a6199c045874d1212014c66985810aee2d4c6f386f71cb239bc4c388e91dce3be427583cf05c60eb427086fd1d9e0aa47358e551c822d846f882f10012339c52387510ff615f450a85c7144214143ba40538e9a10cc2d6885f0fc228bc252879103220dc4207869314de03f42a5884700a5022e4e88044801f01140a8858f000e10cc2c680910e9a022c726800f07123b6c7638e770ade37f46ae8c6710fe22dc62b8819140222ec317814b1bce0e0c320881b19a616042bb8b5314b22fc432689530cce070c2c784331e02050c71c86f71cb239bc4c388e91dce3be427583cf05c60eb427086fd1d9e0aa47358e551c822d846f8802905e2339c2ba8a470a7e0d940b680351041003e53585150e96031c05d8307001d022e21a885f086628bc207854b06a6126408588470116214a048c43306d9022e3f0874d06e229bc029c90904f21cf4028846f0e8a26f43cc80bc809f1d2c1838231041101166f38d3318ce21fc45b85910c621d0440d858d1cee001c7638edb0712022c2d68b511e0235741c1809119a60ad445d887316a6246404a8bbf1be2013c490853d00a61cd4290805f083616a42d184330aa6150c0b58c03015225540798277014a1f1c2468abb058a011443540539e5e014c32889530cce20b477c8ee711d2261c7378e4d1cb1013e726804e80a71cd4290805f1bce10cc0d78e390ae60e441188135167e048c3d7835b08d22adc2ea404f9db6001c1c48ec71cee15bc6f38d3318ce21fc45b85910c62022c6ae838301220ad445d887316a624646fe8a5917e2163440d8cd3012a2efc6f88b6100a619444a986670b5a3c0472c8e6f130e23a47738ef9105a13ac79783cf009e0b8c71c83ad1c820adc270409598ae1602027c097000e2bd41fe85750272099c219855311fa292c04a8c1b01a2013c12884fd0206062a048c08b0b52168c00384330e821f840628a390502057c20d805f0dca05fc0808103049a042c29780911689057e6f38d3318ce21fc45b85910c62022c6ae83831472339c6778a01117621cc5a98919018a1ffc3a081fd0fc2249415985ad1e0216a42d180071db637f442f856f0d3e288c2df8a590a0a2fc442f8a2f071210cc2c68e771d8e393432689530cce15d40be83fd02bd05f671c86f71cb239bc4c388e91dce3be44168f2f12122a444eb89d510b606ac37d88ab114e0f6a048c4fd08f1022e003808b01220b840be841517ba295c0a6417d8a2a126400384f302de10d409c8575034102460be839f0122106c1188afe834309845dd417d8e82024420d83e505f61cd4290805f0866099c09c857504622cfc40a8179011a11a410d865d0f5e072a048cd3318ce21fc45b85910c62379c0458cd3059222ec43986370ade37f43208f01000e10d41c48edb0b1a39dc7638e4d04ce08c46ae8b5314b22fc432689530cce2fd42258df116c2014c72c8e6f130e23a47738ef909d60f3c17183ad09c21bf476782a91cd639547208e3907fa295c04b841d0aea04e421988ef16aa034412080dd0121022e3a080070fc205f4170816f0a2a28e42e3828104be022c1c9814c8117001c3a5830714d615d4118808b0c2d))))) (q (q (q (ReplayFast.packedGroup 6 0x3c040af417b9e0205ea1cccf010c4507b65f881ec86f3191c0f6437597e219321b9c6470c990db63238650812302442bb436b967215da1b2c42112810d6e2108e4286b32d0c721435384de179a054c58313e21c52020c04101510a9e1538af086a327f41fc414382862baa0a0c51f0281010608e8040840b0c5c102434b96a6137c102433f95062aa4540433d948a202219ccd1f125e2154593404f9db63b447718efb0dfa013a17ac2f505290cde55f8af086632bc454887470331047608e81a680c726e403143278d1e2df217bcae919ce0bda18cc2b108de105c28c856c85ef070c4e342f58d820f52178caf10b922e742e142e5812234ea170c58d11150b7e32987ab121d0b764e78a12857b21b450941f98c0607e215bca4f10510ace3dc87bc855f0bfc41441098212102a156c24d16890aa6459859c854f16b421c8ac0850b13f42398479018612dc14b427f852a24c43608b7484a3062c126c4fd177509063ab855080b71dec07b806500b6083a11ac1391795064e01f8192842715fc02383b3042508be1d58af08417288451f8bd88373347c0d38d2719ca2ba466981a50371082642f83c0839716cc375415982b239020bfcef902fd02a60dc81cb08be209c05441cb96b606e66998d3b14822f9c51a41a78c522a720cccaf1156624242e1418185be1e8a0bfc1ff1431055e4dd815682d3001c575410595da28bc494892b05a90376633881b015102860b282e2813f3c04105409d9e0213aa047c00715d501f677c84fa80e3160c4ce404f89f6013a02acaed10be1e5a027c14d04a100261d183d8800f00242de8983000e24145918a6b0b5a015433e8979009d018e3ff86d480ab0c4c576403795e22aa42b140078012001c33c8326800f001c763858d001200dc038896700c61d0404784671c723574633887f1036315c08e88bb10e62d4c094898301fa106c4aa805b10d60f4c6698bf5089606b41dd8de7035e1944726873b062237c41fb83cd086a070c2de807d12f234cc13f805f1e0224145918ad11606070427e805517a6395472089b717da339c0d38198811f1f841554071801200dc07e8071013e25541e3809310d501c65768009006e119c71c8c6710fe206c62b811d117621cc0d081c30b7a0c4c33e80dd19ce187459c8337062e08141dd89790b1a39343268de70dee082202acec71db60e241174037930600244828b2300aa09e40a8858f006e148418c8bb915160ae4050888f037100de004800700aa241459188750b1e0544377807100762e9407f86c9006e08d41eb83dd082a10741e3809d17ca2a5a038c435135e0aa42c781510dde09e4482846f0a96102c3c6851f108e0f6c469833300c20a9c14b80b90ada13542b48837077e03e44d983d7046a0cea02ac0090e8224145918435011e14840a0810504ee01c400e801f00762e941b98055067e0a12038cc6710fe01c466982c9117621cc0d08de70c6e206c0048c5701220cdc48c8007120a2c8c3a08aed011e04142448df1124214f46ae85210282106c2de83130cfa25e421a8d3307123b6c0e18f010b1a3b1c23781691c9a38e432681af0e760c44333815f05c6052c2758ef914ce2f4c72a8e41136e2fb46738c31021715d43e041058a42050420d805f086a30ec079865d01fe0404081824d156e16145a281cb038213f43d7836b1801023e2c68aed0ade319c43f807119a60b2445d88730342379c31b881b0012315c0488337123237f452c8bf11a6634ec2c881c30b7a0c4c33e80dd19ce18545c18df11c0e2d844a0865112f2001c76d8f011aba023a06ec9af10d21d045e087fb148e2f3432987ab14121bfc5ba408f8712070c7638bed0b5e390c5d783110cce057c171814b09d63be45338bd31c9a395203ec67d175101c603e8aed0012241443a8a23000e2c8c517836900e216fc2078a4301ba0144047846f055903760048875145e103c0a08007086a01c43f08741055616f4492867d12f2241459182d902fe054c120810507ae0f741e380dd15a21ccc1a58181030a033a082c0f301fe0414085808f0bca0ebc3d4857507c229e423a4241801221d4517840f0282001c21a85bd0fc21d04492867d12f224145918241057a040408183d707ba2b4460b84fd0aea2eea156c9050aea04e40a184750a0a29e2104c00707123b6c780858d1d8e3934225873b04110aae14085c680fb15d400485bd120a2c8c43a8a23135e01f433e897913a101f63a0858f0fc224142ff89930d122b643ff8799133601f42af42a98b1e000c237854b08161e34423864e80fb14144c04055852e015403e4285968a1f520b4c05f0a422bd42b9818905620a5c55b858509fa05a441b87af0baa2552104cdf106222d843338e4102be39541718bd3041109c6226843310a109860e18b9084a3052c1854241848203e209dce5502762c9208ec1c30239023e219857315ea023a120c2810b8d082e0af8ef904160c2a117c1ff1619082e275814a84131c7c0a54207871207fa0fececf03f908166fe864117de2462101caed1bce207a0ffc8e90cd107f64748ee883f3396c73841ed9cb219520dbce591ce106ae45b86308017002c31841a38c5a18c20d0c8b70c5d0646005862e82fb18b4317417b9e5a19ba0b5cf2d0c4d0596796862482bf3cbc337414d9e5e189a0a5cf2f0c4904ae09584248287) (q (ReplayFast.packedGroup 6 0x4842e382d70eee1732013c521004d01fe2ab85490f8d009e0038027012e05a43ab8ab304ce04cc03f80810ff60e0409082d715da28ec2d3818313b21c040ee87a281032acc3ab8169000e009c04b8267026601fc02f82d9050212ac33d867d15da0b5c51d8895110e060c3e0891b0f4901fe003807b0afe083a013c05f0eae025c05585790b5a051c2218303068a09bc1368263123a009c2a480810555009e22181470af2146c22288cd010a02bc25684a705e601fc2118409108a009c59f43458306114c3e340ab812e05a43ab8ab3068a0d4c2c1891b0b85020604080ab08450aae155885686a7017c3ab889b06a61fec255435386a625921a2c16912362acc3ab81690cf619f416b85c882d32acc3ab816908360bfc1de85ad0afe2dc449184ef05e2113400e802109962cd20b4c57f0eae2acc0b489cb09de2d8c4318aa315d905a60b4809707fa1d5c559813709861c2c26c84c316c611340a384a1068913661338211097d130e3ab8ab309de11341d4804688a714d42a4808282ef02040bb437184de0dc21f8caeb0ff612aa1d9c2db0be230b44c58b90854f1e5439241778156083a026c30902ee01320d5c30d0e122c5468f82a7034906760d581a10b22347c16d403f84ce0c1c01d86b5108a1a64367803f0339064e133803b032621121cdc0ff0076099c4418845080e21221afcaeb0fce247219fc09301fa034219ec51108620cf45aa889d13810cf62188b5510d61df4424431987fa0342153c00719c9093e3ce8aea81d315d436d408f811e02fc57440df94ca030c3cf4007800e2baa064c0df01d20322115c575054d082e53383b282872bb4575800715d20ed421c8acb0e9a217c3e58a470b5a050c5768aeb000e2ba41da85ad0a5a078453282671872293c01a8c07167611ba0a1cbc10ff62acc2e386ed04de30fc27980ef137a093c26183090b7102260448aeb000e2ba43fd874115da082c115808915d6001c57487fb0e822bb42e3898f0736050c3f18bad067d082e105886902420cf456485c7131e0e041cd814307b22624219835f08ce292c2b98319008629721afc7e30ff61414529882f04fe1d943b3885a81df292c077433f95d20cf43fd8a4709b2294c417883511821d243608bb484572bac0038ae901122bb457587fb0e82291c0a185c707361f8c11540ef86ee15cc077422b8cfa19ec4d7885d17821d0430d880905be194c3d58aad14120dec549408995d6001c5748aed011221a444683130cfa29844e840ef88ce2e8a044c0ef0a26163c279843909c22bac0038ae90b5a0bfc20d888510522c640b88a4f073600f41f8847d10ee09d455d89e50f8e114c115808881df2bb457580ef135e21744828999000e2ba43e58a9f111a19f427589d081df2bac00384e10e82171c5d6826f14960ff45b38aed15d203bc5758741095619ec34185c70fc61f744c784430b1e26bc42e8acb06be15cc279846f05621a5c49686ab067e23d4557837b168113ee41e8649165d0d966f3836489db19ec33e88c1096a20c444c44e189c2144c221858f15d6001c57488010502106c01e874508f91386576885d15d6001c57487cb09c2266444683130cfa2744275c2eb0d46093a270c5ad0886163c47843b3829a1f141d944d5829a0ece1d984d489bb1d0448b412b954204aa26ccae90ff62f043958332840f136c10344d788a22ebc4a989870cce299c0af83b109ab052c17140dd98ae0372269ca8f0c02302a082c10510b1133e199829910b600141978ada868b0d141a4849285730d2415c44bb8d222a840fb8ae9148e20ec5508743100e183446f83410bf629c437684bb044e2ad455689a306f5132648d88c11095130e4848a9115de0d045e687850c0e183412781f7052a2b0c20f44bb8c8625d44a344b78e422bb2095c6b30fc204aa259c7ab18822bba064c0c915f512be26b849688b71e0c22d430b92a60c2a24cc4db035e254c39d8987084f3b6c1c480a0836f26bc419413b9c7206bc3e98e390e7606dc09d8426891311bc56b447d82920ae223ac0ff01fa0ac2239c5290fe21ca2230c1a719ca2ba4448845c88bf319c4c28ce515d2187422ec2e5104e2c52193c94f064e216a22dc7bf0dc21c9222bc98708ab16345d74453858a0bf21b9cdfd17a20dca225c3891ded1126520863b084901f64f1807c832310f40c8444185da064221ec26111b110965198b5b136a244a098c131052d027e4c38b57013d10862c6873a8793261c1e443e18f8a261c5ab895307c1081e39d820687930c8c1e443739bfa0dcc1ba8bef0fa5104e6fe8b2908250db647f87d286171cec72a898711161082103c953130e02820ffc4f9186d07f62c6836c8143299c0ff80a082f73b1c0fe40a182f60ec405041fd83fa081c0af830b02960e241d8442194ce1f141f0cef7013b19ac04e83e088272f3c5f7836486f30d645f7835a813f0c8c04f42e1979e0d640fc898714ce0ec41bc8e5512a6199c1cc830b07463bdc17087c487c30e8c1cc82e287bb12d417a43b39dee0eca1eace4d06f10f3e4e88b1685eb24c417a409f8cd6027a1e4cb570cd6057c171814b07120ec2020cd1f008109061208aea84c318a413081a68777261443f8c2e813b3bec04e43b39df613ea0b5cef902d5053677c814c87633be404e43ad9da23b8a1d5cdf312410e8e78085a082bf) (ReplayFast.packedGroup 6 0x21c2738201079a0e7405781270b2906a60178af10112099c2d68905010e00fc04681cd14ca13cc21c879f0d1e08940e6802f15e2022421c879f0d1e15d40b185ad011a2ba409c80e904ce24140438173149e1b3c5878ac10002121457687590d0e22f41c087fb0352083c13f8acf14fd08962738201073a049c3d688bd15d9049e04480e915d2079c28b87fb16e6049a100c47f05a50736576808d15d20c4c446867d1811067e1238093055502be01d80ff108900be0468ae9120a00bc55985710eae0e04057402f810e00fc0468ae90b5a00bc1e6839d073e155405887570cb20e045e18a650ed60734583402f920a023457487570ff600bc25541718dc6174a0b4c1391049021e0438af10eae023457487fb02d226342554169810e2bc448d80771566258c114808d15d21d5c4eb88c107e102b655b844f0579021e043817102e6023457480890b5a03a4367800102d227cc4608c39015905a6043808901d21b3c0008439149e023457487fb0b5a0afc11582d30eb22adc2558af70f3502b63608168810f022413385ad007e021c1008a6509e615d407481390872058c273823d079a0e741128035033e141c0568844847b10e42d6847f05a5089621c857509e604e41498b3f090508061008aec810f021c48d89cb151a22e2043c91b0eae023457485ad007e13cc21a843909ce0c3c1f8868f13120cf41e6852d010e2bb210cc39b052d05a63ab8ab30f3504b60b98812807f00fc57886d107c60f7c411403f807e0f7c0468ae915da04c43ab8087956621f43fd83550d822664264403f8cba021c0468ae90ff6099c1e88b73025a2dcc32e83df011a2ba422184690da212ac4c7869917920a7c0a988c1047a00fa096c50d141a113419f84ff017a1e4c07f8b06810f1d641f1830707be0c2404389a70eae0e92038c1530bf100fe1e88267067e00fc13382ff15da218c1e883df0bba210c1c388e50cba0f8c1848b7307b602f42c3864b10620bc422684690da20cec34c807102d204b404482188263078c3f240bd89fe185a058c4f704d10236003826702de089457880b1027213cc2ba843911e6058c535808d066a02f4098408d844a2bc421c800701d216b435b8acc80e3023403888bc857b110c2ad40b1920a02c4576884b13322bb2112c2250cfa19ec00382bd0b5a2b2c07488c1053e2b3215ec91b05ae2142112caed0625080648280b1062501b600d8021004601b20e6c0ff01fa27042bd861682c713cc09c86950f2502c64c88aed144e058c4c4853702b62bac33d84b50162229c57340b195da2624575867b132214dc0ad84b51076289c1e185f30bae1fbc4ba89ac810b19ec33e84b50dd6175c274402f95d619ec33e82d70cf216b422180890aea02dc29681cd15661d5c5408a89057a099c3c9813909e6103406f804b09360cbc58383d1078e0fdc3a580850a922d1411a8423016200bc079408595d62ba43fd85c7011203a42d687a703ce145c00080b31182235456e82e70f4608041128084857b2bac33d867d05ae1d5c5658ba711821a841d741cd951a2acc0e642b198ce206c08e42ab8b360aac107406f80de1dec2cd82ab8b061d642e1426d97fa1f0212ccb770b9d095e2908314847b1fd438d81b683bb2ba43fd865906fe10420e6c757102d072e485890703930f7408d8867031f1bcc36c4183908608320c0c34117ed05de35f87b90f4505a64b882b3178e0cca0a2c869028904f655b8ab303a504ce57481d3156e1fec3fa81ca824f2ba452387f50b661cba054c8df115e22a445a83db12ea063a041c043108902065248ab516f501fe14a89310cb21edc199865912d2307c2c189510c7a133a03bcaf1156615c2039c07315e101d62f8834a80e72acc61440279aba02040138ae90ff633943ab8b8b07fa01cc68f809705da049c1f883710afe315c5bb8083034e17c426f8b5300ea01cc0138ae90eae1fec04b8371156615fc0c1808300ee01fc1f886631212172203ac61d083610940d680a90916026c03a878900b20ca2054c02715d21fec04b875706e22acc2bf8183010601dc03f80810cca347c73b8b8b004200746998b330c320eac0548e7712462d8c6f3859709f23b1c1b283d512a6109c4c38e4d084102a62b885c305e21e944eb8ec7166a04dc0548aed1bce105c10784f904b20d941ea890f12a607242138867130e174c0fc83cb03fd049e0408073012e0ff40138ae90eae2acc5d68b711246106427782f1015615fc226831902ee01dc0c181370202040c23c85db04ae1faa039c133089a02040138ae90ff61d5c5598ab10afa1284039844d13962dbc0138ae915da0ddc20b89d7023221b40ad8ba1148a260c2508aed0102009c57487fb0eae2acc5cb85731772150c2b687c70d1e054c0c085ce80e70b5c14e81cd038e2e5c09185530a86049c03987c682672bb4040802715d21fec3ab8133027a046c08c816907260ff417f85ad08360fba0b4ca1d0b8e0af45cb826f082e1534077413d810204cc1c9802715d2008400e85730866134c15883f516c504ce3ab8ab3097d048611e8492815f048416b40ab84de2472040c02715d21fec3ab8ab30156022404040ab8eae009c57480ab13aa275c46083f081571d5c0138ae90ff60dc404b8ab30eae15fc041818300ee01fc5064085827a0b44280407780f601dc10740818702))) (q (ReplayFast.packedGroup 6 0x190402f89cb07123b1c4eb89d514ea113476d8e770c66103c62b84950c7e39342a186190b5e0b82038c00d15da217c02f844d00e2127c3e0838f15d2099c085805f1396113424f80b90ad9042e20585850b160034576885f00be11344e5849f0f820e3c574801f14d229cc21a813900f215b4142868f054a212407b8407006a20dc067410999ce098204ece4d022207b4185407184ce0a5c0eb800d021e347c02f89cb1d8e275c4ea8a6f14d229d4539844d1db6016c6fe8aed1bce03cc6ae8e770fd2085c71c80710006217c1b48a2f15d2103c1cd883517320acc0c381be80e3334c44982db0c66319c1648b1716a61bdc6ae8d1f11260b6c62b830d162e2d4c52c856f1a6606741c18641027218cc6338bf50736109434788350fa6277c56a81fd164a0d9c177895308aa339c4df8987063a2d5c04e405f88662bb4006889f15d2217c02f810915da003444f8ae900be079442f879100e104262a5810b103901c60038903107e127c084405f801a2bb442f857500be127c3e08a1280bf2bb4006857510be053c5768aeb001a227c574800710be1e4409c85750eae2acc13384a1021201ac2a480eb001a017c521878d09422bb4575889f15d2001c42f8791027215d43ab8ab304ce07d420b8a2b02362cb45a38297006a1a3c049877b01ee02cc0938781091a2a140388a4c829f1f045094109852e2d9408d405f95da00342d3405b8866017c574800700b6008c00f80f30312150c2a3841b07ca0bec18080f680bf016c576800d10be10cc1c7849f0f8203cc20d843300b6008c012801f0a6a0ae429c405b829e2bac3ab8ab315da003442f857502e2099c00385750272016c575875715da003402f81090d3e28bc1fd89d70c650426003800d01d21cd421f8aeb0eae2bb442f80930a4203dc162800101b20a5c319811b13ae2a9202fc0f315d61ff400380e90e6a10fc09c85750eae1cb43d6821103ca152457f834f069a1c341cb405b8836017c02d805f01e6106c00380e90e6a10fc21a852101ee08c4162814105f605e406c835d0a860a5c1b7810882e32ba43fd80ab0866227c523838f14e629a409a87c1081a04e45af80ef065e1a3c583839b134a0a5c42481d91676003c52687b50681021e0a38b9f010e0a5a0a7caeb0eae2acc075414385021ff420d805f172904fe3bd82ce82632bac3ab85c680572bac331802a813b0eb4225809c824f2bac559875716b9047e726858d1639046e01d8b2c81e72bac08d867b001a19f416b84330aea03cc2508aed0f822252079caeb023619ec006867d05ae03cc5748c2481e7046c4c88aeb0cf6003433e82d70eae09040448575023e0cbc079828116260dc45768791024e0f1c098884481e72bac006811b0eae19ec33e82d7121209044c48991023e0cbc2008a89150a2acc4c680f300a20a5c031813f078e0cfc133413f81ea19744c0896312de24cc5088a1304e6229c20b8505049e07540218b2c81e72bac3ab867b0cfa0b5c20089911312263407980f913660f1c32e88451302010c4998a11114e1782098c33f0ec1049e09c805b052e00ec0ba86a8823f127c08d8aeb0cf6003433e82d7086615d457687c11129046e576831281ef03a4118829281d72a344e58b5c810f1974043400d801a16b4017c00715c203a4566400d95d6003401740df937a26bc1f2400d81be003457487fb0eae2acc53284a315da291c5d387b50682217c37c8b0a81bf2bac4e58757151a2acc5ae40c78612076a058c39f03c502be57587570ff612aa026c30506690036006802f95d60bfc22185ad005e13cc15b8254805729d42b0400d807e16b4006841507ee0fa4026400d801a2bac574888503ca163c22185ad015e091412182490aea1e9c05b87eb13ce0e7c4f68713088e291c60e849502a6053c111821f099a1a6414984e7005603e41978aed01720ed423d40af828607942ba8423027101360f08309066a04c2006c5ad001a004400b8c38801b2b842d6804d001a30e2026c00703ca054428a858f088616b428486990526139c02680c7017610ac2ba8458811b1884190408781fe228a01fcaeb005e2bc405785ad079a02c41ce83d7024e06a42c180870cba00fc0468ae90cb6037c03080eb05360c14523887103b903ae01f80870cba00bc57881a90b06049c05783d7073a16b41e680b10cb6037c030808d15d20cd405283c5148d037e57884430b5a04b407b80f1167e0404081855f0ad6111c075846309cd02be0178af1087200bc57880870cba11a405781a90b0616b418d8ac109a229b406f802f15e2079c093803f011a2ba40008b3f05fa204c0308a4710e1037e0468ae90ff605c40468ae90ff61b04255808d15d21fec0e887a3023e046c0178af10b8e06a40578a9b027e022448289891322037a0b8c8c10955049e0d480af153604fc2c1802f15e202242d68905010e19740468ae902e6293c23486cf08da000456084d114da1fec4e483810b8e26244c8867b11821b043d181d101bf12d4110875d05ea27ac3528501167a1fcc52e832505d210bc13540af8352160c0178af1011216b40468ae901d210e43cf868f015e293c3678ac109a229b40008aed13321fec4e485c71322230414486c10f460a1c1108945154e0ffc280868102e102be0178af1011210e406f803f0b5a0234279813914ca06a42c18267120a) (q (ReplayFast.packedGroup 6 0x1d04576800715d2217c3e580a302aa0b7c3a484d1048a257c4b08a31065501ee01b858f088603ca01bc97f006e2bb40518b69048a0d04575800715d2291c42f87cb100e07dc4d0403781462da45758c15000e2ba45768563006e01ec523885f00ae06243a8837b100e03e40b0895712b62372058cbcf0841028e576800715d203bc5758137148e04d41fe8c15051609bc051844d1496306c2c1819881472bac077800715d20a2c60a87fb0afa044c1088aed148e1d4442f83fd113e01dc03989db01461dcc53181cd137a172c1bd88d70c1a02c2089c0ef15d607ec089429b8b1a0dd20a7c03f1ced03be0038ae9029e2bac576843304120d9c20b828b04de03ba0a7caeb000e2ba4576844305361d043fd85ad07260ff42ee8573029d0a6e0038a4715d101f6763807c817f001c05f8ae8852322cc4e9428f8ebe03a43bf428b800e13745744289938a057a0a7c14f102a1b9c3768c3e83f7029c02d81fa850f24ec23e41fb918207ea0b6c16d184109fe1888e550b4a057a13bcd5d148109ce26382c310c909b61368a1484d707944a6424f88ae109a0fdc31315d900e62bf803901a21dec006416b875a0e240fd414d95da001c25d414b85220a3c127402f8b5a00ba02bc9a300ad04960a5814d02d502b64cc812480df2adc2c787a080d301a4037400b8422002c0564269885e0c9a07bc00701ed095634d8aec81031ffc04041f783ee2bb2126c32d16d104b6184812c82c305845764249842215c2122caef15d9090e5eb8aec822702240894021804a008447b8019003a25fc28a81470862128438e8493156e0d8c12185830b85090e065804684830864084423d89e611d443540a9916602a211cc36915d908be1b48aec8457217c5178a14844b22fc154421984220862090c121092d01066728ae911220102111ca6702bf199c0af83b10297052c171417b930e198404f852502f508860f38334843f0e8428e4219826215c210bcce715d2001c405416599ce2ba40038d1f05d9052e0b2800b029500b60168af081d703ac5784027804e2bc2105c00b041502be0578af08267002c099421195662bc2100c00b09ad07ee00584d4820b0414578409f8016027a0fac00b079107b600583ce809f002c027414d801605320afc00b02bd05ee005817a83c7242457841e1801608ba0eec1fb15e1076e0058af883b30b3457841d38016074a0ebca8d15e1075600584bc83a3002c22741cd8eb62bc20e2c00b0dbd07064018af0837f1d5c57841bb8016208a0d4c90915e1068e00583a483130bac578404b80962bc20bbc00b13a105d600585c082e729f4578417195c62bc20a7c00b158104de1da8af08263198c5784127801623b2087c85915e104263e78af081f31a8c57840f380160b4a05dc4c515e102e6005855e816308e457840a793aa2bc2051ca8715e102765428af080f72abc578407192222bc2033c9cb15e1017e005855c80b7275c5784051828220dc422402d951228b43f385d0801f0a94240400d8afe21ba005c00d00be15d40058a6914e61134576885f001e003400581e500be15d42c7844d15da217c003815104f2050431a806700a20da4517840f017612541978297005a16ac42281c515750146005815103ca163c13c806700be272c2ba80070c6a02c42268aed10be099c085849f08de1f3453b887b0235003e5748a47071e04d45af87c104ce04e45cc80c307361f0c007402b9c7207f422a89bf07c1002e2ba8d33001a017c4e583891d8e275c4ea8a751db6016c6fe8aed0ade379c0798d5d1cee002c497802b011e0da43198d1f19ce042462b8c6710aa0bb458b87090c3a0d445a9834b1482186452c87d30b5e104c1bc809c8057002c011801b00be272c4eb89d514ea00ac133813901261dec06d820f00ca094c028800b0056099c02f81390126083c3bd82a314de29d42268aed10be2bac3fd8a4702ee04fc3c0813506822e64526405195d210d43198955083a10541268afa8057016c6fe8aed0ade379c0798d5d1a66334c449819d07061904497800d00be272c1c48ec7089a3b6c5758e77000e164415a8ae919ca236458b87fb148e00ac0d28b5318ae04c409a8c6708ba296413780ef148238e43e981af164a0272005cd33001a017c4e583891d8e113476d805b1bfa2bb442f856f1bce03cc5758d5d1cee0144003808f0b220ad45748ce519a6002c46c8b170ff6291c1c7802b07062d4c62b8131026a319c3208a5904de03bc40d84611c7229040d787d303fa2c944a984550cce261c53383b107320b8c1d18ef70f8a26fc2d78bed171a28da028c00d00be272c5348a73089a2bb4038854900a20da41be8ae90f1a01ec2a9855901e62f74237849f09420cbc24e8141086a099c0e08713110609dc0f8828a80f7102c24a81470ada1a3c05c821880a301c42a981e90a921564006805f1396275c4ea8a6914ea29cc226805b15da217c079810f04ce10d403d810b0936127c2378633065e01440a08ba517ba0e2c389838d04ee029c05180f8821f2ba4523838f16be1f04347839b08dd042e205856d016602e444787cc80f7099c25080470376102c05980f7111e1ec2038cd1f00be113457680710cca04dc25084230f8201ec6f3805b1bfa03cc6ae8d33001a2bb442f838f02121c2452087d319ce0bb458b8b5314b22ba42b781a30706) (ReplayFast.packedGroup 6 0x25bc4b9814b1406174457e40099bce315c314819d1aba0e0c48c80891a3e2bb457581071036319c08e87090b1a393476d899910d237f4117856f012a01544468a5915d2339c14d87d7001218fc5208ec70c321f4c20985af0e760d6c13f400980122bb202bcedb03e901465a280f28093003c00380e90a4208c413380490e6a1e245a880f7058a1abc150846b08ca046c003813909e203642a08bf88093001c0078abd15da03a411887350f1203dc19a86af08d62cb40218145046205e2007c00700d210cc576857500d6015c2c68edb02ee34cc21a802f1bce347c669889305b606846ae838307123b1c0e1830d035617c45a98919011a39dc07780391c72003c07d80ed022e06c452081af040207fc30c836705ed003e00380690aea10cc03580ef086a03a41338139001e03bc04f806b00d210d400380e9086615d41338139003e046c01d84fd00922d14079810b093a0342007c46f050a0a5c085800f0b0a2d1407b83f7006a0142024c3f70092033a01cc2670272025c1fe803881df023473b80071bce347c669889305b606846ae8383061a17c45a98919038601a40bb8d330356247c2c68edb005e10cc2ba83891d8e19940238a41122a393414d895302be299c4c3873b035e38e4477828e811b334c186800700d210cc576857500d6015c2c68edb02ee34cc0178d5d15d60e2476381c31a3e21a44cc810718ce2fd40a08425166603bc40d80071bce347c669889305b606841c18c57061a17c45a98919086a099c09c86a914ba2f6c27e8e39036206bc30c845103fe1154188815f14ce0234177838e81df00ec2448b3c813f001c03484330aea01ac21a80e90462099c09c839d066a223c01a8bf3032e05b42378285037a042c5a2858507ee0142035c00700d215d4133813900d6027c1108035027d027e0038267027201a42ba8093041e094c21a809f0b160ab41fb8267067d027e00380690272099c2ba806b02ee024c107806504a6006c0118a7f0eb2036c3bd843315d603cc068809f05021ff420a80f481c71ff432d806e81a316a421a8250813f2dd40a986ef03160fdc068406995d60d8c1338139042212fc053805b01c603bc319809f02de13cc0cd8007016e099c09c897f017a0aac12d873300d1027e0038de71a3e334c44982db034235741c18aeb042212fc053805b1d8e027c3198c670592070c5fa836b16a6246471c8425035e07ec73b8edb07121634726820681df038c049846f042203bc25f844d0f26160c0d485c281df35740038d1f19a62bac10884bf014e016c3198c6705922fd46f3889305b606841c185f116a624640fd8e77013e3b1c76d8e390712070c0038d1f084a06bc2c68e4d040d038e5758211097e07ec73b805b014e027c71c80071bce347c669889305b606846ae838315da3b1c0e1811b15be105c3198c67059217c45a9891910be0e3c6738bb3084a06bc2c6845109c6254c0ff824e813f099c04b83fd0a462bac0ec809704ce08440668aed01460ff404f841710be2ddc2e9409f95d607640038267042212fc22681390afe1eec1ab877b013d0336494893d0b85028e49589430b85027e1fe82670ce502463c08b3c80d3001c0498069055601944aa40618f022f8202bc4170f82046c2374037908e27ba019c033006e16b45758c1516d2066201bc00715d62ba45768a4710be169c01b880110c22224338867503de0a54114868d0d7500de0038aed15d2217c5238a15144200dc6ae8aed000e2ba41b48cd31036315c67280a300ae2364633809116a615bc6fe81290c82082471c80891cee16340bb8d330b2211845208edb03e6038c59287d31bcd015e0038ce504c100ce0038ce504c2028c019800715da015c67288d900c23b6c726858d0182022473b8e391aba15bc6fe838903da2d4c10281f306e61cec04f811f164a1f4c6f3405798ae35740038ae9019a03bc2db8ae5148201840148cd30f062e2c5758aed0866217c3e580a301f2001c57480cd01de16dc03080290f06291c5758aed0866028c02b885f0c1e20040ab8785054623843a080630966140c23940f998ce206c1728d3304ce049c3fd87410a06160c25984cf08b50336576800715d200cc42f8aeb148e339407c860f099a195c0668843034a334c50b81ef031d03e60038ce518ae1872077c0611aba16445208b1503c234ca071cec707120802060c00719ca064203dc389044501860038ae900662bb442f8a47142a288401bcaeb000e2ba460a875101462da45768057148e25fc0e0833706f6201c2828161134100ce01b8aeb000e2ba40198177178100ce576800715d200dc42f87cb15d6028c02b8a47088603bc01b807b043e0e7c527858f0886028c576800715d2217c3e58333086a13cc0f583350d3200d4096803309ce018456282a30c860914121846f0b060934134856d081a101c05680cb052e105407184910182033c10e836104ca111a077c7fb00c603bc5758063000e2ba43fd8aed10be291c051821f01f2087c575800715d22bb442f87cb01461d043fd814d09e6110c030812d066a04bc08982210965044e10f844315da001c574885f0f96291c0518c3f05322c2c4de88350946095423c8471015a14c406584ae81f313d456287850bf609142f288e1044e2a62077c0ef158a30fc14c860d1356107c41a880f04aa2f7c45040ef95d6)))) (q (q (ReplayFast.packedGroup 6 0x960128839149e0aba012c4f3006a2ba45238aeb10be110c00a8023004a007c2d680330f9603a45638267054a145c14f80a503ce0f145d5860d00fd00d601a83070612110c2d68ae1066a068a01ac5ad0e9500562198267012e0ff42918aed0ade35746f3806d19a6224c0ba8d33033a0e0c02e8dfd0c8200cc68f82db012e01c4575801b006a020c51383fd04ce217c41d825911ca2c846168b5314b2033c726857907261fa41478139086a2b1c59f8015076e083c27e805301e603842d48836810715e45d1828f008d017601a80970af22bac038800900360e4c1fe805d07da0d2417d8b3f0106099c0388aed10be025c1fe8a27107609644598b4c81072e8c216808c802b162c2c28de7002a2bac0388009002e048c6fe8a5900da099c576885f0ade3b6c04b8e7700360e4c1fe80290a821f4c1f380b1016a261c191807b144e20ec21a8ac709fa20dc04880d680db2bac038801b0af22bb442f803508660304036817700aa2c846998a2f0ade379c76d8d5d01062ba46738165042e001c0a08c2d07062d4c48c808f0b46103c17987e9167e1504205849505823042047c0071a3e39346f38aeb001239dc1c983fd1aba07541f5870b01ce37f46338a590776033c47c87d3016205ec08f86ad06b1020e038822e80db0ff404b8aed016601c442f808315d605dc02a80c1164234cc517856f1bce3b6c0048e771aba0d9c1be808f19ce059410b88ab1166229c68f8c2d070637f45a9864114b2033c03687d31482098438440c180e22bb442f8aeb02ee34cc51780550ade379c76d8097001239dc1fe8d5d01fe020c46f80b30fae0d9c1be808f19ce059445588b3114e347c1308c2d1bfa01d43848b53148229643e9809f00db2bb442f856f1c9a02c44c381f50646047c03d8b250a6e01b449483da8167010c069408395da28bc04186fa81132bac3ac893101722adc0c1403587fa00d42144071807e16b41c983fd018e0f9c1838439038901b620189370709016602c80f0801b006c044806d089a04e400780071a3e3b1c05980c1031a04d46f3805500e21e3467381b3028e0544006858d1c722c8431482db034209842f886371a661c2417c8919001239dc72682770931030600d808908de01b4226813908f2160c4bf810c8167006c044846f00da113409c800f030e061423b868f15da08ac517878d0166223c14e86b517c6230c16a40b3854a02cc06c8296811301b4007807115da1134044818710be00ec07f8ba5108a239c46182bb0d1e25fc025810c811308ac3c6885f145e00ec07f8ba504be211447381dd118623ea038c00f07722bb2036c1bf042212fa004c00903f601c403b4069952a211202bc9bf00ad01961b18211021204c425f406181262e6a029ca2713290146033899700e5006e2338e3900a201b45768edb04ce024c02980fd1c9a006c513883b10be018200dcde71a3e319c43f82db02fa35741c182670126215407e858d0046006c763800904d604e42ba87ad1cee34cc1078c2d00ca2d4c48c84db12a601ec4c3873b0dee06bc20d8a4100522554034407b9d8e01ea036c4671c72014401980530112106c07e843300da163c49d83bf04ea08ec13e87c7157601741a18347091901b6726858d00a601440448de71aba03041c18aed18ce001c4c28ce511b207b45a9891909b60e245748edb1cee2b9407e892f054634cc5e08c5708be29040d7873b130e19840af8a671d8e20ec1a082c70126099c3c04053930625fc133805106c61a7409c8ec71a3e319c43f82db02fa379c42a8e4d125e16341088249033e07ec6998e77185a18dc6ae8b531232315c233811d1c721c24520849880a301444bf824080a31ff4028800700662ba4062805280a315d413380930cb61ff4011801b00da1cb4219843501d204e406d80790b8a083c3bd875916ea01bc129815301da01443fe826700da17145ba86c1042a12aa028cae90dde0354435803500a103b61338001052600d409f406d83ca01b2068c1af08a1033e726829a813f2f3c0fe4045803e09e41978044812b1fec2fa408d84ce04e410d406989ca1c22028c3f7066a0142029caeb011a014c2ba84331c720ff41c886cb05161d0459f876901c602e2029caed15d610cc58c857510c219c433a81770e820a2c3b480e3017200a403483d91d8e3574669889300a6225c45d81ed16a60e2476d8e770b1a379c48c81af08a2254c0af8a67130e393439d408d95d6218460a8b69026216ea042c13904ce105c3e081df08dd01ae05c867f092d01a6576885e80bf1634228405183160142004c00910d22bb200ecce515d2138c15386188013022409c82670aea10cc00480930ef6007404480090aea04e41338093041e094c032877b15da2bac219858b020e21ac1e38abb12aa1f041c78ae8803b01a4435400980d62bb4004826702ee15d4219801d003e00ec042803b00062bac55b81b70626223407f867d07b2211400783d3079a2ba402f89e1148e1d645054085865e01a4067406b95da2664004857515d610cc23787c1071e2ba400783c310760b740358ab7120a26bc042831280d7102c42384ed062501a61e983cd01e5002604481771a66315c3148d1f05b62bac6ae838915da041c633881b023a07b45a9800915da2bac4828a2f17b226644348291044a288c4638a43105e17b44d689311266) (q (ReplayFast.packedGroup 6 0x40b94049800205c201ac001130500c6000810e805f000408440298002170a012c0011021007e00080ba803b000425f40178002027200ac00106c5004e000897e80230004033400b8002265a003c0010b85001600281550039001662b8c6719ca138c19c8528800300140088aeb15da00040078ae9148e217c219800b003615d43fd836704da1b14042846f0bf6025400188c90c1a233c35f81ef06660cac1ed400195da217c575800b145e01540038ae91612291c3fd83330002087c05486fb0dba17ec46488cf07b500060028aeb000210cc00580090836076a003c001000a2bac00380e9001600241188178800300145758aed000e03a4517885f0866002c5a88369094a2ba43c688b304621cd407b86fb0f12000416282a10bda1b8c49880d90286171a003c00515da28bc003836715d100460088ae9000a004c0058aeb0a42006c219857504621cd407b833500020bec40282c512620a84232848f01b204840a1806b156e106c043401380222ba4009800b086615d40244013800a2bb4513886d0bda1bec0058a15116500460028aed0411002e5768011000a002c3488aeb10be289c00f82dd042900460098cd30066347c0bb8d3300221c246ae8c67103600544898c570c250056002858d1aba00440bb80331a3e004c669889305b62c5c5a980750016005471c8dfd03e6114401281c315da379c2b787d3164a115400b84e30412339a012c00b000a2ba41e08024803f2bac0058005078205dc32d89bb0ffa1a442c68d5d002200cc68f801319a6224c16d8b1716a601d46998709002a38e46fe84ab0ea61d5449882cb0c16010c0188a9502ce21145ff840715da379c37b89130ec615bc06887d311be2c943eb84550c32005a009c00b000a2bac00f87fd0a6614ac00989cd181a08545c781190c160a0c16580431376196c034401f9aba00440bb80331a3e319c43f82db162e2d4c00a8e391a661c2400f8ce7000a315c30e844903e62bac76d8075001239dc726858d09b61cec0fa811f02b1009642f8aec803f00141b48aec8023007c002800b002209846738a470025007e633881b18ae0472008ccd30619002e40d8011005e00a4002801f0eb218a400884e515d6006c012846f00c610cc2ba80150ffa002c1308ce7148e183c2b68aed0196217c2058785051a038a017cc6718ae0472008c0331a3e18a416d83891db63b1c0088033004a00a400f88f900a900960198d1f02ee34cc01787090052007c3ac800507123b6c7638d5d04720594012801118ce290449a8d4704de07c4441402f8052001411c8ce704c100a60198d1f19a6224c16d800f003e00a41c48edb1d8e069c008401f95d6001476d80331d8e05dc69980151c72347c0048e771aba39342c6802f000a10cc2ba80b904722adc1c48edb1d8e05dc69980331a3e35740b2802518ce0834420801f0e12004452080550fad00be669800f034e224c38482db120201d45a984db12a601ec4c3873b0ded00960b28ce7000a16347268edb1d8e05dc00a8e390066347c57580091cee35741dd8b1700ea2d4c26d895300f6261c39d86f6803f339c1304017802a38e45758005001239dc2d7805680272bac299852b169a273443c8c0c802300142c68e4d002a38e40198d1f15d6002473b8d5d00ea17c426d8b5312a607cc144400582ee00140178ae880172bac3f385c6800b16b400282ff0a26110c01f801f0026005c3b54005805e00d401980250da21d646728edb1a3e34cc00285ad1aba053c1338a470712002c2d98629034e0ecc3848b53009a23e4520804f1105002e01a80250eb22bac3fd86d10b5a291c505803f002a2bb441d81e903ce145c008839d03a2002c06f83e7080e0b1c42f80630e6e30f41998653039e01bc4a38a9b0519013e0f88d46809b00542c68e4d1c721bdc39d8dfd15da15bc6ae80331a3e33942208de70706190426d89870646199c62b85b315d61fec50587d3164a217c08f8b5702d60c7c30f85af009a1a442db8ce51a661e5430c8b330c3a2b4c0e583f30391013637a8bcd137a02b201ac033004a2cdc3ac80150b1a38e47268dfd15da15bc6ae8d1f19ca11046f383830c82136c2218edb15d61fec69980051d8e0e240a78793080a291c4a984a31416199c01a8aed0066347c67282ed0b1a393469985b3066601344c3873b0dee2d4c616879503022b52026c3891db616347268dfd15da15bc0198d1f19ca11046f383830c82136c76389530cce082c42f811f16162c943ca81a706d900d6669802911261f4c1d98b2516a6047c72a813b17a6082a012c02515da110c0198aeb0ff600142d6857503762eac1cf839d04ce04e4279806100f2293c42f8a470e2e00d409e8aed10762bac25b813306662e244a5884f13d22c2a01ac1950a2d00962d6803303760e741cf844303a615d41338793149e08d42438c07087500162ba80050872058a00fc04d107100160bb803515d2110c57587fb15da20ec01f85ad0d2213cc01284f315d600d457480150d2234cc2218de715da38e4011801f0962339401f8e770222247c00285ad1aba2c2402a85b70116315c3eb8edb0256069c0c8843d185a347c074838316a615d45638709123239341528a4109b61b3c0d7873b130e0c8c33382af1bfa1f4c592811f16ae013c18f861f0b5e1864599861d0d9a072404481cb1609) (ReplayFast.packedGroup 5 0x35740288c6718ae0ac440d800500d6005e43f88bb18ae347c02085f109be2d4c0048e4d0b1a3b1c0d6806f1bcd004631c8000801f05a400040099cee001e0048aea80072f3c04f8b2512a607e44c3806c80032bac000800319ca0144007400580a20032001caeb002a000c005806280072bac000800f15d21fec0028431027213cc1338aed000e000c4418a4b0076064c2608099134a0064347801f05ce1afc199400795d6001400a8431027213cc003868f009a018a003c07715d6005400080050022007402d8aed134a003c574807b04ce005c00385830c2e2cec0218a0f140a174a00cc015009a018a00bc03102ba056c50285d28023099c19f86170b0602240034005806a34cc0008cd3112606746ae830d11762c5c5a9831715d6002473b801500ee014402d8ec71db600740078389089a021c0dc8633035a004400280270071001671c8005075613ec02f895300da261c0fc81ff1bcd004603b8aeb002a004c0148583006a347c62b8d3300a20004007805b003a021c319881b18ce0fe46ae8cd311260c3445d8b1716a6067418b81b9035a0024574844d071204e476d8ec71cee37f45238bd1026a012c2068479018600e44d48e3902b2104c2d78b290055001668f8c571036319c1fc800515d100060008011011e357469980bf0122347c3848a410892005c56f8b2100a9005e6728684800302fc03b8aeb002a0044000801d15d2004c003801700921f7c576835f145e283c37180810fa100060088aeb000200640478c6710fe347c16d8e39001239dc00a8d5d00ee3b6c1c4808501223b1c58b807516a607cc576805f0ade254c00c8dfd001239dc6f387d3164a07e44c3811f0cce2d5c092808500f900466ae808f18ce21fc575809111762c5c5a980011c72379c02880bf1a3e137c48c858d1036315c7268ec715d6002473b8d5d00de0104006400180022bac04a801100ba01ca000caeb00ee0054045808d00b601c40308aed145e2bac04e80010059027600a822b10be28f452185e30296238457e4011802202561fe80970afe10c411e409198ae0ac2047c013005d016e02d801c805f2bac041802e807f162425c4009807e0022006c00100190196000806480a30004028408d80020332045c0010145022600081a880430004010405b8002016a043c001014d021600080ea8107000410c407f8002067a013c001004d01ce000807280f70004057407980020aaa03bc001042101c6000810480df000424c406d80020282035c001066101a600081e280cf00040bf406380020662030c0010a15017600081d680af000403b40538002071a027c0010219012e000804a809b))) (q (ReplayFast.packedGroup 4 0x7400082790862004c3c3874512ee26f40128001002e09e43a28787048e024c0118431016e004c55b801f108e3074064826300f204e2012c03707b5007e00082790026011414b87870e8a25dc0da4015802a319c009802e803b13cc56f8024802b2bac03b8015003a007c63d8c79125e13fc08a8616803f005c6ae801e804b000428a843114b609ec14b401d8002005c03b813904ce004c03f801c803f315c020401d95d62b7c00a80770179003e00b800e8037092c00040199a3e005e0028032802337f4002caeb00ca0012003c08300f500160028431000a01a400a8007002a00140558010800f00d40008513000e000401e8237045a0a1a003c7db007a09742c18024800b00640008017000e38e4002828100a201a40a48ab700a6000420d8391042612a411980588033000401e801b002e001414b82570ff62ba200bc06904e1001e0348007089a015a003c001000e052411f800100d201440038149156e014c002828118ae0ac440d8c671876357400b40078002001400d803d052e095c3fd8ae8800b000400a801b007a01442378371000a38e41c8857f012e0c64080810300322cd420b800710c60c041ca827309521a2a003c007000200f459a841b16c60ef41d383a901ca011c14b8315007e166200cc0011c72026c21b88ee800b) (q (ReplayFast.packedGroup 2 0x33940d382ed0be201d45a98aed1bce15bc1dc8a590006334c3e9801b15d600646ae8a41000e0372000c005001e38e400a82030022001400c8009001e38e400a80011aba339417681a70be22d4c7638075107a017c4a981f9130e00247638edb0712299c033811f0f8900060008013005d0006575800f0042) (ReplayFast.packedGroup 1 0x15d60004009804e8003002c5758019000a0024008800107123b6c0078e391aba004c763800d15d2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400084000a080000080040010000000000000a00840100004202000a4000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400084000a080000080040010000000000000a00840100004202000a4000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400084000a080000080040010000000000000a00840100004202000a4000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [26, 29, 31, 45, 53, 58, 76, 86, 91, 101, 103, 156, 170, 183, 207, 213, 215, 230, 235, 250] 0x400084000a080000080040010000000000000a00840100004202000a4000000 hsat ?_ (by rfl)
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
    exact (j15.mp hpred)
  · change Q7.OrbitH7.ext p d 14 ≠ false
    have hv : Q7.OrbitH7.ext p d 14 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j19.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
  · change Q7.OrbitH7.ext p d 38 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j17.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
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
    exact (j11.mp hpred)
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
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j18.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 106 ≠ false
    have hv : Q7.OrbitH7.ext p d 106 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j16.mpr trivial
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
    exact (j8.mp hpred)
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
    exact (j6.mp hpred)

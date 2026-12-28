import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1d636c668cb)) (.fork (leaf 0xe21bc3384f) (leaf 0xc658523e))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1f63bc7586b)) (.fork (leaf 0x1ce2bc53827) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1b235c64859)) (.fork (leaf 0x19a2744680d) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x12620c09803)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0x105115) (leaf 0x1e234467891)) (.fork (leaf 0x1021e43a869) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1ea3545a875)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x11462126a))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x1da3ac568ab)) (leaf 0x1fe2fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1e23bc758e7)) (.fork (leaf 0x3542e8570ac1562884502a) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1aa2644a893) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xea1942a845)) (.fork (leaf 0x17e2ec4d83b) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x12622c41803) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x2023f47a8ed)) (.fork (leaf 0x1762dc59893) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1de39c53867)) (.fork (leaf 0x1822844e821) (leaf 0x12263d272))) (.fork (.fork (leaf 0xf21a432829) (leaf 0xb5d64234)) (leaf 0x1ca33462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 2 (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(low h 85 [86, 87, 81, 93, 69, 21] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 93 [95, 77, 29] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(inc h 1 5 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1a23346284d)) (.fork (leaf 0x2dc3b83f0700de1a83304e) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x15e2b45588b) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x1b634c4d85b)) (.fork (leaf 0x16224446889) (leaf 0x103e00260))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x15a29416825)) (.fork (leaf 0x1822e45a839) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ba35469895)) (.fork (leaf 0x1f61ec3585b) (leaf 0x1298a2))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x1fa3ec758db)) (.fork (leaf 0x1622b454831) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1ba2744a81d) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0x1b235c6a8d3)) (leaf 0x1a632c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xf21dc39837) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x18e19c23843) (leaf 0x1de33c5786f)) (.fork (leaf 0x1622bc5382f) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x202384688a1)) (.fork (leaf 0x1422644b889) (leaf 0x10e615428))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x17a2b44e88d)) (leaf 0x17a2ec5a83d)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1ee37c6b897)) (.fork (leaf 0x13623c45883) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x87)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x11d88a)) (leaf 0x1b232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 39, 119] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 92 [90, 96, 28] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 106 [105, 110, 74] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 51, 99] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(forced h 2 1 (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 31, 25] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1d633c6584b)) (.fork (leaf 0xfe1bc3582f) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x10a13d) (leaf 0x1f63ac5586b)) (.fork (leaf 0x1622a452889) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1f63746d85b)) (.fork (leaf 0x10d18f) (leaf 0x1308b0))) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1ae354698c3)) (.fork (leaf 0xfe1ec3983b) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1622bc54831) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1d239452865)) (.fork (leaf 0x1ba2744d88d) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xde1a433847) (leaf 0x1ea3946a8c5)) (leaf 0x202304588a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0880f) (leaf 0x1a233c4784f)) (.fork (leaf 0xfa1d439855) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1de3ac7386f)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x16a2744a815) (leaf 0x10c611266))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0x20238440861)) (.fork (leaf 0x1f62ec5583b) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x15224444809) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1722d452895) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1e23a4738e5)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x125e44274))) (.fork (.fork (leaf 0x1d61ec3786b) (leaf 0xb9d6c236)) (leaf 0x1ce35c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(bitC h 29 0 4 (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 71] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 93 [85, 125, 29] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 53 [55, 61, 117] (by decide)),(inc h 2 6 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1da3346284d)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1762bc558a3) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ba36c6689d)) (.fork (leaf 0x13625c49883) (leaf 0x106e06262))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x1622b41882d)) (.fork (leaf 0x17a2ec5589b) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1b235462855)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x10ea1b)) (.fork (leaf 0x16e2d4598a3) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1d239c718a7)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x11e635270))) (.fork (.fork (leaf 0xe21a433865) (leaf 0xb1d5c2b6)) (leaf 0x1ca334628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1e2344678cd)) (.fork (leaf 0x105177) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x2023c4688b1)) (.fork (leaf 0x15e29c4782f) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1d639c718a3)) (.fork (leaf 0x1b22e44c889) (leaf 0x11161b268))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x17a2ec4e89b)) (leaf 0x1fa2f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1c23646b8d5)) (.fork (leaf 0x15a2744688b) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x79072)) (.fork (leaf 0x17e2dc59897) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1f63b4758e3)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x12de54278))) (.fork (.fork (leaf 0xe21b43282d) (leaf 0xc2d7e23c)) (leaf 0x3a06c0d019231862048))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 93 [94, 85, 77] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(prev h 0 4 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(bitC h 58 0 2 (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 91 [89, 95, 75] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 54 [56, 50, 22] (by decide)),(inc h 5 3 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1d633c658c3)) (.fork (leaf 0xde1ac3384f) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1f63ac7186b)) (.fork (leaf 0x15229c52889) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x105125) (leaf 0x1b23544c859)) (.fork (leaf 0x19e2bc4888f) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x102159) (leaf 0x1322240c809)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1e2344668c9)) (.fork (leaf 0xfa1ec3983b) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1e22c4578ad) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x13a26c4a88d) (leaf 0x11562326a))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x1722dc5a8b3)) (leaf 0x1161bf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1a233c6388f)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x124898))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1e23bc678af)) (.fork (leaf 0x1da2c4568a5) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x16a2744c895) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x1a233c2884f)) (.fork (leaf 0x1762cc4d83b) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1b235c69897)) (.fork (leaf 0x18624c41803) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x2023fc7d8df)) (.fork (leaf 0x1ea2f45a8b3) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x16629451883) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0xb7d68236)) (leaf 0x1ae324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 2 (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(bitC h 43 0 0 (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(bitC h 30 1 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 93 [89, 77, 29] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(up h 90 [89, 94, 122] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(inc h 2 2 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1da3446688d)) (.fork (leaf 0x10a16f) (leaf 0x122814))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1d62b4558a3) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1a22c448889) (leaf 0x105603262))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x620bc1682b)) (.fork (leaf 0x1722d44c839) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1ea35469855)) (.fork (leaf 0x104a07) (leaf 0xeadce252))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x1622b448831) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x1ce1bc33827) (leaf 0x1da3ac728e3)) (leaf 0x19a324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1ee1dc39837) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xb212423809) (leaf 0x2023c4768d1)) (.fork (leaf 0x17e2bc5588f) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1d6394718c3)) (.fork (leaf 0x1722644a889) (leaf 0x110619268))) (.fork (.fork (leaf 0xd619431843) (leaf 0x17a2d44e895)) (leaf 0x1822f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0x102121) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x1962ac45883) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xea1742a815) (leaf 0x5a034)) (.fork (leaf 0x1722dc53897) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1d239c54869)) (.fork (leaf 0x348390560a814a28842024) (leaf 0x12be50278))) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0xc0d7a2f2)) (leaf 0x1d232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 51 [55, 19, 115] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 15 0 0 (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 10] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(low h 82 [81, 84, 86, 66, 114, 18] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(prev h 4 6 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x19a32c6288d)) (.fork (leaf 0xde19c2782f) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1d22c454889) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1f637c6d85b)) (.fork (leaf 0x14224447889) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x13a2540e815)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1b635469893)) (.fork (leaf 0xf61cc3583b) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x2023e47b8f5)) (.fork (leaf 0x1622bc48831) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1da39462865)) (.fork (leaf 0x17a2844e88d) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1ce1dc34867) (leaf 0x1a233c668cb)) (leaf 0x1a631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1de33c6388f)) (.fork (leaf 0x1ea1d432855) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1fe3bc738af)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x2023846f8d1)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x10d613424))) (.fork (.fork (leaf 0x1021842f859) (leaf 0x2023c440871)) (.fork (leaf 0x1822f45d8ad) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1be35c69897)) (.fork (leaf 0x1922a444809) (leaf 0x12d82a))) (.fork (.fork (leaf 0xe615429813) (leaf 0x20238460881)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x1d239c72869)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x1d61ac3182b) (leaf 0xbcd722e2)) (leaf 0x1ce35c678c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 115] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 94 [93, 96, 86] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 53 [49, 21, 117] (by decide)),(prev h 3 5 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xee1cc31833) (leaf 0x123896))) (.fork (.fork (leaf 0x10210418821) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1d62bc5588b) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1c23746689d)) (.fork (leaf 0x1a62cc49883) (leaf 0x1328b4))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xf61cc1d833)) (.fork (leaf 0x17e2ec5589b) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1021fc3785f) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x2023f47d8f5)) (.fork (leaf 0x1762d459893) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1ee3a473867)) (.fork (leaf 0x1422744c821) (leaf 0x139842))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x11a804)) (leaf 0x1ca334648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1e2344678c9)) (.fork (leaf 0x10c177) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1d239471865)) (.fork (leaf 0x1762744d88b) (leaf 0x1358ba))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x17e2dc578a7)) (leaf 0x1822fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1b235c6a859)) (.fork (leaf 0x19a2744888d) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x640a813024043084)) (.fork (leaf 0x17e2dc4b837) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1f63b47586b)) (.fork (leaf 0x16e2bc538a3) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0xc4581300)) (leaf 0x19e3346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 93 [95, 85, 77] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(up h 126 [125, 128, 122] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(bitC h 58 0 5 (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(prev h 5 6 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1d63346588b)) (.fork (leaf 0xe21bc2782f) (leaf 0xc758723e))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1f63ac718cb)) (.fork (leaf 0x34c2d8570a814e28843026) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x2482901a02c05009411004) (leaf 0x1b235c4c859)) (.fork (leaf 0x15e2444788b) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x18620c21803)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1a233c48851)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1822c4578ad) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1da3a4728a5)) (.fork (leaf 0x17a2844e89b) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x1de3ac578ab)) (leaf 0x17e2dc5783f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c03804006804) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1e23bc758af)) (.fork (leaf 0x15a2ac5288d) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1aa2744a893) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xbe16c2784b)) (.fork (leaf 0x1762cc5583b) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1be3646b8d3)) (.fork (leaf 0x18622c41803) (leaf 0xf15db256))) (.fork (.fork (leaf 0xe214427849) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x10f1b3) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x14e29451883) (leaf 0x12363f272))) (.fork (.fork (leaf 0x1d21a432849) (leaf 0xb6d66234)) (leaf 0x10e1c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(low h 83 [84, 81, 87, 91, 67, 19] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 26, 2, 82] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 78 [77, 80, 94] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [8, 2, 14, 22, 38, 70] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 93 [89, 85, 29] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(bitC h 24 1 1 (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(inc h 1 7 (by decide))⟩,(bitC h 33 1 0 (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1ba3446688d)) (.fork (leaf 0x10716f) (leaf 0xced96242))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1e23b4758cd)) (.fork (leaf 0x15e2b45582b) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x1b632c4d85b)) (.fork (leaf 0x16228448889) (leaf 0x131832))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xde19c17827)) (.fork (leaf 0x1722d454839) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1ea354698c5)) (.fork (leaf 0x1f61ec2d83b) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x1fe3ec758db)) (.fork (leaf 0x1822c456831) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0x1be36c6b8d3)) (leaf 0x1c634c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xfe1dc39837) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x109147) (leaf 0x2023c4778d1)) (.fork (leaf 0x1622bc4782f) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1ce394718c3)) (.fork (leaf 0x1b22644b889) (leaf 0x1348b8))) (.fork (.fork (leaf 0xce19431823) (leaf 0x1da3345688d)) (leaf 0x1fa2f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x15626c45883) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x5602c)) (.fork (leaf 0x17e2e45b897) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x1f23a473869)) (.fork (leaf 0x16a2b452825) (leaf 0x13c848))) (.fork (.fork (leaf 0xfa1b435865) (leaf 0xbfd782ee)) (leaf 0x1a232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(bitC h 54 0 3 (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 106 [105, 98, 122] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [31, 25, 21] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(prev h 4 4 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1d636c6588b)) (.fork (leaf 0xfe1bc3384f) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1d22a452889) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1be36c6985b)) (.fork (leaf 0x11518f) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0xde13c1780f)) (.fork (leaf 0x1822e45b8a9) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x1ae35469853)) (.fork (leaf 0xfe1ec3583b) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xa21342580d) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1822c457831) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1ea3b472865)) (.fork (leaf 0x1ba2744d81d) (leaf 0x11762744c))) (.fork (.fork (leaf 0xee1a433847) (leaf 0x1de39c678c7)) (leaf 0x18e31461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1be33c6588f)) (.fork (leaf 0x1ea1d439865) (leaf 0x12581a))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1fe3bc758af)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x116a2b)) (.fork (leaf 0x16e2644b893) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x10aa13) (leaf 0xee1cc33863)) (.fork (leaf 0x3e85f0bc1762c85509a) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1ee3646b897)) (.fork (leaf 0x15226444809) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x2023e460881)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1d239c728c9)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x126e46274))) (.fork (.fork (leaf 0x1d61bc3582b) (leaf 0xbbd702de)) (leaf 0x1ce33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 6] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 35] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 125] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 53 [55, 21, 117] (by decide)),(prev h 3 3 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1ba3344684d)) (.fork (leaf 0xea1cc29833) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1762bc5588b) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1c23746a8cd)) (.fork (leaf 0x16626c49883) (leaf 0x10760740c))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1f62f45d83b) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1ba3544a855)) (.fork (leaf 0x1021fc3b85f) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x110a1f)) (.fork (leaf 0x16e2d459833) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1de3a473867)) (.fork (leaf 0x1822844e899) (leaf 0x11f637270))) (.fork (.fork (leaf 0xd219c32849) (leaf 0xb2d5e2ba)) (leaf 0x1ca354628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x1a233c66851)) (.fork (leaf 0x108177) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1f23d4728b5)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ce38c51863)) (.fork (leaf 0x1762744d893) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x1da394568a5)) (leaf 0x17a2b44e83d)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1f23646b8d5)) (.fork (leaf 0x19a2b44688b) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x610a212422843084)) (.fork (leaf 0x17e2dc53897) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1da3ac7186b)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0xc357f2fc)) (leaf 0x1b633c668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 93 [94, 125, 29] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(prev h 0 6 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(bitC h 58 0 3 (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 113 [115, 81, 49] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 91 [95, 83, 75] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(prev h 5 4 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1b633c6588b)) (.fork (leaf 0x1de1bc35867) (leaf 0x120810))) (.fork (.fork (leaf 0x2782f03e04007a0d01601c) (leaf 0x1d638c5586b)) (.fork (leaf 0x1722a453889) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1f63746d8d3)) (.fork (leaf 0x19e2bc4780f) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0x19222424809)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x1e234466891)) (.fork (leaf 0xfe1ec3986b) (leaf 0x1288a0))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1822c4578a9) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1d2394628a5)) (.fork (leaf 0x13a26c4a81d) (leaf 0x13683c))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x1ba354668c5)) (leaf 0x2023045f8a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1be3446784f)) (.fork (leaf 0xf21d439855) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1da2b45288d) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1aa2d44c895) (leaf 0x133836))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xea1cc2a853)) (.fork (leaf 0x1f62ec5589b) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x10ea1b) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x15629c51883) (leaf 0x125643274))) (.fork (.fork (leaf 0x1d61b43582b) (leaf 0xb8d6a236)) (leaf 0x1ae33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(low h 30 [32, 26, 22, 14, 62, 94] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 93 [85, 77, 125] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(conC h 6 (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [11, 59, 91] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 53 [54, 21, 117] (by decide)),(inc h 2 4 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1a23344684d)) (.fork (leaf 0x1021c437869) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1d62ec568ab) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x12e25449883) (leaf 0x105e04406))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x7e0ec1782b)) (.fork (leaf 0x17e2f45d83b) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1ba3646a895)) (.fork (leaf 0x1021f43a83d) (leaf 0x12a824))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x3f43f87e0fb1e43685d07a)) (.fork (leaf 0x10e1b1) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1388c0))) (.fork (.fork (leaf 0x1ce1dc33827) (leaf 0xb0d5a2b2)) (leaf 0x1ca324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1a233c668c9)) (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xa212422809) (leaf 0x2023c4748d1)) (.fork (leaf 0x15e2ac4782f) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1d639471863)) (.fork (leaf 0x1722844c889) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xe619431843) (leaf 0x1ea3545a895)) (leaf 0x17a2d45689d)))) (.fork (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x13a2444688b) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x6a054)) (.fork (leaf 0x1722dc4b837) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1f63bc768eb)) (.fork (leaf 0x1131a5) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x11e80c)) (leaf 0x1d234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 93 [94, 95, 29] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(low h 125 [126, 127, 121, 109, 93, 61] (by decide))⟩,⟨(bitC h 23 1 0 (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 51 [59, 19, 115] (by decide)),(prev h 0 2 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 91 [92, 75, 27] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(bitC h 17 1 3 (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1da344668c5)) (.fork (leaf 0xfe1bc2782f) (leaf 0x121892))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1b634c6585b)) (.fork (leaf 0x1a224447889) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x1422741081d)) (.fork (leaf 0x1822e45a8a9) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1b635c69893)) (.fork (leaf 0x1f61ec3985b) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x2023e4748d9)) (.fork (leaf 0x1822c4568a9) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ca31452865)) (.fork (leaf 0x1422744681d) (leaf 0x13783e))) (.fork (.fork (leaf 0x1ce1a433827) (leaf 0x1da3ac668cb)) (leaf 0x19631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1be33c4784f)) (.fork (leaf 0x103175) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1de39c6786f)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x2023846e8d1)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x10de14426))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x2023f44087d)) (.fork (leaf 0x17a2ec5a89d) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1ae34c63897)) (.fork (leaf 0x15623445883) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x85)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1e23a4738a9)) (.fork (leaf 0x16a2b4548a5) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xbdd742e6)) (leaf 0x19231c62889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 19, 115] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(bitC h 57 0 1 (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 94 [93, 90, 78] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 3 7 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1da394668ad)) (.fork (leaf 0x1d62ec558a3) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1ba3546689d)) (.fork (leaf 0x13a2644a893) (leaf 0x10960b264))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x20230440841)) (.fork (leaf 0x17e2ec5583b) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x2022043c861) (leaf 0x12b826))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x2023f47d8dd)) (.fork (leaf 0x16a2cc51833) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1ee39c71867)) (.fork (leaf 0x1c22844e891) (leaf 0x12163b272))) (.fork (.fork (leaf 0x1d21c434865) (leaf 0xb4d62234)) (leaf 0x1ca354668c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282501a01c03005409004) (leaf 0x1c234467891)) (.fork (leaf 0x1021e43b869) (leaf 0x12789e))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1ca38c628a5)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xca18c22825) (leaf 0x1ee39c5b8a7)) (leaf 0x17e2ec5b8af)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1c23646b899)) (.fork (leaf 0x19a2b44e88d) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1da3ac5586b)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x11f80e)) (leaf 0x1b6334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 93 [95, 85, 29] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(up h 89 [90, 81, 25] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(inc h 1 3 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 26, 74] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1b63346588b)) (.fork (leaf 0xe21bc3382f) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1de3ac5586b)) (.fork (leaf 0x1ce2dc53827) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1f23646b899)) (.fork (leaf 0x19a2b44680d) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x14620c11803)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0x109115) (leaf 0x1e234467851)) (.fork (leaf 0x1021e43a839) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1622bc568a9) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x1da3a4728c5)) (.fork (leaf 0x1422744d88d) (leaf 0x114621440))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x17e2ec578ab)) (leaf 0x1fe2fc5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1121ab) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1fa3746689d)) (.fork (leaf 0x16a2744a893) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xba16c2684b)) (.fork (leaf 0x1f62fc5d83b) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x14622c41803) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x2023f47a8dd)) (.fork (leaf 0x3643c85d0b616628849032) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1c22844e821) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1d21e434865) (leaf 0xb6565234)) (leaf 0x3883906a0c818a30842044))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 4 (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(bitC h 20 1 2 (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 93 [95, 125, 29] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(low h 89 [91, 93, 81, 73, 121, 25] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(inc h 1 6 (by decide))⟩,(low h 98 [97, 100, 106, 114, 66, 34] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1da374688cd)) (.fork (leaf 0x10616f) (leaf 0xce595242))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1d62bc568ab) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1f636c6585b)) (.fork (leaf 0x1a224446889) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x7e0dc17827)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1ba35469855)) (.fork (leaf 0x1f61ec3583b) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xda1742680d) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1822c456891) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x17a2744681d) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xee1bc33847) (leaf 0x1ba36c6a8d3)) (leaf 0x1c632c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xfe1dc39867) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x28c3183305609c12023806) (leaf 0x114a27)) (.fork (leaf 0x17e2c45788f) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1d639c728e3)) (.fork (leaf 0x1722644b889) (leaf 0x134838))) (.fork (.fork (leaf 0xce19431843) (leaf 0x1ba3344e88d)) (leaf 0x17a2ec5689d)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x15623c45883) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x4f01e)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xe21b43582d) (leaf 0xbf57723a)) (leaf 0x1d232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 35] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(low h 35 [36, 39, 43, 51, 3, 99] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(inc h 4 3 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1d636c658c3)) (.fork (leaf 0xde1ac2782f) (leaf 0xca58d240))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1d632c5586b)) (.fork (leaf 0x1722a452889) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x11018f) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1722dc5a839) (leaf 0x1518f2))))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1ae35469893)) (.fork (leaf 0xfe1ec3585b) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1822c457891) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x13a26c4681d) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0x1be35c678c7)) (leaf 0x3045f0bc1702c050040))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x19e32c6388f)) (.fork (leaf 0xea1cc32855) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1be35c6785f)) (.fork (leaf 0x1aa2d44a815) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xea1cc32863)) (.fork (leaf 0x1f62ec4d83b) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1b235c63897)) (.fork (leaf 0x19224444809) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xb615429813) (leaf 0x2023fc60881)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1f23a4738e5)) (.fork (leaf 0x16a2a4528a3) (leaf 0x126645274))) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0xba56d236)) (leaf 0x1ae33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 93 [77, 125, 29] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(inc h 2 7 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x19a3144684d)) (.fork (leaf 0xf61d439853) (leaf 0xd259d338))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1d62bc558a3) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1fa3746d89d)) (.fork (leaf 0x16625c49883) (leaf 0x107607262))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x1622bc1882f)) (.fork (leaf 0x17a2ec4d83b) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1ea3746a8c5)) (.fork (leaf 0x1021fc3b86f) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x10f1fb)) (.fork (leaf 0x16e2d459893) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1d239c71867)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xf21a433865) (leaf 0xb255d2b8)) (leaf 0x19a31461845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1a233c66891)) (.fork (leaf 0x106a0b) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x17e2bc4782f) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1d639c71863)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x11161b434))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x17a2d4568a5)) (leaf 0x17a2d44e83d)))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x19a2744688b) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x2102202402803004)) (.fork (leaf 0x16e2cc4b837) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1da3ac718cb)) (.fork (leaf 0x16e2bc548a7) (leaf 0x13d84a))) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0xc357f23c)) (leaf 0x19e334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 93 [94, 77, 29] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 106 [110, 98, 122] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(bitC h 60 1 1 (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(prev h 0 5 (by decide))⟩,(up h 98 [97, 102, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 91 [89, 75, 27] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(inc h 5 4 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1d636c678cb)) (.fork (leaf 0xde1ac3382f) (leaf 0xc8589310))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1d638c6586b)) (.fork (leaf 0x1622a453889) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x1be3746d85b)) (.fork (leaf 0x19e2bc4788b) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x15222414809)) (.fork (leaf 0x1822e45b8b5) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1c234466891)) (.fork (leaf 0xfa1ec3583b) (leaf 0x128820))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1622bc56831) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1ea3a472865)) (.fork (leaf 0x1ba2744d895) (leaf 0x115623444))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x17e2ec5b8b3)) (leaf 0x2023045f8b9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1be3446788f)) (.fork (leaf 0xf21d439865) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1da2c45682d) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1aa2744c895) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xba16c2a853)) (.fork (leaf 0x1f62ec5983b) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1be3646b8c7)) (.fork (leaf 0x18628c41803) (leaf 0x12c828))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x1ea2d4598a5) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0xee0dc13817) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1c629451883) (leaf 0x124e42274))) (.fork (.fork (leaf 0x1d61b43584b) (leaf 0xb8569236)) (leaf 0x1ce324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 93 [89, 125, 29] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 90 [89, 82, 122] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [19, 11, 59] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 53 [54, 37, 117] (by decide)),(inc h 2 3 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1da3446684d)) (.fork (leaf 0x1021c43786d) (leaf 0x122894))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1762b45588b) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x340580a012223846010) (leaf 0x105e04262))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1f22e45a839) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x1021f43a85d) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x1f63ac6d87b)) (.fork (leaf 0x3603c0600b115c2a048030) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x138840))) (.fork (.fork (leaf 0x1ce1dc33847) (leaf 0x1de3ac738e3)) (leaf 0x1aa324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1ee1dc33837) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xd212423809) (leaf 0x2023c4768b1)) (.fork (leaf 0x17e2bc5582f) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0xda0f41680d) (leaf 0x1d6394718a3)) (.fork (leaf 0x1b22644a889) (leaf 0x110619430))) (.fork (.fork (leaf 0xd619431823) (leaf 0x1ba3544e895)) (leaf 0x1822f45689d)))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x5b036)) (.fork (leaf 0x1ee2e45b897) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1111a5) (leaf 0x12c651278))) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0xc157b2f4)) (leaf 0x1b234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 92 [90, 124, 28] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(up h 125 [117, 109, 61] (by decide))⟩,⟨(low h 88 [87, 84, 96, 72, 120, 24] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 51 [59, 35, 115] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 87 [85, 95, 23] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 54] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 91 [92, 75, 123] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(bitC h 17 1 2 (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(prev h 4 7 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x19a32c6284d)) (.fork (leaf 0x1de1bc3382f) (leaf 0x121812))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1d22e454889) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1be36c4d85b)) (.fork (leaf 0x16224447889) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1f22e45b899) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1b635c698c3)) (.fork (leaf 0xf61cc2d83b) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x2023e47a8d9)) (.fork (leaf 0x1e22c457831) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ea39462865)) (.fork (leaf 0x1ba2844e88d) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x1ce1a433847) (leaf 0x1ba36c668cb)) (leaf 0x1c631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x19e31c4784f)) (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1de39c678af)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x2023846e8d9)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x10de14266))) (.fork (.fork (leaf 0x1021842e821) (leaf 0x2023e440879)) (.fork (leaf 0x17a2ec5a8ad) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1ee35c698c7)) (.fork (leaf 0x11e23445883) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x5)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x128649276))) (.fork (.fork (leaf 0x1d61ac2582b) (leaf 0xbd5732e4)) (leaf 0x1ae33c63847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 35, 115] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 94 [93, 90, 86] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(forced h 1 0 (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 53 [37, 21, 117] (by decide)),(prev h 3 6 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xe618c29833) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1d62bc5582b) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x1722dc1c837)) (.fork (leaf 0x1f62fc5d8ab) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x2023f47d8ed)) (.fork (leaf 0x1762d459833) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1d239c53867)) (.fork (leaf 0x1822844e891) (leaf 0x1398c2))) (.fork (.fork (leaf 0xe21a433849) (leaf 0xb4561234)) (leaf 0x1ca354648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600a804) (leaf 0x1a233c64851)) (.fork (leaf 0x1021e43b875) (leaf 0x12781e))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ea39471865)) (.fork (leaf 0x1b62744d88b) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xda19431845) (leaf 0x1de39c578a7)) (leaf 0x1822fc5b8af)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1c23646b8c9)) (.fork (leaf 0x19a2b44888d) (leaf 0x12f82e))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x16e29c4b837) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1da3ac6586b)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x13065927a))) (.fork (.fork (leaf 0xe21bc35867) (leaf 0xc4d82302)) (leaf 0x19e3346584b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 93 [95, 85, 125] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(inc h 1 2 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [12, 14, 2, 26, 42, 74] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 34] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 51] (by decide)),(prev h 5 7 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1b633c658c3)) (.fork (leaf 0xfe1bc35867) (leaf 0xc758730c))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1f63ac718ab)) (.fork (leaf 0x1101a7) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0x1c23646a8c9)) (.fork (leaf 0x19e2444788b) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x2b03603c0600b215824018) (leaf 0x12222408809)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1c2344668c9)) (.fork (leaf 0xfa1ec3985b) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1622bc56891) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1da3a472865)) (.fork (leaf 0x1422744d81d) (leaf 0x114e22442))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x1f63ac5d8ab)) (leaf 0x37c3f8600bf16c2b84f03e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910d) (leaf 0x1a233c6588f)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x124818))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1da2b45582d) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1aa2d44a893) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1f62ec5989b) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1ee3646b8d3)) (.fork (leaf 0x14624c41803) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x1722d4598a5) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x15629451883) (leaf 0x13a844))) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x11b806)) (leaf 0x19e324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 4 (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 93 [89, 77, 125] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 107 [108, 105, 123] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(up h 90 [89, 92, 82] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1ba3446684d)) (.fork (leaf 0x108a0f) (leaf 0xcf597242))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1762b4558a3) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1f636c4d85b)) (.fork (leaf 0x1a228448889) (leaf 0x1318b2))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xee19c1b827)) (.fork (leaf 0x1f22e45a899) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1aa34c62855)) (.fork (leaf 0x102a03) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1e22c456891) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0x1d239c728e3)) (leaf 0x388690ca18c31061842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xee1cc33837) (leaf 0x12681c))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x2023c4768e9)) (.fork (leaf 0x15e2ac5388f) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x1ce394718a3)) (.fork (leaf 0x1422644a889) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x1de33c5788f)) (leaf 0x1822f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x240280300400420700c010) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x19626c45883) (leaf 0x12e82c))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x5702e)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1d239c64869)) (.fork (leaf 0x1ca2d452825) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0xc05792f0)) (leaf 0x1b232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 16 [14, 12, 8, 32, 48, 80] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(prev h 4 5 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ba334658c5)) (.fork (leaf 0xfe1bc3382f) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1722c454889) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1f637c6d89b)) (.fork (leaf 0x12223c46889) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xba1540e815)) (.fork (leaf 0x1822e45b899) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1b6354698c3)) (.fork (leaf 0xf61cc3585b) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x112a23)) (.fork (leaf 0x1e22c457891) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1da394628a5)) (.fork (leaf 0x1422744a88d) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xee1a433827) (leaf 0x1ee39c6b8c7)) (leaf 0x19631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e07c0780b) (leaf 0x1de33c6588f)) (.fork (leaf 0xfa1d432855) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1de3ac678af)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x2023846f8d9)) (.fork (leaf 0x1ae2644b893) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0xf61cc35863)) (.fork (leaf 0x1822f45d8b5) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0x19226444809) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xe615429843) (leaf 0x2023c460881)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1d239c728a9)) (.fork (leaf 0x16a2b4528a3) (leaf 0x13b846))) (.fork (.fork (leaf 0x1d61ac3184b) (leaf 0xbc5712e0)) (leaf 0x1ce35c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 109 [111, 125, 77] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 19] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 71] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 94 [93, 96, 90] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 53 [49, 37, 117] (by decide)),(prev h 3 4 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1da3344684d)) (.fork (leaf 0xee1cc31853) (leaf 0x123816))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1d62ec578ab) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1c23746a89d)) (.fork (leaf 0x1a626c49883) (leaf 0x132834))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xee1cc1b833)) (.fork (leaf 0x17e2ec5983b) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1021fc3b83f) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1141fb)) (.fork (leaf 0x1762d4598a3) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1c22844e899) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xd219c32829) (leaf 0xb355f2bc)) (leaf 0x1aa334648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1c2344678c9)) (.fork (leaf 0x10a177) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1d2394718a5)) (.fork (leaf 0x1b62744d893) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x1ea3945a8a5)) (leaf 0x1822fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1b235c6a899)) (.fork (leaf 0x15a2744888d) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x2402803004003004)) (.fork (leaf 0x1ee2fc5b8a7) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1f63b4758ab)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xda1942682d) (leaf 0xc3d802fe)) (leaf 0x1d633c668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 93 [95, 89, 29] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(bitC h 60 1 3 (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(prev h 0 7 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(bitC h 58 0 4 (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 91 [95, 83, 123] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 117 [118, 125, 85] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(prev h 5 5 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1d633c6588b)) (.fork (leaf 0xfe1bc3584f) (leaf 0x120890))) (.fork (.fork (leaf 0x10613d) (leaf 0x1f63ac6586b)) (.fork (leaf 0x1d22a453889) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1ba36c6985b)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x130830))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1722dc5a899) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xfe1ec3985b) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1e22c4578a9) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1d239462865)) (.fork (leaf 0x17a2744d88d) (leaf 0x1368bc))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0x1da394668c5)) (leaf 0x2023045e8a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1de3446788f)) (.fork (leaf 0xfa1d439865) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1de3ac738af)) (.fork (leaf 0x1da2b44682d) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1aa2d44e895) (leaf 0x1338b6))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xf61cc2d853)) (.fork (leaf 0x1762ac4d83b) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1be3646b897)) (.fork (leaf 0x13224444809) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xb615429843) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x16629c51883) (leaf 0x125643484))) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0xb956b236)) (leaf 0x1ce33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(bitC h 29 0 2 (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 78 [77, 70, 94] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 93 [85, 77, 29] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(inc h 2 5 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1da3346288d)) (.fork (leaf 0x1021c437831) (leaf 0xd159b244))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1d62b45588b) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x13625449883) (leaf 0x106605262))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xde1ac1782b)) (.fork (leaf 0x17a2ec5983b) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x1b235462895)) (.fork (leaf 0x1021f42e83d) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x10d1fb)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1d239c718c7)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x11de34270))) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0xb155b2b4)) (leaf 0x1aa334628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1c2344678cd)) (.fork (leaf 0x104177) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xd216424809) (leaf 0x2023c4748b1)) (.fork (leaf 0x17e2bc5382f) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1d639c718c3)) (.fork (leaf 0x1b22844c889) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xe619431823) (leaf 0x1ee35c5b897)) (leaf 0x1fa2f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x19a2444688b) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x72064)) (.fork (leaf 0x17e2dc598a7) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1de3b47586b)) (.fork (leaf 0x16e2a4538a3) (leaf 0x12d653278))) (.fork (.fork (leaf 0xe21b43284d) (leaf 0x11e88c)) (leaf 0x1d236464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 93 [94, 89, 29] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(bitC h 60 1 0 (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(prev h 0 3 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(bitC h 58 0 1 (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 91 [89, 95, 83] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 54 [56, 50, 38] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1a23346288d)) (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0xcd593242))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1762bc568ab) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x1f636c6985b)) (.fork (leaf 0x14224446889) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xda19416825)) (.fork (leaf 0x1822e45a899) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1b635c69853)) (.fork (leaf 0xf61ac2d83b) (leaf 0x129822))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1e22c4568a9) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x13a2544681d) (leaf 0x1378be))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x1f63ac6d8cb)) (leaf 0x1a631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xf21dc39867) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1de39c5786f)) (.fork (leaf 0x1622bc5388f) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x2023846e8a1)) (.fork (leaf 0x13225c4a889) (leaf 0x10e615266))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x2023fc4087f)) (leaf 0x1fa2f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1be35c63897)) (.fork (leaf 0x19623445883) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x7)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1e23a473869)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x12964b276))) (.fork (.fork (leaf 0xe21b435865) (leaf 0x11d80a)) (leaf 0x1a232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(forced h 2 0 (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1d62ec5588b) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1ba3546685d)) (.fork (leaf 0x16a2644a893) (leaf 0x10960b414))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xda19426845)) (.fork (leaf 0x1f62fc5d89b) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x2022043c841) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x2023f47d8bd)) (.fork (leaf 0x1762dc598a3) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1ce38c53867)) (.fork (leaf 0x14227448821) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xf21a432849) (leaf 0xb5563234)) (leaf 0x1aa33462845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x1c234467851)) (.fork (leaf 0x1021e43b859) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1ea3945a875)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1ca38c52865)) (.fork (leaf 0x1b62ec4d893) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xea1a432825) (leaf 0x1622bc568ab)) (leaf 0x1fe2fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0x1f23646b8c9)) (.fork (leaf 0x15a2744680d) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x11620c05803)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1f63bc758ab)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0x11f88e)) (leaf 0x1d6334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 93 [95, 77, 125] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(inc h 1 4 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 117 [119, 125, 85] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1f64434843702ca2392255c76309150f961f28aec894f127c25284a19466188c52b8a1889272aac50c449195ca1d8c3168482891f1104578442b927a2514576842b063112363d7883a891724c42be85a8890b0c9457d408d8aba0232241cae509fa28cc329448184f209cc0ee407980f2154c576447f95de0e0c1c5805f076a078213ec28504f9069647181a511d111f62fd867488f708a42eb86290ba111c611481c30bfa17420fcc1f9167207ca235c8f511c911a60cf81b10ced10e64318b9510cd10de439886d03c910be24c81bf02aa07ba216ca4d10bd10ae1688af088530dc4211c467087910864a3894d15f90f6647983d888370ccc18c840d85b60b740ee43e5873622f41ecc8f703c909f613e81dc80eb01d436b43cd8cfe2dec33c43cb819e03440f043c1950211121ddc8911126077a1d7c35111e623b21cdcaed117206d445e439784fe0ab21b5c2d905ae07721adcf4d1eb90a6e14d8dc486b30a6c6e14357853637021a0c29b1b7d0cee14d8dbc8643333466b4313999a3352188cccd19a50c3e6668cd0861b3334667424384863322184c243198d0c1e1218cc48607090c661430184863302124c24919550bfe1248ca885fb092465342fb84923292177c24919450ba60058c9a84d309a462842e584d2313a171c26918990b4e1348c4a848f091c618425b84b63082166c25b183d098e1318c128483098c608423d980608f41208bf4859708f45f842c595ba17a2046cadf01190af63ec89c2855b0cac18c42a78cfe2d9c33e42a38422151c44c853a853f031c571429b9b7200046dd4295995a179465742838e161c3c38881e51116223457e427192220ce418e426f844a17fc37f426d80e601ba135cae50cb22d8432b4265985230ac128c55115d1092664f82291941090e65e8cbf0c0508fe6568b21195d08e666c8cdb028b05145728624846f32346458b1d18cd002e0058c7d1911002e135826d04d2314c1338c4504ca30d412d8c2704a208e411f8243049208dc0058f5b1eb22eda005c00b178908de11b8bd2849309245ee424384862faa11fc23f17f508e611c8c0a84a3094460c426d98aa3192135c26904ce091c63b8c7918ce31546308c51188630c46148b19185508f611e8bdf03ee2f8211ec23d17c509a6623822d1891099e12382651865091e1338269048e090411e8c05180e2ffc5f98bf517de2f8c0788be084d3098c60a426784b6308a132c26504c6094460b426584b63092131cc0d0006303a12dcc1b04223072128c239048e302211cc23f04722fe211fc243047e2fa2121c24904862f6a124c24904a23d647ab8bb484a3002c5e14249846e2f42123c23904822fda11cc23f04722f9a11fc243047e2f62121c243048e3d5c7aa8bb2848f002c5e04243846e2f3a120c239047a2f9211cc23f04722f5a11fc23f04823d547a98bb08483002c5df423f846e2f3211ec23917aa08f411f8f511e9e2eb211fc00b177508f611b8bc8847308e411e8f531ea22eba11ec00b177908e65e5823795be2f1a005cadb177100260048b5f001508d60048b5d001508ce0048b5b001508c60048b59001508be0048b510015001e0048b3d001500160028b0d000d08b60028b09000d000e0028b07000d00060008b05000508a60008b03000508460008b01000507de0008aff000507965708add15f1078656f8adb15ed077e56e8ae115e9077656d8adf15e5076e567800a83b32b2400541d79576002a0eaca6f0015074e535800a83a3257c00541cf92b2002a0e5c7ed000d071e3f5800683731fa400341b58fce001a0d4c7e5000d069e3f18006834b1f8400341a38fbe001a0cac7dd000d064e3d2800283231e7c001418f8f36000a0c6c7990005062e3ca800283131e4400541858f1a002a0c0c5cb000505fe2e4800282fb171c001416f8b8a000a0b5c571000d05962b7800682c715b400341618ad6001a0afc569000d05762b3800682b31594003413b8ac6001a098c561000d04be2af8006825b14e4001412b8a6e000a094c5350005049e2988002824b14bc00141238a52001a090c527000d047e2928006823b148c00341138a42001a087c51f000d042e28e80068213146c00341078a32001a082c517000d03fe272800281f7138c00140f589c2000a079c4dd000503c626d800281df001c26b800481db001c269800481d7001c267800481d3000c265800081cf000c263800081bf000c262800081bb000c261800081b3000c2608000817f002425f800a817b002425e800a817312e400440b3896e0022057c4b5001102862598008813f12ac004409d8902002204dc47f0011026623e8008812f11ec0044091885a0022047c42b0011022e1ad8008810f0d64004408386ae002203fc26f000901f6120800080db08fc000406b847a0002034c2370011019e11a800880cb08c40044063845e0022030c22d0011017e097800480bb03bc000405181420012027c09f0009013604e80048097026c0024047812e0012022c06d000101060358000805b01a4000402b80c60012014c0610009009e0158000804b00a40004023804e0002010c0250001007e0028023000d0076002801f000d006e002801d000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x12ee687868b1a2112560048495097503260648ae289d707dc28584ea8ca3293c50a45f58bea3002171c2e31909115622a8f208c9f115478f426584ca30b22efc5df1875192e13f8a571429191e574854d0c8b2ba438786da8c8710542008afa8c833c0c5288f04858738a41618e2a8c5f358c3898d648c5339b447c8e6e8c4b1a640d781e5000a078230fcd9f044a367230ecd711ac6359459d461b9c5221d471545c9886e17240f24619893607ea30bc31d16860c5a30ac8f511e22bf2309c8950847108c578461188a60e0a307c41302720f72306c4f51075182e314862f03bd08961128ae28c1308040f84607840207c4302c1c1037e0772300c5ff0ce917de31e863f03bd0c860fb84ea85d318e431981de84cf28ac421424995d21b7c5bb86da848f176c36b42439132225c0ef423f945625b42b4400b847e17dc190824304b632ec124800b18aa091c62e82e9046e31ba005c2e9046e099c6398c87001632722fbc23919c908fe67c8cf70bee339c11f8ce88bef096c65b830906260bfe11c8ce284b70bfc2fb82e3190e096c1338c748bef32641718c7d19090b8e12d8c7118aa098e11e8c5884b708f41238c5e847b0b8c2fb860104b6098c2fa823c8c03099461745f78bbe30f22facbfd0a1a2ffa2f9cdab000e36b22f8cde5000a379a2f7cae31d360d4474e45eb9df628d477e445595e23c7422a8f1a85cb3cf411a8f3e84d33d140048f4684cf091c63182690bbe099c620424785ca17ac13282468bd7177c61f45e99bae1f6c6ec45e18bfe1df438245df986e157461c45dd991632342ecc5bf0b7207922eace231c6a38dc7148e2b1c3a2d2470a45d389e216a22e7c93109e620ea2e6c4fd126220ea2e5c4f70cb517263db88428b8f24ec49a8afc8b8b1c3c21b45b7800209ec2db459f90ee167a2dbc24d0489169636e8ae88b433b841de8ee28b3f21f40f2459b945a286a2cbca2b143511f623e81de8b2319e409181e48ad715ac38f84be8ae322dc576456f8daa2ba22b6c1b115f515ae39384368ad3285c5c28a1e88ab11542b18aee8887110c578456792d225ac0ef45658caa2b922b1ca7f15d115861a6831a8abf127c18d45538fb223b20d9c1b302aa127c10e81ee8aa30ed41db81e08a7b0de41bb81dc87d70f8c1f58afa8a7322e4576453793422bba29ac5b715f914ce77089d91dc514c657681e50a820f6445f452f8d262bf2296c101095d14a657783b702020e1a293caef076e04041c44525844204d40fc4433886a10cc0f740cd819a079400283ca85ef17042e18afc819715142d4402b8d4e1a8c57e40218042126c5784025920a24040f2402393b6278457e4021805600840118025006100de4b8896f03bd00d668a8d2a80671ebc45f403181962b8a012c033006a00c401b8003004a2b9457884c3095a2b9451982f68a47230457645218fb2296c42f451f86c212aa17bc9530fb205944728559086e20f20b2c2f702ca169a0c6c7a9031a07942ac88e28a3b058c0af85a687870f0c57d451b897e20f228ccae30442033228bc5fb1385145678582311e19144e59a81f08a232b8c10e80cc89cf086c26244dd86ce111a263cee11dc6279c0f244bd95c6089c066442b819a2b8a094c1e50f6e2302011c129006600dc0118ae5006a000c01281f714662b94261842b15d112e61b08aee818f2b8c58d80c6885712e42a4842a82ff0c6c5a58316825300cc5728a3300662b94094876d15d104a60108025006200dc01580350066008c14f855d0972139c3c2800303ee2bc426384b90b521374576817f097a04a42ff87068a1f188c50d44ff9c8e3962274c18f03bd131e2d485770f0a169c41d84e90bf2077c0b2818d0316131a274c5a7107a21b426086fe89cf2c6c57144e59d4e08bc75444b79e4e12da0bfc4b5097a12340ef85f902fe1c1a271cae30442031a270cb4d0889137e1b3843e89bb0b4418b44d189a23cc225bc4d11e5d0bd617a8aec8957114c22341b5832606d2253cae50cbe199c32a442b8a8612da12cc2590f822bba17bc16105ee07920e1c94512620c62011c033006a00dc012800303ee2bc4011842b09362b943118a33095a130c2418a57038510ae578849715e22b9451984ad098612d457485430a92175c0f281df0f5220ea17bc4ab038e20e20e1c83b107a286c21b8181031e14f40ef40c18d6e1742011caf115c603042ae803315ca00d401b8031004a000c0fb895305ee2bc41a6803700662b9424b80231466254c52d87d910be10ac26281ef0986070c26a84cc85ef28cc3118a571436129c5728a33095a20ec0c784c30b52169c25a818102ca077c09588e885eb0bd45a082f68957058425544db8d0a19f226cc6850d122bf226bcee107723b8a26acae50cc619a432a44d390d22d9c43344d19e5608cc79644cf969e0c7a266c5ff0df9132e3e981de899315dc2d444c7929623aa262c1b703dd12b649884ac89871db457444c182c6079225ec5a702c610dc25e44bf90de21c457e44bd83ca1edc41c44b9928a24c418d44b795ca12d42eb81df03ca1ea441d44b595ca194c5bf8650836b06040ef416582ca10dc0f281b5107112ce3e9885e895f0e1c5a08388895b24f44a28aed05a20c62255c1b503c910ae018803700660084012802b053e0d341a8842b092e2bc2215cae509561d8c21585a714b6) (ReplayFast.packedGroup 6 0x18c40ef413f827e07723c6c7ad0f8e1a723c5c85f10c6068c2c8478982660d723c3c1e5086e1f3c434478595de19943dc81e48ef325944b381de8eeb1ec434e476595da1534352816b0d051d862298af08ebf27540f24759807204dc334451f8a3e2bc23a8c24f0d19045e08b835c8e9b0dd41b981dc833b06640ce81e08e8f114c22445638436080409a81fa88b3158c22c8aee8dcf00ec0a9866886870d0c49f8aec8db30a4414981dc83271f4c34e4191832606444e146d795da24ac29c46d59d863b5a1a0ceb71d260d02363ce711d011b167278e628c4b393c72f461f9c5a39022fac2cd1c3117ce7028e188be3381470f45ed8be617c22f5cd691af917a66b48d828bcf34f46a945159a7a3562180c3011a5508e611c8d06895333b4683447384723402237cced1a010cee18186d91c5d0c0e166861f1c350b3623782cd06060cec6e7446f8bd2381a166c46f059a1b5c6ca446f88de1b546bf446f884e1b1c6b54427861a1b146aa430d861a17d469f430d860217ac696430185de0c3468b42ef84720c04681426d8422004c1b5826c84730bbc11c8cee805f003c00681f700aa1204017435583561892060c63112ce08a42fd85db018108d63b78235127628fc53d8ac48457298c2f6409584560252049c355012510962138424810311cc040435b895211ba11ec23d0dcd099611e8c8104ca179c64942ef847a0bbc1ad8c8288ab145422a46dd8a2a1b7236dc6db0db91cf676f8eee8e773b7477747399dbe3bb239bcedd1dd91cd675e8ece8e633af4766472d9d160d62395ce6b1cf91c9e7348e7c8e4b39ac73d47239cd239ea390ce471cb51c7e7248e588e3b389471c471b9c4e38e238cce271c751c5e1888e108537362414d47159b160a6a386cd611ae91bde6af8d748de735846bb46f19a663522377cd351a95002e0058d228dd7002c69046e799020bba11ec6e7047a316a373cc5718d909a679a826886273ccc13443099e6a3ce217fcf331e71096e12d8d0a8597096c684400b84b6002c6864263859633c212dc6e705fe0c4c184826304b632e2373c2cb19e91b7e1658cf284d33cdc13444d19e52134222acf1908a91b7678b84548c9f3c5432745159df2145236dcef70a29177e77a85de8bdf3bcc2ef43599d320d621abce9706ad139674a84e50bde3a82272c4e51d591b6670b861f8bd2380a188cdd506210c3e6e9830e860f374418345f19b9a0c0a2f4c33b0c3e17c46e585e91bb517c62f88de88c3f37d46fb429b9b360a6a17dcd9905f50b4e6cb82d28be7364c166433b8dae0cec2f98d910c3e36822f9c5f31b5d1b5e6bd86d59ace1b1e6a886c59a7617d669485eb9a260c3667f8301847233aa177cc9104c908e62f38239061a0c046588c8f05dd08e611c8cdc8bcf31fc1adcc5718d109065f7824085cb2fb4120426986b609a41728f4284d309a47a5435b86b6179c1728f408bcf09a47a445158a2a3c242f58f008a2b145478845df8bbe3c1c2f58efe8bbf1454787435986b217bc752435989ca3ac21abc3570bde3a8a1abc4e51d5d0d061a085ef1d3d0d062728eaa86230c441a085e91bc50d062f88df0862337d46ff430f861e0c442f48de0862317c46f7430f9bea37f2183c307061e17a46ef430f8be237b2183cdf51bf50c0e18183070bd23772183c5f11bd50c0e6fa8df885370a6c181861f1b510c0e2f98db685f70d6417d861f1b4d0bee2f98db485a70d5c169861f1b490b4e2f98db2859b0d04166861f1b450b362f98db085970b2c1888263196a0c1a165c23919c10996132830f06060bec65942658472337a120c2d30bbe09941668241059617d2297c5e715d10336571855d0ab203320c6c8f511e214bc1ec418b8316063207bc2290296045c07b46c38286182229dc2110a8214ea2e5ca3314310d462e5835115c5172e485831c86cb08a41b280fd01ed14b657286870b9501be108808900dd1376578845309b90ede57783b70a590916000824d06c6091235ec94b12a60c7a02bc05300ae295c33a46bb8452052408c80f6819715d4065426f843a09ba214c42915e11ab60dc81cb107d0a8e2bf86b905451aae0f88b2d03e9111657486df16da1b72220caf1088a2d3c220444795e2111c59c8440818f031c01844af895e2bba354c44515e110f621e8af08d4f111c57846a58db62ba2351c6d915d11a8636f8ae88d3f001c3c9465b8cb62b92178c2f115d91a7600087a6846308c4539423384662a7a349c0050fe112c611a84b08ae708b42b94691917e2bb2347c8bb15d91a3600082448d0722f4576452b800614aa1c1c38315dd0d7611480f685e70bcc57642f985f22bb2117c22f06b919de108806e8cd307dc017438b87162bba1c0c38115dd0e1e1c38aee870b0e14577438987122bba218c231086105e60bc8ae482e705cc572417582ea2b920bbc17715c9174611485d08477001c11d4667934a2bba32bc65715c9196632c8ae48ca7194c572466593522bba331c235158900260048ad08cc31b5c574465f933e2bba062c0c515c510fe21f8af08a07084429d42fd95ca188c519865685c708a435e85d10bf1010e021850315c9098e17e82e3192a08dc64b8c7d190231ac62a826285c731f4171465d843a07ea147ce6d004a39ba0b8c17115c90a26144828f03b919563ae854f0b590ce619c892b0635))) (q (q (ReplayFast.packedGroup 6 0x1efc6e4416b8ab223a40b5870287670ecc415488191da0564471487f8bfe293c300887d821219f242bc70b10fd21460f285c90f6e205e5b288408ec31ef413343438bc62b92092c12515c5075e2b38596834b077c0fb8604824b0884062407595e201d40d28761087e205c3d48333065e2bb41a1888112a60c5c146828715d211640eb8ae915da1aac09288570a8e21443ff41d78f6621344068ae50c1204f40ee821103ae04140848505107a21044f687af10fa19f20ebca4f15d20764576867902261a5c41e81d7031a153c3414881834a21cc2848a570fb221aa43fc71115f921f62fd81de90ab399473b4851919e1a0a2c8c0ed01d6042c2c84849869a2b8a40bc1a5102e2e4c4244817834a21cc40047fd84421fee0a781ee8ec32bc43b08807062e0d345714761834a21cc3b088008feb01643ac425f84be1a323cbc33306320a0413d86048ec32e4c42441a58ec210fc0d287a906860cbc574845902511d860d287a906860cbc5788ae90fe906960d2876112a61fa457488168ec31fec2ac8a57075d192e3e688ed038e21a2324c1d107b223a22cfc21d098906965788ae900ea06944a987e904e21fd20d2caf115d206dc3fe81a48a57024457d43af886e07943e6886883a315643d34079865e0c6203acaf103a20ccc18e83190f52254c140827b0c0a192c07580ed075e254c3258af1050209ec302843f0d56081c1008ae915ca01e41408af104f6181421f86ab15d211641008ae512a6192c13f87970a5621445168aef08a601d2295c7d911c501e6576876115de28b42f18079028a07bc1108ae2875f20043d98a570a1216420e8c3af15d101e632981130cb101d6355820115ca28c4513855d15d2081c0758ae3044207bc0a481dd0cee01e405180750d4a10ac32686490e221c2c28688470c2a167c34181d10a552146578860515c608840f78145142e2eac50c4847944e28c457e464b84fe2bc4140827b0c0a10fc3d98a570c9628645d48aef08a62bb43fd85590f4d1fde2ad86fc875f21443d4832f15da0d0c42387f7075e215409388570d5607c431d887d0c7615743d48141027a2b8c1a68317050e077433b80a50062143442c41258d56081c100885715ca0844093812503ba19840a485e509ce0d7430186fc90fb2b9427d8a330d0e0bf617e886796e6159242cca4f0c01215e103820115ca13ec519880d0fc2048c3d7860b0ac921563d98ae310aa08742ff86fc90ab07d43f8820710a72b9427d8a330d0e1592428c7f710a22e4c424485190e62002427cec910973b64774484990e62022423c7f715e22b8c42388071071211e439884717262022423c873100120e61a68316906f1f645268868905b1b6c2f784d10c9e0bfc25b831290570ec457d4813840214923fbc7f70fd2254c41587f70fd2254c4098af1036e1ff40d2482b887e1fec3b08559087e11643ee48278fa61ec44b4869c90371c3c0f248198e1e15ca40bc43f08b22bb41ec812906862e341a8868f0ff604bc3d347f7902e254c18e87f6902f2bb43fd85590f4d205610e8ae290271ea419787a906862bc440a8813069a2b8a40ac43f08b204a2409c317100f0a3414386048fef2bc41a187f5087e116409447e59466188c5278a188f530c745a28318875f0ebc3d487e9065e254c18c8b4510e620023d4c3af0f521f944398807172620223d4c31712a61ea443987f6902335046ab480f90022e4c404480d89f62012405c873100120262848a5710c9201e4398800900b28cc401c83d171a20fa400c50914ae218a3ffc5470a051fde2848a5710c50ebe1d787e9065e254c18c87f7168a254c3fe8af1036e254c0d247f7887e1fec2ac84590ec21f721d7c7f706860c741d747fd8ab210dc0f287cd149a21a23fdc7d911c506960d2870f0e051fe621b81e50f72099a1d7caed15c60eba3fbc7f715e21fd23fbc43f08b204a23fac1b715da04a41ec8b6d0d221edc0f287f38e1e156438147a787b207943e688ec875f254c3d3855903ca1f341d7479f89f220f43cf812116d216ba3f5c5430a051fa6197831c8fcb0a3414387f3168a0c745748343051a2bc4143860505162d1457187e50fd2088435581ef040e08045728a33028a1fba3f4caf10c0a0d0c3f2843f08b21ecc3f4821d03ea080452787eb15c91fa630287b306862bb43f4855d0ab61fd45198a2f144a2b94304813d03ba19dc0528079006214e4341850d0f5e1f9c0ef85f90cea19fc52a818c8feb18143d98569175628623f9cae915da24f45788605087e11642a78683025213e42d485af0ee61dc43b4811f020e048441e8a2503e21aac30a8a550c7619e23f8c1ef165607d23f7c4fb107a1fb609185648fd728cc50c47e98bfe1bf23f3c4ef06411f9621f845902511f8e51587bd0fc320ec08e884282532bb41f283d90a9a04a23efc3d903ca1edc34847dd95de28ac4b1879c834b06940f247c787d2183a3e2caed0f7a29f429c43fd87fa0f723e1c93d09fa1f062a7876d0b511ece311863b0c122b923d4c34d15c51e9e47483d88f4b07fc10a81f88f472bb40f283d90a9a1a423d0cae3043a031222cca8108b22bb23cfc121023a16aa0afc66102be16923cecaef0ebe1e123cdc1df0f1e0c823ccc1bd03761b623cbca5300111e560db856282f32b940b98b1f02f11e4e52d86008f2313cc190478f8c6a) (ReplayFast.packedGroup 6 0x2aee3de8a7d11852ae67438356956b25cc21f405980b219a2559c1df05d217e43588a9695631d3446b43b195de0fc41d8838a955f28cc27e883a95571df43c54a9f844a088452b82e9153b142c3c54a9b8bf22a5a54cc8fb03c92a5e2ed85d0952b27543e889c69527069c0f24a9195e2126c2214a8f8d0e19ea331ca7b0cc519fe08f81070cfd2a363e8887f03c92a2e21f867706d92a261c2838b020628d432948c7836e231a543ca8103bd0db61b6836f03b915be574856f0cc12a16276832095070d341914a8181ce0374358847a94ff2b8c0648b11006115a62b3856894eb0d043984a73826e00e2177c2ef060200d40bc8cfa860b0c143148aec94e32b8c0648b13085529be7398a6d93a63a0c2724a6b95c6016c27146c78d0e079235fc6c10d7e077a182ce6d060a39ba06dcc8d1916036c57142b385663852164ce29169238aa163c2c705922bea172c6c705c929a631e89711429299e4978928885b1f642164a658e06298e5bc870088b311645744a5d8d66156c3f54a5395c6087406442bd949a0af2514c5770a861acc5144a51827a05040ee4a49949e290e1748a148adf2e242b74a419a9a18bc6ab8d6c93472b9427e89a2909f27444274a3f9dd217ba48ec91d15d928e644d889d03bd28a644e855b0a05092e16b824b04e6235a30ecd730c3a35346ab4a278cd20772310c50b0c42284e27883208e5324c427e85aa8b433b8477185a1078517966b187291ac9040e08185e515c9278e1e281e113ce278a507c9d11d91282e4c88660940b152c0f249ff8b0215fc0ef49fd95da095417949fb8aba238a4fbc94b11c50bce57682f9162e0bca4f9c75d13d3153c2d4403395da24ac01949e3800607924f0c7d70d3927765198a2093b3157401845539296154a4ebc2250e0926964f5869293371f44473452f95ca040c0ba4047853e011c0624103820614bc5774397892e0e5a489c61b1c61071e42187e1038d23063de8a2b10861f8c0e3c1c703c90f7e1ef83fc835f343c68881ab035e0782416c0d301aa2bea40cc07f03c11cb657285e3145a194a26fcaf108a6137a2c1c4f90b12160c36fc81903c91a3e57689130d1d190636f864111811b7e57786411db61cf44d2882c8bdb1904416434193361cb2172c2e513360d02272c99b09c90a5614a86de859b20ac2f64241852a20ac12082cd1c3d0c1e4158306861f20ac187471790561c5a165c2950595098e14a82628473090414a823884b70a5412d4303852a20ac12083028beb090414a882b0be9109e14a8241084d0cee120829510560cec720447384820a542394301852a090418042ef852a09041774237852a090411b430d852a09041868d588de3002c37846ef80161bba36dc6410db5115632084548dbb190436e45df8c82177a2f7c6410bdd1cd617287348e630b94398435793360d5a1acc99b1d1a0d624e9c2e51d7127461728eba928715d42bc81de8f7f250c33142598f7e096457649c1829205340ee49bd82aa055c0ee47298e5207924ddc3db1de126e657486af0e1e0922456c7d5115926de3478b8d0d052476497891c935b09ec14081dc9357156447349a9827a18224d3caed065e0bd24d2c5331dd1268e3b686528583090414a82ef006a12ea15fc2bf05822bea4d0c94b12510b0e1618e1d1c0238224ccc6411db6115c39e86dd0bde134432784b71331267e37f8b890df926762fb8a148d6b1ad457449959456287a375c953129605fa005c2950dd6267467d8883132a002a4cec2cb0015220e0bc8ce685cb3acc4b98eb4852b32b41728cad195e220c14a8ae89107040c57242e595de14bc657424184821404172482b9056220c576499b9d22251474749999e7609a24cac26304b51f7e3ef8aec911b088444648538402214c3118ae4932705044aa498789ea18340d4883c92ef050c4bac40907b925b625d8ce892c3050401c495f95d21c3c322812f0e05069e0d389ca92bb077c2ed82e915d2077c2b382e292b70cbc19141a3838e068c47247f790fe17fc3fb82e892b32b9434382fd8c460bf223dc1df006e17f423d49578156028c17842618a1609824aac0550071098634688d704c2253e52b885e807300e433449398bae194a499caef03ca1e143dc81cb108524965b485aa92472bb43df891d8a9e14e2489cb6b0a45243e20583dc921b1f644e7490b95ca28f42f184b4920328d441e48fd849e235a47dc83d035220ea475c50109fa19a4470c14115c9236e3b9876d03e604d457248d784ba1a3246ac1c70346239a468c03d0cd12336090811d0b4d069e0d389c28893112c22448cb8402050c0f94851886e2142464c43703ca1ee44214817902e210a463c46708911fee10d87fa82b3238c32588ed02b20792460cedb0e7a20b422bcee91dd6135c7688ed484cb1eac34e423d88ae12c211bc23d046e0992133ca2b107e2d8c133434384020d0c57448bf9c1238720bccd0f0342344201fcae503c2067401f8178917b0ebc45dc873101d1fb627d87ed1019219e7628ed48caf219c32b4853840e0804429487d8c0217fc43e48b99a1e1a6468848b79a72350245ac03902f122ce439880c916308840f948af814a00c2456c7af0d3922ae10b8223076522a6146828703b9229e10b81f29147218c5c98864911b080409a81f29117393472848839b8e09646e4482b9b8e)) (q (ReplayFast.packedGroup 6 0xf4430789750c6e1df43f98a8d157e28244b889430ea92fb64b187d9139915ae2b5843697d718dc2e84049809219a23b2c39b0eca0f9421b8be989f22ccc4514bb795e20f3c1e983d1149a2da43ec8b3708b21d9421b8bb7062d2cde57886a7166e10fa5f3c6b90d6e2d7c2fb894309e613aa2e8c5a90196250c01b85fb0ba12f96571834d062d2f8e3ae86370d6e2d7c4a184f30f2216cc57185a90a1a2f8606b834d018d2ed61cd8bb497bf0e6c2604bdd869a0c5a5adcae3069a0b443ae8943045217ec2068b5b12aa01543698669018e04a4280803d8b7e169a017c03d005d2f6e07e835c97b3041c4324bd78d4a111422c8b1097ab00f45964bd3820619825e8c96f11592f3e4978aa90afa26825e6caa90afa1d523cdc1df1286142c279879a8a570e1c295809d870602741c3433b95de2bc422586a701320e2a181cbaf178e3154181861f05920cea5e5cd6f1a72179a5e4c5e70bd317a4169411189f6079207cc11101f20d72164c2c91c292f1e71e8bc71c7a225471f4bc795da0b5471f46ef975e34c4377461d9aba18725e2cae30aa2011c1a3834f07652f0e574886d10e610dc5e0c549177f2ed45dec5ad16c616c25ddc84902fd2ee60908840976f254c43444c18da219542d4810f09812ed626086a4822f03f408b4bb395da223c497868297632bb43db8b6a975f349435a8d26975b2bc422982d1087d2e9e1998318974b2bc424b82d109bd2e8e28588a296c32bc45b0843c973f0ccc5bd4b9d8a1a228a5cdca0f1db12e66519850e972f18dc328413f828e04fa5cac62314352e4649788c2971f17ac1664b8d95de095c229838a971318941724b8398aa12ec57281af01b60bba5c0c21d0fe12d1e10e8143040212640fd431f863e2d1c18e4b7f8ebe2bba5bec34d06352dee1a6831e96eb126c03c4b7391ce2e94472469d83be28e434e4b7185be0c5a5aecc5516b92dbe4e98e2096d72bb449e854f0ae12da6229836709be2cdc3534b6791361a725b2c32f06392d865a9844296bf1adc35c81de96bb31f411b452395da24ac291474d949e258c50d472f8ee61cbc0f846bb8e9a1aea5adc63d0ba10d161a283290635274619389d096b3142c2bd879096af040c2b74b5190ae040c3504b4d9c6a17547148e2b110a382443d85e516970b4c6b68d80969317fc4e74b438c8a0792569c0fd07050bee286805510c9013e178804f05f10b4e41582d2853720ac3798d5d053635c438b8d850e3a0bec27f89d30e46388453a8e350e6e391456985ec859b20ac1664b4190560bea38ac82b0e292cf6415829a860720ac18145f5905617d219dc82b06752cee577845306c20e2a59acae301ae0322599c6a50b4e041c2604b2f9da2139476c86410e7a3b142f68ec10a663ba2596c0530cd1114622884b09487295c5214b2b887214243c3484f927a13f42d4471f9c12388c2ea87191c8a1c7c72a87231cca29d473b87371572213c2f64b298bae14ba593cae300b60492592c96b152d22de6b8861d0c5e22da591cae90b8a11124ebc099012e0e22289c1f30a26275a590c4370b9213ec4014a8f8a122a3a58ec55b15b51c1e3be86bf03be17e43834b1b8f9a23cc47648859c5222147154b198a16217a58bc9c3174e2712589c3931da1196632d8b650cb12c461c1810382062ba2586c0ed01de1f7a502c5090d0e19e2344ca0515d91086342868908412c2e36385e304d52a2e1ec8a8b0ab223a202fc05f0715281650283e495332bb44798a98961310ac2ae8700960f054427345578aae14ea582c591101d2c0e2fe85d08b7716f427c85a68b6b16d42dd84c696032b8c1a680550cd2029c14f482b9b1e1dcc6c6425b9056096c57f8d0484b7096c68e4aff9a1e34445998cfa95f307dc01b49b79dc226dc7714af78af21e4257ac49715e70b4403c465f95de178c3de865f174e14da575c11f03c92b9e191833706522bea570c963149e28ac510419f833e066c57d4adf8a8a140a56ecafd0e2229dc3524adb91c62e844724ad992a60c5a56bca1f1702285256ac60506da0d72569ce551dd2399476c8e771572283a568cce909522b9468c8d1b02f233ec23745138a2607ca567c34d115205fa1f1c3e307f92b361748674957f17fc52789c295331eec3474a8b87b207943e888ec93a30cc457d470d82ba2a62379c70d0de6358c6b28d5b1676353249cc36d08a6111a0aec5ab02ba16a239ac03915ca07dc33481df008624e2398ca8b15e10d061a0873486b30d6439a430786b21cc2169c2d3060d0b2e1658d1c9057096c68f473593a21cd2272c9d11d950c462728e711d090c3e187882b0622384a559c30f1c1d274e1878e0c89cb13944e943579d120d5a3b9c77315d12ac62b38ab291fb005455847658eca2ba2167c287059e23f21a1c93d157d081e10082070686194a540c36311f9236e3ae88da91c31d743b9876d11c207ca3cbcb390f2d1ece31b87b28f2b126c3ca46e7850a1b9a255caf112c625cc2558aee84db0034136445b88b2116a539c0e91501278e0298a7284970dcc12549b7878e278a2aac9b715d914fe359853f0aaa140a128c6b5028a1d140f7407b84a22b6c03d44a9852a12a2565c225043a267a564ca3311f52b1e3de8a2b10752b164a9894b063925764ae8ae895870fcc1f78afa958307045784abf8a9e2aea55ec4f91081) (ReplayFast.packedGroup 6 0x1d92601c409080e0fec57486b5079e0f4c1ea83d1087e10f457180970d5e07c44538ad904062bec1a388bb062e223c32445318a62077a600c56717f91ed64a2892f0635064e3da896903252ff63da81928ecb153c3b24bfb945628825f8c03512da0bba5e7c88f179d1f3e07680ef0f9d2fae54c868896571ed429c46998d320792542c5070bee2a140ef47cf8ebe27343e781e495f310dc45147c58d9e16bc08281130cf11b3e083811f0cf1118640184f90b9100f627c803c88931dc43b48afc809311842244021804201222fac1070cf512162fa861e84631a5c11843e38c722d621c6c1070b4d02e605c81de82e715ec27985a880cf10dc5954029927a2bc403383cf07922fac35a81bf036e2ba42a7817305be10d4168840d0f8a07dc1c58383090a00a43ec85ff11762afc2e880370e02049c52e417380ce2fac35a83cf07920f4c1ea83d1071a0f8a014cae90a9e1ad449e83cf07920f4c1ea88bb0ba2122c3b9876d0fbe08b42a8802102e600a433445d18e1e1f7a242c3cf07920f4c1ea83d10c1e25d42ff8ae300aa19a40b381f30a260894565870f0ab61f7c57c8b2f0fed0f8e574854f15b22ba42ff88370b8a2fec245438d87a6019c5f58bfd07a22b8c1a68a8307aa229c1e783c90c1e103c1f186b507a60f4418b85ff15d20f3c1e483d5149a0e3453e833b15ce12143b986cf0a251216574888f17fe17fc2a7893d09161c3c2e88c00871b0f4c1e88317111e17fc574854f127a0f3c1e483d5149a0e343b981f315962fc41a18555067612121c6cae9062e223c5ff85ff0a9e24f4322856f020617441c68ae7180112161968484980316a42d3857b123600dc5458abf020e047c3eb82e90cf52ffe2bb8a5c97fb0f441ea806715e22fac35a81b715d22b8c4538409079e2edc20383fb127a0f241e98ad9117619244478b7106320d1c4e88afb0406113c0f98bf3044a1fcc3fc4bfb8ee6144a5f5c06707a229345f587f1044a2ba457187fd0bfe2b2c2ad82bd141a00dc285867497e3156c46988cf157e282401b857b12512b664a58ad897d70f3c1e88bad127a2bc403383c907aa10245f582df11762ba42a787c517de04a25f5cbad127a10fc21e8459071e2ba42a781f10ee615bc08183870f7a2faa5f7c45907820e3c1c54beb8f8a2e842b84be78f6a24725f1c9e703c921ee43d81e4842b07f410a81f297a323344004bc787a60f4452687d9178e246c56c48a783fa229a5e3cb1d157e2c6401b4bb795e2112c22f86a6975f1c3c42b887903c9202637489c28c9f0484404438d95e2112c1c68099088d12de32784b697072bc422584610d512d6e225844f15f52cce22c8a7d07052cbe3eb8abe96532ebc5c1471f978e3c9438f49999e4a2cba177cbaf18aa0bba14dcbc71e4a0a6a320cf250c8120ae792899885832ebc62a82c08bdb3c942f6461f978e187a120cbaf18aa20ac1204721978e1c8227fcbc709fd08e662a82388beb31545d785f4884f31545d7842688e73154239430198aa2ebc180423798aa08da01acbaf00690c365d78c5506191bc65d786f080172ebc0058d331a95134679284d0896f3c9425b479b978e390a28ecbaf1a610bee5d78d2e81832f1c722406780ce2ba417d80c10a3a2244449879a8a3b019c17d8af115d2153c28e82d10ec914761e783d507a20f4c03383e3179e22ec28e8648909324f428085a88ecb24f43e242fb81220f3c1e4838715d21d742a78103079e0f24048838b08b2198435c86b70f36037c1dd896f1159019e57882fb079e0f241e983d1111e22440338bef15d21d742a786af091617145b88953106d14761e983d115b102e601b85fd1385019e17d8891112617dc4478ba115e20b7c1e783c907a60f541e88a4d16d22cdc22c844f08962ba43ae854f0eca21242458661127a2ec457183191652250c5b880b9068e2bec03380b50a0214745998a0a965324f4081875d098202dc05a81710bae13f427581de941710dc45140678bae040c0338b2890930bec574889117cd1d9657883d105f6223c1e9884916e1019e03381708ba313e427981e5006e069a245c24917ad0bee5e88af1079e0f245268a0b17a22bc41e783c907a60f54526893d05f624f45e88af107a60f54574854f17c6122c2e88ae312aa10340dd8b468ba30f241e78ae90a9e1d7449e82d10f8a2f5c1e9863707aa2b8c3b284590da60e0c07e840d03ee015433485010ba11d961688ae90a9e1d7449e8661073613042bc8575006e2d6a245c48b036e2bc2245c3d115e22da4574854f079e0f4c49e843f08b20f9427c848b168e2b8a245c54f0eba122c5f242fb979e2ba43ae854f17ce2edc16887c517ae0bec3b2845914f60e0c07e840d00721434451856b12a21f6442f476585a20f9445d42fb87920f3c574854f0eba24f416887c517ae0f4c1ea8a4d15c61d9422c8a7b0da60e0c07e840d03ee1f645f585010cd2143417d885f12a215aa505c93d17de2f3c574875d0a9e1abc5058af117de2ba4357854f0eba24f41e783c907a222ec5f88bd70e1e2fe43ef4a0b94161f645eb870f0b8a21a45fd82d10fbe22ea5fdc3d307a22b625fcc45317ef0b445f94bf5919a0f640f281a90d21282e5748a7d14162fb25f9c38b071e1a9a5f8cae90d5e153c3ae8a7d0cc2176c4a18a5d0f352fbe57486af0eba0f3c1e483d307aa)))) (q (q (ReplayFast.packedGroup 6 0x45a367ca7d0fb91a1e28287e68cf31164599843f0c3f03f42064591925624a2296ca7b14ee2bf2261c40d062d11ee3ef840996da04a21eac33715f505c60b88aee87a717cc30f43d18f5e27821e7c1df079313d4329426b97062bba0d2ca8d157d061e35886b303bd04ae47b855480c305fc2aa404595e20b445b44029808a01840148ae50aea15e401b862d149a1d4c4ee40838d9e169a030c18708161024574854f07a200a457283d515e2130c1e783c9149a0184497888f12961e4404186b517ae19e458d881a81072bbc3118ae9149a07bc5f782250ade1644081861107c901860c3840707f62ba42a7804507a200a457283d515e2130c1e783c907a609ac16f812b11222dc418c847b01062bbc19d8bf308b2113c57d80610d6a017433083910bae1a340d2426b80522b940c3840b0c462ba42a783d109860f3c1e483d3149a1e4434386b517ae1c3c13586c710362a3c284852c8d0f061c1e883d307920f3c0148ae507aa2bc4261879115de2ba42a781ef175a2fbc571856f02060e0c1c3844f115613f41a387b51466256409446798c462a3c5bc859080c307bc03081f08a5b2de433c426b8e161c4457286230a9e2c6c375868712a225241cd884714f61b4c26c826a830f061c4478af105be01143d58ae288f72b943118ae9098613f4396418787920f3c014804515ca2bc426187910c462ba42a78a4d030e1ad45eb805d0bfe2b8c3e5881b0a5a11cc08189f507062afc21a87d70f5615dc2bd847a830f0f441ea81ef030e00a457284c315d20f241e7879115de188c4048b330206120a404c3cf07a22eb41ea81ef044a2ba42a783d310fe2a2c49083e48f971f4442447ab87a60f4418b834d178d1e463c88ae88dbf1e040044621823e169a27bc21d03dd09963e582648997254c32441958aba2b6a022c02915ca01143b68ae880bb0e2c1c3845917a5011649e802915ca188c1e483cf15d2153c40486b509162bc42d6871109960b7c022843505a20b6c52e8383020601742b7852d03ba29ec1ec881b03ee1a440ca87ab11da077c17189f510c609aa265cae900522b94405802915ca2ba42a785ad15de202435a8af1079e0f241e88a4d08122fcc22c84530cc2175c31086df07ca297426584f6901729cc310880a9243254c3da486392a2252426c484993ce2712404c02915ca20245748a730c42202e1dd8a5d03be00dc59744f795ca13dc2d9812117b12026574854f15e200a457283cf07920f442d68aef17de2eb42b78103070e0e3c21e82df127a00a4572840915d2153c1f284f70b660484407479195ca188c27e872c8f171ef42b846e591ee26aa36fc621077502d636080b48d0f254c3da45ad95d229f42c2c5e30add11ce572868709ee159222ecae915610d6e2be859f15c5098667d8472848f043c2d6409f868e0c9c18d402980522bbc578809f05a20b7c3b28ae883c7153c0e8ca7d048d027e04f835b178e300c0148aef07a22bc40f18ae914fa1174133854f06b60f4c22d809f079e0f545268ad90dbe28340e8822503de07e413087730ace0eec33086450aee049c4be831911d214e419588c083a32bc457482670a9e1b943b9858503e2164413083bb03a11b965748a7d0a9e19143c585090a162d0c1dd8b1a8dbf078c1e983d106b62b640148aef15e22ba453e854f08b6300c1e783c907aa293436f822503f2232c3b9848b0dca2b6c3e68b430a12233443146df87a20f54578835b08ba078c1e98ad9180600a45778ae904ce153c04f83cf0f221dcc2c281f11016074413083ba8b231644400426183ee09820e8cb1b03a20f6436f479187a60f4456c8ae904ce29f42a7845b079e29343228791109204ac44883bb05d22022424cb1b00ea2f445a1480981ea1e2a3c8c9210aee15ec5fe8ab083c7027c601802915de15e42ba856715d2099c2bc81e31285117604f8c0315e200a41e783c907a60f541e8890f149a2bbc574854f08ba258c56c87d915b62b8c40485250ee6122a22ec9630af215d415e87d90bfa078c05c435b813e00a457783cf07920f4c1ea83d112ea2ba44b18abf15c61f5c1a683170aee15ec55841e387762ff204fcaf100522bbc574809f05a20b7c3b2409f80522bbc22e809f00522bbc1e88af115d2300c1e783d307aa078c3b9835b03e1078e0148aef15d229f42a78c030cc2176c0f186390a161e4222ec9630bfe0af222dc945125e0c621adc26715b2078c0fb826184c21812133c6330bf22c920f1c3bb016a30020b8c7e30fb9027e578802915de027c16882df0eca2ba20b5c7d9157d02d62ad8ade813f300c0148aef07920f4c1ea83d1013e2ba42a78a7d0eba198408185e30c6e1df45e681e3063205c405a8848813f300c5f8802915de0f3c1e983d1087e10f422c809704ce2ba42a7875d0c8a19842ed86370efa2f3418b831905d6027c22d845d06b6254c3be863701422934236840b02d62aac260c50b077505ae2058a4d0c9205ac284878a84cf0f3c1e8843f08b2300c0148aef07920f4c526842912c61f645e78317063227344a9894513aa2b6c574854f0eba122c33084c1027626144c683330b9221cc1334bf187a60f4415b8bcf062d11ce2398bf097cb15f45f24c0198022ac2601c02915de300c4b187d9157d30262858320980f2ac4602c50b1599300e0148aef15d22bc460182d105be) (q (ReplayFast.packedGroup 6 0x131c2da89df0a690b1672e8e60855b193c407811d0b61076e16882ac824f06dc10e861881231434062403d95e22b9401e809110262b8a01ecaf115ca00f46258ae2807b2bc4048849b15d2153c571822111b600f4093893d15ca02444b9896315de2ba42a78ae30442126c46d82c50a4a080c09a81ef042a35e45ae8ad105f633a4131825b0a3a351c6a68d5b116e36145a08d371a8229046c082d315663c4c76086ef0de62cf41878ed10c523bc44a9891b03b639fc0e081bf093604d420e8a6b100e2b3c18d83171c963974045840d0b422f5438f41db949a076c2ae8559024a10dc5ce41db8fb20884574849b11b6153c577893d03b60884574849b11b6153c2c188cd17b1160e1ec88e683b7169c27c83d90b0603bc586880b08a6279c61a403d83b6156401e442588b230d2162ca5d0b5213cc01b412789362b940488135149a2ba42a78ae3044207bc46d8425024e076c2ac803d807a08ae21b883683b7126c11088db0a9e00f43ec88370e5a23ba01ec93d069a29ac01e8a8a824f2ba433581270dea1cf2093cae91236049c33581db0d6a153c24d85ed08ea1a84352824918c2040c1628a7b01fe08aa39ec8df138519ae4a986b50fe619ac2ae8125164e143457c466b8d6a17b4381412792361ad4574854f0936039c09385ed0e061a84352824903b6040c1628a7b0cd608ae1158a15156e2ab22f6c9530bda13e44cd45ed8a9e24f42d3899b0242041c2df8a6b11451096574854f127a29742d484f909e631840748425151511d62fe86b10e01109627c84f318c202e42fe86b10fa2237c62742cd929620da158c5770af6077a048cae9059a2bc424d8c6312c63b047898e5d1af23b443148ce904c6096c28e86ef15ca29347788ae3189617fc3178c7d08ea08dc56882fb1a8e10940df86051a6e10340488d411c9617b44b9880705621a322f6ce151176316430d89af1cfe1e5c614442595e2126c2ff896f040210944b88a4d0fe208945658c5110b2156c01b80f109d517ae439850910d502464b18aef12e629340484475840207dc0a08037014207e2212c63b083f0ba40fc80a18ab62b2a048c45306d612ac61a80a1013211b40488475084a107a204c40916190b365748d7919d2098c12d86ef0a3a319c5ae8ad105f6351c3798b3d15ca2b8c5788c4b1a9a356c45b8d8516820c3c2ff849b19f611bc49e8c6312c63b047898e5d1da218a45268ef10a9e18bc63e8b29135636041698ab3059a318c4b78bff006e0ba45ac42cd9cfe31ac0df81c11a6e179c2f582cd1c16175471180c10e321c843918a75183e399473b8ab91332283c5368ed91ce61cf473085ed1dd23b844d787cb117217741208c310f3639447258acf117531ae57885ff0936258c577896f12e61fc41128acb0ab60ba443f8c6a983f382c72a8e571c961e6c5678c1f1861266e40d83d9133531ae57885ff09362eb43f88acb0ab21f7a4d7cee3098e26bc3724c6992c62bbc229836b1569319624d81bf100e103418b4c638bfe0af2630c3d103bd1dc649e8a2f0ee1317e1ec834298bb23dc3484c5b806a145262cc7d912962c6458e803698af09d42b0460794a2181a62ac21d036e1fc2629cbff15611dc63b886629897126c6254c51844a2b2c2ad8c2c989f206c3804c4d92c62bba625c1b7170131263eb896f157d2c3e2ff899e82eb05dc5878174988f2b4417d4c459c661e6a621c0fd02e930e61d98c389883294432e4c3f81aa2bbc1b08b5b08fd30f63178d6c987726b44684c3996b630d2070cc8d01c2322a61bc2e9143530d6577838b163e0e12601c103180512c622c84530a71113e571841d080a2c5441684e284170fd4227820a866f08840fd420b866e082c258475986de0db445487588a572bbc06980d50a560f2a38fce010e3d30ce2638ec1109505c65778a7d02e103963db886d1081038e07180e49863186c7184c2f806e2852616c1df01ea2b320bec17d03bd30ae574854f0b82170c56ecadd15d119ae381866a8a27144c3b986a48b77206c2dd88569853380414d4c278a1600da3a6ca2b0e99309652881f0822f04cc08b4c23844e0312610caf1036e126c5b04c1f9c2a38721e2c3c5071530765548ba8983707f40fd4c038ee615ba5a9c5770af61172404c6b110110e061c38b5307012ca66338ce9180600d40028b2898330db42db4c178ed2122a43dce291c56221443d4c158002181a609cb43048f091c2d4452b820214aa489c9130f35304670e8c00932b25cc4ca4993851a264a607c2e9142926561b0899515dd30366c28b409817346417d4ba994322ea450a4c0398ce33a457282ef0bb90d561aa8d10980338c43cd4bf188de00d2230c93d08c12f5e50d8b87143d2f4e515896312522e1c50d4bd1806a350a5e5c0350bcd11f6174847c978f179c5c74b699c621e6c7284b2f90fa2a4a4e4c75f13912c966878d11035e08b434c49ab9a8626aa555c2250f892a3600285dc935735345208d5717950d761ae81dc92fb360416940e581ca2bea494c9631329212e39b8a0f109617b21e3c3c5078e07822cbc9630b2d118621b8460915b13e441e486392c6218c5268b871329218e5268596909325cc423c59715dd202e1ec83af03ca10dc5c987b70d2520262fe8a968dcf014c37347ab92de22b23c8c219053d1b3e3678aee8e5b21cc1ec41178376) (ReplayFast.packedGroup 6 0x122a619c459166d30c622c8bf28dcf2eec3af441b8dce106a614c873114604144204c258c0a18220c9c0290325307e53e812a9807142c57b4bff8fe62f62095c54d0255150647b85410aa90d5e739835697fb2acc7104bf59cea0d5a0dec029032501be0de806e97bf14244324bd9886e0ebc28488a28e0f1f4c3834bd58a9631725e3c87d03c92eee2a588f71185048e091867a9773077c3bc85db0a6d2e7e302820103f52e76357881b08892e4628a8c3c96af1e3c0ef850b0efa18025a3c26503c91b86357881b0dc10c4e2ff81a685ff0bfc1894ad18bfe2b424d2c1af181515a6520897c832715a40c98aa3154e1d2c4d24343927a13cc4f941938ad2293401e849b03262b8c572834312222d1c5ab41938ad200f424d8ae303262b925aac54d0ab215ca0c9ca4d03260d0a548c3a5073e10f21a1c93d152207040df8ae9089e0d0c1ec8b550fc52a46574844f06860b4447b8a9112a60d3445e4a91863a0bac4608a9096ab26b40ed48c196aa10fa38ac9731759064e49e88c10fe208841128919149a2ba4227834314520b4419588f716b2064c38a856691832ba41a188f711812d6613a8a8296af2ba41a188f711812d1e574844f06860f6445d802f049618125a0c7690c29078e57486b70eba078a59ec9690f210cde1008135066d2c5e11b846e962b28a41744b0f9c422c0671a851c95f3397431249a5816a2ba453e854f0eba2692567c2d106560c624cbc2db05ba30922ccc40d0845064e574854f14fa249c48c8a2903260ba46298a1b153a142c38788f70ab215cc1908b910b32265c2b749a583a21a94385819303be23e45a183d90f9a1eec461893715ba2ebc4d243d596fa085c1ea49958c0a18622b4c03d0936293449e87bd14562ba41a188f70ad210dc4518845020a0f622b4ca4d089e0b445158ba90c7226542b4821115f206fc5718a29159d2be621f82eb14521ea20e8cae90d6e0742442cc01188a22142f985e5171d2b565748d370c5e2f1a295c52b15dd2b463ec8b16956f30e45774aad9cce39da54fc8a3020a200a544c5c5097e29dc11941ad9a1e06b46884a858be2186c600457f8afe027252ec34715f5279e06780d301a230fa291c92b0a4626be5b686909357064c2fb40b58aea02d21aac3551a1d267652881f88d33343c34c8d109273103430b48d785b6235a487c1e507b215ca47ecc0303e11b3657686cd17bd23e62bc80d915091c5606f80d9153d0cd649783348d770a345804013837e004c35d430f8e2a0c3a390cb3d061d1c5e38a871689a32cf438b430989a20c2217fc4d105fd0306060872091bf030472b451d81823952165c2cb0a39096e12d851c904b361c5a042fb9a360bea40fcbf515d9202661a8a888c7f24e457841838c7e060a3c8c89117f91d962be8bba8e5f06dc5a3472d88ce0af2371c01111f9121e1af813907d2243a106c7730419045e1b781168417121c105464f92ce2022133c6b104cd113e3b28aec86c71ad4397410f821e2ee2167c363059d026601b809888972d5c1c0441d881a10f2017c141005d02660ef8ab107021ac40818b02807b00f404c8579007a02643a9803d013229342ba803711be2852202c03718c1026604c8ae88307142c3be8858813300f43278a4d0132060c5548b87094a101457887d911762e8c28584eb10da217c412881f12a60efc3d14405949a00f43d587d916be1cb21c0c38115dd0efe1688b648307293401e8a6910c61eac3ec86af0e5a03644d7899d146a25cc3714099807a2bc43278ae5055e0adc15c809903062aa4252831705ba0b6c5718b7d018e02ac086418381320ae415b82af15e2193c572809d0306126c5784183862e0b7416d8ae316fa031c055810d836e310204ec92b1341026615c82b7055e00f4578886315de1eac3ec864f15ca2934357872d03ee18fc0868aa9094a0c5c10586e505ba10341b680fd068a027404c8582813b29345eb89ab146a1074202809c821b00f452687ab0fb21abc396863f03ee0ae415b82af15e2218c577864f15ca285450c89730b0628d420e8405021a126c578410d84160ce422789a1081a0d1407e809d813a1e4204cc1f715ca2bc4577820b080a107458a897315c60d3404c82dd05b6103409980fd15aa2b8c5778183021a0a7c06980d5105a0efc1e5409995c60d345788aef04161ea41948791089630d404c86a68f232b8c416879115f508be47c822e935f17dc50c444f95c60d3419d844e8a57034c06a882d0a560efe5ad83bf18691b06360855b0efa13323f3c5050fcd26ae3be81a493330b4419787a891bf18f431f8c608c9f00f4526864f0aea15e401b8c610c7a1d4c50a42f785ee031a176cacf037a0b4456787a901120bb433b45d98b4e2c342ec464f949a00f43d587d9127a193c27989f315d121ae49e89f309e62d7a3ffced10ebe30ca3cdc8a3106e14344a980c48dc72ba42a789430eba1f643578a5d0c9e122c02e85f7150a1d5440d86e30f9519ae140866a83a30744574473d8bfa0af20ddc1bb037a26b2396c0b90e3f156c3ff4137826e04cc0ee46ef84ea0ccc5cf8b4f16f919ae09b8bd48c9f02d405c45ed955228522f4c77d161d16d616e85b4899f1df43578754866b0cd426787b48b6b10341b681168b0718dc3be85ff10b2267c285855b006d14d66b685e885a73b8477189e51dc6))) (q (q (ReplayFast.packedGroup 6 0xc2c572806315e2064c24d823100662bc41bf81bf03822ba42a7893d017a0504528840d080222ec1d2844708b20f9205ecaef07ee2b8c578837f07ea023c4538345082a100415782b705722adc302856111d6022c480884d01790d1657488bb0ba217fc1c984250a250c2e3f882250fe61182154c5d1121d018e0318af10463064c25c418f86161a22031cae515e2064c574862f1a9a33a4131825b1a6e35146ad8d7119f634140318b5d08de0bec6a08a41104a298424d857f031e002c37b830f00523bc4019861b15e215fc574854f127a2c347258ec11cfe18a46bc897d15660f5438d812b09fe1a6401a82a91c16175428e872514ea08c420082af056e0c5c16e839314a230d41c3843511f908c630d8af10afe392c7608f131c2a387460082b51ca239dc55c8a0f0c823b145368e731cba39820c7c93d15d2153c3be86370d5e1d7424585d1010713e40414033805224ac0de8aef15e2126c5308ae5046228d41fb837f00662b9401481bd15e2126c530823106fe2bbc1b0892715422a940c78459072630d20c7cae9145228d4495891d0f5e0ba450d818f0d62077c3f38128831f2ba457783f7146a063c1748ae90a9e2c3457783f7071e06040ef87e706890e3e574856f0d46168c1418900831f1e7c09440339432287c574854f14520ba40c7803317aa071a1bfcaef06c20b44229851f06130e3c61a4231805224ac0de8aef15e20d8424d8a6115ca018c574854f145214a4577836115d228a4495892707aa08c435a86b1175a24743d782e903be1f9c094423195522a945508919124e2984577836115d2153c4958309140e27c42c1838f077208c4577836115d2298408180fd06fe15bc5f982d1081a04a455588e084630e0c22984b102561a0c3d788f10996100420e8ae9145216445868ae90bf2144c09482830462215a2c8c3e303bd160e574854f15de0d8402e838716761da408186830c2a1a8c2e884f90f8a1a5c2d78b790be90c265528aa1124e2984577836115d228a42a7892b0b0616445528aa1124e2ba4514854f12562bbc1b08a6102060dfc2b78bf30ed20b44094891d0d060c2430a8a250f3d16461c1845309621a0c3d782e91436289441786150ed216a22c1caef06c22ba42a7805d186a2cec3b484b10d061ebc30a82e9144a286a294c7710a5615fc2c186b50d622fbc29486830f5e0ba40ef8a1902e628945a0458387aa15fc530852b15d21dc4514854f12562bbc1b085290f5e0ba450c8a250d0623c430a8857182d16063be8637179915fe577836117f114ae4a68783001114a65778361123a12c45fb441d828204f4302841c899722ec1d74401850e235a1eacaef06c211641c98c34876b0ee459d430b8f6e1a3a0dec1bd15e10c263d78831186d0ad672e8e64834f069c0f242a99a9a2b52134ce1d16d1048e1848268817f2ba40148063146a18dc5268583143502f63ec89d911c5026640085090245018e05f8ae5032600a401e849b01320ad40318401082a0804577820b06c22ba45a2828d0552201c18a830b0cf207d42658aef06c22ba457182170a9e14ac55b822f0aa9018e0318aef06c2235c16e8a51184a25545714063805200f4200841515ca08040c9849b00c607d405e8ae2856b00a404c892b017e2b940c9803d0936252c1ea83b4817b2bbc105836115060ca410b8ab680c72bbc1b088d708021054572820b03821814528896100c60ad455b80bd15cd132e577836116760e3c3a343b591762bbc1b08ae9149a2f641da822d05ba0b6c1688a510252309422c8ae3004211fa1eac8bb12560c541dacaef06c22ba4618812908a62fca04ccae503262bbc014803d06c202fc24d8099055e235c265409995ca064c5778029007a0d8457480bf0936026457988bb076a0b7416d8a5107aa1822031cae5040207cc61280631169132e15c82b712c20c5c16e860687ab10d41c98c34876b30c418c893f0251026601488bb017e2b94100819315de00f41b08ae90936026411287f103f206fc0a0840d18620d141978ac50c910266014803d1a6e2ba431780bf013200a445d861b1c2a39fc57282011af233a4131825b1a8a33ec682819315de00f426b83610c5229347788ec10936002c31d87b303e61ad40df81c1044a01d44d682d1086a380472e8e4b1e2630d458983b9076a0a6c4058d41045a269204cc8bb07b20e4c3d588590fb2142c04c88e6868b0f642a785548133156c04c40bf95ca126c0c98029007a132c2948401082a2bbc1b08ae90c6e082c52682b9056e02fc4a58aa90b2215fc57185810a5600c42ae8b1b068a252c3be85eb0a121f4c61f8674868b0f6440d870711d902fe15b8aef06c20ae4200841504160d1455b80bf15c614ac1ea829e987f17e44ff4b9391d22e4c473452995d21df43578a4d0a52252c5ec87f28a5300a4526819315de00f41b08ae515c62ba43be8637160a132c294849b127a2bcc094845916da2ccc6188bef186a1f7c07e840d076a08b40f081eb0041132e574877d0d5e293415784cb129630fa265c029149a064c577803d06c20abc3be8637160a126c49e8c5909960efa62ccae90d5e04a45b685d10eba122a5e6c75d17992fa6574812b0a9e24f41cd875d07ca207c5f44c5395d21d743578b4310e62fa2628c55d14fd31063028336987f2f643f94bdf886e2f7a61cc54f0eba) (ReplayFast.packedGroup 6 0x6442a7893d15de29341b0857f18620d120c2c579068504b65268083005205f40968891112617dc1d18a4d010600a40be812d030a2b9444888930bee075c57181f700662bc416f8333063209ec6204185912e22642fb8c1c825b2b8c0198af115d2293404186af15de05f416f8ae5030a082c1ae82690806105c1b08bb7156e279c0cf8209043208ec389812c84d30614578817d05be2b8c5728a4d010600cc5748269069a0c5c1468287188109a616f86af03221df40e7c7f3086e228c41b80f10a0e254c0f28617063a1edc49f8840830b223c0becaf1149a020c122819315de0d8457486af0eba153c1c9805c82f3382c134412d98722ba205ec4f90b55020e041849b15e1020e019812d0816020c0e780bd02f2224c1d14179817a00cc096840b15e23c4c20c8d4d1a6e2b940bc8ce916ba12a46058d411aae35e4574862f04c6096c6a28d5b1ae23034520897d156638547108e01169a186c7048e1d1802237c00586f7061e1c64060817d1cfe3bc4760837f056a392c3958e5114ea18a473b8ab9141e19047628a6d1ce6397473040bd839e04b40418af1030a0b7c574839f074e193c54880bd03ee0eea0c2cae500662bbc1fb818485371ad43f841cf82fa39fc6bc8b5d025a073c0198af103262bbc57283f70309073e700803308162ba457881931d8218a43178d4d19d2098c12d8d371a8a356c6b88c0d15ca05e42548c0b1a8229044be8ab300161bdc18784191c2a388438c8d57169a030430d8e091c3a300446f872514ea2bbc1b08ef1072630d42298e4b1ca2399c73b8ab9141e3c4c3208ec514da39cc72e8e60830b2ba42a78aef06c20e4c61a838115c61164081822111b615ba0bec88f006604b420c8ae515d224ac578819315de0d844a583930fb220dc61a885f021611642298128825b2bc424d8ae500662bc4122812d02fa0e44571417d95e20914019817d127a2ba42a78ae515c6088429287730fe21ad43ec819109e616a42d380f51146217c0e785c510e2254446c87030d4a061410aca7b15b9064644888930fb202e20becae5111a2b8a096c88f048903fe5d08b6a81e738d406040838106224444982e8810735e4572803302f233a45788b5d0952302c6a6826304b6351c6ad88b7181a2ba469b8d41148225f4559800b0de60c3c04184191c2a388438c8d570c5e102c7788417080605f424d8e7f026a064c5778ec10c52135c1b0854f15c608840968525042a06441018e01156e186c7048b4d068e38740608c0111be1c9453a80f305a210cc7258e5d186a3c4c589829a81e718a424d8e7f063a0c947258e511cce39dc55c8a0f1cba39847398a6d1d8a3c4c320408395e205f412282df0936020c15b82af062d020e5748af1048a0b7c24d803315ca224444987d9017203fc07980fb10be2b8c562888d0a4a24fc0414391893608842654245805200f20bec17d037b126c578417d911e00cc0be812d15c505f60148ae500662ba401e8419037a252c2a78a2915de2ba4578836107261f6441b87ab186a217c2e2845901f605f43514191844219ac57783f706c21fc446d860500ba0b6c13d8391048904b6110825081071dcc4f440338066126c57840338a2600cc3578ae8806700cc041851315ca1ad4118812d14be17fc57486b1032204b462482e8832318040c8850b03bd16462ac899e8a531ef441d45138066020c52f85130efa18dc4488893027625c45ab451395e2126c2894521984e290a289c52900662bc4289808314be148444780328a430b7c572859104622b8c1c7861712a61f6444888930172142c29045918c0204ec4b8850b077514a6578849b0a5104ee2ff887d0dfa04ec382452980662bc42948591111e00ca2c8cae3069a0abc5b845299c0235e4574862f1a9a33a4131825b1a6e35146ad8d71181a274c00586f709a2144c0418a5f0bfe00cc67d8d051c2a186c7108c7d0e3638d411b80c108de0bec6a08a4112fa382470e8c0111be14a473f80291de2165c7898ec11cba18a444888930fb222ec73287231cee271405c8a7515722e8c3ff85c50b0715643804529911e00ca289c0330c7218cc1dd44cb871e1fc2245c1c10fe1069e70a861b07a504ee09d81a6883b2ba453e854f0eba2d0c124841590ee2eba1eac34d0c2d0ea6199831887471ef449e8a2b143620ec2798566871f0d344038b70817f25cc05f435d86520d1c18e43459762314a041c0830d6a00cc578849b05be2a42185c93d09e620ea15ccb61109210f205fc361108d02f60e081bf0c0a26b4346408380662bc4530802901062bbc448889305d2223c51587bd093624f416f8ae303ae13cc285883b108a185c4a9834d10be237457485c514c62ffa041c03315e2126c572808306fe223c1b0849b05be02fc05e4231844a1fc205fc2af056e2dc205ecba115d2298445d85ff074a111c22c8bb110361c042ac88d91179020e578803305be2e84448889315d228ac3de8361093624f453e8b6b15622eb428f81f709e60e8c302883b04f61a32031cd41148100ce031803301061abc574408395ca2bc40c9893d00661df431b8a6109360dfc574875d017e153c04187df0fe5018e014803c80672b940318af103262bbc24d8b1f04622ba401986b50d661ac457883a91522101416e82db03ee29441ae403395ca018c578819315de0fdc24d8ae9146a)) (q (ReplayFast.packedGroup 6 0x16ee0a185ba813b223c04e438f96720e3a05fc371017d18d631a8c02837b09dc0de408387da020a38fc8930e3d1fd65ea8aec8a831504576412b82562bb236fcc1f15d91606357858089c3296436f43d191220f42200caf109c210f21b9c28d0fe90d461b98400816b224c05a4013801e004a00fc94506a1006e24b827f159d006600d8019035d007600f801d035d2286311859a911b06740ba4887949a2fea291c52315d921de6108aee8dff1ad422c843e84c3098437f484f8ee61d8c0fa484994ae27722a2c34d0a89211e36c8af4908b0d9c3e345d795ca182c51985d69073254c18f482984aa30d2411c829086e208c0ae483184b20bc2322c64515d1205e2c5883c90032b942ebc5d713451f1624f87c48fff2b8c1a6805b008d1f562868bc4879f0d7c24f828b079d1f161458bdc8f57295c505478f95da0cbc03982f08eeb10dc45687f88e8f2d8c41f46458a92191239ac5f715ed0e8e1d18a188e5725cc1b38a4d1435083e2ac8ada841b228c078880281030834040820e8e5318143fe471390ae1abc381470788b22cda37fccfb15ca339c25d8bf08d63127421f451792e2293c28b45ab92c616aa34bc7b113c111fe57781e104a611fa186c30d12f919e64a588ec8cbf27ec21544b3929612ca323ce7514d9181e5698aee8c03057c0f2438387062bc22fac7bd145620ea249c49d09260e8e5d58a1685070e8c44382828bab1dcc10085a88b7718ec2d5ca4f1435168e0ee848100b3270402c45979a82357445b4585840226722bfca5b15a1159e574876d0b09152e4a587d910bd151657181dd00aa011a020c041062d05de51a8a3302ed0c365ae82951a0a302c6a1830d187a2ba229dc32f1505140e35c85028a632b8c1a68b268a5315744744525927a2eea289c8731579132e5718089184505d60ba8ae4892b0d3c1a3819e891f077436c8b2c88eb254c2ae8ae301ae29fa219c1310a75069e70081a6883b152c1a244178faa1dd20d7c1af15ca12ea1fac7d915b508f61fa823c880b0a2c3b2440387da25da1e7c3e912ed0e9e09f83ed07b908ee145823a86870d0c57743a390ae2224141439f947a14a21c1c467091d08ee11d8af0868b24f427e85a68613151442742a989fa1592151c3bb080908ee184823b05461d8c2be814f0c5a24bc1b3841309321f1c1ee8a3507ce0d1202fc05f07050a8e571805b04760c241b38413092e18b41a687c715d21d6c53580d7029e0f7451a83e712561fbc092855d05460aa416f82d10252054c5b687af0f6e1cd4487840d0da608a41e742a986120d9c24b87c708260f741f3862d146a24ac3ad87ef15c6035c1a6895b1256223c094815316da1edc154423b892e0e8c24b814f15c6016c11d8b7d069a0b6c53580a9015619a41cf43a38ec613f449e8ae3069a0e8c16f82d115d2153c2ec8a6a87470d3418b439f844226521a5c34b08ca12520dac40d03690c265748aef14fa0c221c9c4ff0e450e46199840d15050dfe3bb8614868b213c27e87290a96159447d8aea805723d4015434394fa0c265778a3d0cbd0ade49e84fd10750ad60a7849f07b900ae47883d909f600aa152c8170fc2183446a853082a704a41ec89ae8297054c0a54115822a065a015c02b0ac90a6637f8701171508ee1458838841329f449141cf94fa2ee20dec3ed0c1d06d61a683168297052c0ee419b89fa28cc41d41939a6e35045c88ae883231274578417d9ada2092096c5f7185d020e51a83f7189a2f5a01ec973142900ce3c78c02800f06f4014812d146a2934041803317ae001c20c803d12e20eec0be812d149a00a451a808317ae00cc0038419007a25c41dd888f15e20b7c0fb8ae515c60d3418b8287188105f60c28ae8800f2934014812d0106064c0038aef149a28d45eb88930ace22445d082b4811f0a641528318800f2b9409683f70326224c5268029146a020c5eb8ae90d5e066c0c98a4d005204b451a808317ae25cc57882df15ca00cc1fb8191176e105c57486af07ea224c44885f714322a8c553888f1742023c0be897b12f225fc571882d06ba2bec0cf80070412086411d8a890e261d8445086a282fb29340198083025a023c0c98af105be223c57283f515d200a451a8191082e2f5c4b98bb715c620b41ae8ab7033e082410c823b0e2605f20cdc185127a1d742a781b5164615bc452884283232ba43578893112217dc50c888f03221d0c0e74193949a020c0968029146a2f5c57482b7149a00a40968a3501062f5c1228af103262b940cd8ae3006625cc1c98c35086a0cda15bc185016a00da134c9d3161d066e526808315ca04b457881930052091451a8bd712e62ba43578269149a00a40968a3501062f5c1228af103262b945778bcf15c62ba41fa8033082e25cc047835d156e066c10480d3043208ec389817c84d30dfc5f4845906121a9a0bec6af0fb226fc0be870112a6157442f850d085505f635789bf18a21c02096c269025a05f4526808315d2078c44883bb12860d0a15ac5f715d21abc3ae854f14fa1a94385864703c623e45d481e5154e2a8c3dd87cd083a21a4349894913d62b72134c12d127a00cc134841902fa00a4526808315d21d742a781851122224c1dd80b9006e29a43e888dd17ae2a9c5518475144a16ea157c74f0ea62852134cae915e22934041812d02fa061416f8a4d1742) (ReplayFast.packedGroup 6 0x1eaa49cc66b1271299e0f28459086a2ec400f851f0ff22bba261c8a906e6130a52fca4d036e297a531c70f0e091f363e6885e94c310343cb4a5f95d2311c03186b50efa0d344a98bd90fe529762bc85751561296602d834d0189294e1a68c64948b11845764a438c6e1ad45e68ae89483176414f48c9886e22b44644a3b85a2147a51bcaef0f722754138497d83421a023a6c74d15de0d844b9816a8e9b31f411b8c4700c61d341b8857e8e9b18dc3a640639af2018c4be4a23911e299a412cd05181502fe05f816a8ccb26b419983188b17018c41242718cca2bba0c9cae91a6e064c0db858a836b12640da421f832209c2109c213043e2bea510c317069a2b8a4e3c9c71756271250bc4fd15911c365728a330e1926564a587d311c51f2613b8994850b17c414247ad8f921eb434e4a0b94ae2ea2503cd5b1ae10aa651982a8910b385430d8c10850b0a14442470d926213f43f7870c8b67153c2d949fb949e2d224f5c75f139918065268bd682df05bc300416182c209224d1c75d134527a60e58198848b096412246538ca62b924f3c10b10d1278e3ae897893bb079440d85590e11276651485f7179910065788467080116662cc8af089c3077c27049af816a02e22f6c5f70bd9199e5228a23143519963328b770ccd269631e864e8bdb29342f6448d927a12324d1c5491779267651e85e31345265e3f781e48f1b28cc3c6499587ce25d20d7c0db151a06ba400c3e708260f72313cae50c4e20024bfc3e700520f72329c4fd0ca525ee2798ac692bf252c42f461183be18d21e3c259020626343088aee878b2bbc22983c7078a12bc08081e0878b2bbc12a83c4850b0b246004147828e0a14468490b83ca1b1c085867a918b2bbc1b083b307110e7e27a839e90eb2b9427e890a8697087c207834a82232b9408886568e9f206c1ec8b5503c9140e2fb874f0a8e224c2ad850287a325bc1e84829844a088443f48178ab223dc47747bf8fb2271202cc03b00b11e363168aa907451de61f38a4f0a1d1d265268a1a80c706dc5748d3700c5143e1fb8a350a1e2b923a0c1df0fa61a72399c5f90efa206c382465795ca188c363865683e708943be81f28cf30f643e6888f0cf11c1e0df8bda8c1f1fcc21b44e194721a5a20bc4cd0ab217fc43e81e50ebe1f444e740f7809215f430784e10e0e0a44149849f080a296c2ba85790e921ccc3a0874f15e2105c168860515de022c214877915d211644af887d01ee0792383c1430ea6127c27085750af21d3c01b8af105a21c1c578837107d213741d283dc8e0f221c577460f80362bc2270c4e105260a442ba85790e9e1d4c20b8aef0ef2221a270c49f080a1f640248a5b0aea15e43a487330e821d3c3a980370dd6138409d886917b2127c0228aef15d215242d2458b9a9a18bc5e44417893e2bc4168858a81ef2bc4168857f0aea15e43a487330e9e2a6c4a18417000203dc04545a595d209242b58a7914761efa2c5caf10c0a137a07bc45908a619145748aef086e079407b87cd0f7228dc51d84d312a2252446288570d2626142d2441795361e344a143b7876e20a21decc41063f0a4c4f141fd84fe0ad20fdc4590d4d03de57481990f621ee40ef81e50bb613e440b856e81172bc4302844280931d24399814315e21264307821b036e07ec10181fd06b615e42ba8ae312f60a4c13f828b01ee1b642068089011601242ba85790e9e1d4c3bc888680932bbc1f483670092057c5268b6108ca119c0cf8afb0fb21e6c43a8431006e0ef44e6415f87fe104457d408b95c60d1c18f808b14a503de114837901ee045c4a1810315de105c3d882df0e0e057c33084370b12162c420497b95e2183c2ba85790e9e1d4c01b897b022e221c577497b95e21264574897b17ca25fc4228aee92f715e42ba80370e9e1d4c4bd888715dd25fe16f82d1089d25ee57884990c1e06dc571814306b6086c0fd81fd04062ba41f48367149a0f741ff841112f6103416f82d100a62344576893d00520964614815292f70c5c0248a5c92f32ba42a489b88c1f25e4578860f038206fc36c8af109321f644bd896f12e2250a4bdc487157d183e2bc8575006e1d043a48af115c6088457487f30af215d44bc860f051610dc4bd85fd0dfa1574526879a92f7077c1e88ba515d9183e1b383e9093200dc243860f0e7a0a8c21b8aed0dd620da4bcc5750af21d3c3a98aef0ef2221a4b2c37908191b4e2fe8b030da61c124adc2d1092e1c1a1c1caf108a60d841c1491d94a21822487ca35074628841f38c4c91fb141c19048f9847606f457248e9949a285246ec27508591e4e11282210f25235e5368af91ce9230635a81ee88872bc4460844290532bbc0f085511051235631185aa85431404150884090871434468474784762b92177c2d10a7506663a3884282eb2b94080819902e909865ae826085830b041778ae4902b13f43b185b28d9b143440a80c485971dcc3ae81f084c70b2c687825b04c633a46738b311a2100ae0158ae48a8b1b4c366439184ea0e420c7caed127a063a0a9c15315d9123e1a689530fb2217a186c54515c5016600880588297052c247430186020c323f7c7ef15c900ce06c8032917b2e7457445d7969e265a074c0e90bad20e64a588388e6b036439a48b786ce25cc5278b98882f259420b48b594ae2e5234bc9650d2d))))) (q (q (q (ReplayFast.packedGroup 6 0x44408b8bc684bb15fc577816b12e62ba4624897115362bb4571803711fa0d3402d83fb04ba031c2dc833c953f25c4360861095372bc41688453166e1b0430849e393c62ba23fcc3670ff12a3e0ef85f716052a3652580088a4f126c2934a898b4e04c4532405180a229fa53cc1c11379268649889a08be3382c2f849d384760dcc57243558bce2f2c06d8354938b1164221471b84fe0ea2337c3ed0e3511be17d846f19d10b2667d89d281032c0428e807b85923872034c05903b901360268069010201ea209c28b08260ad2329c48d03bd0f7624c836707b90a66381866f053117265728a3d0ca5097621b825d0b911cf64e28be2895325cc1b0873c85f712a460582fb15fe007235ec9530d7a2d3c18d4527844207ba23fc52708fd166e5748b4b0c5d10f65b0843d15de25cc2cd490392960562441cc0b110608da47fc05b0ce9174e4a187630ba508ce119890311fe079252fc76d10e923be00e8bca882b105440d489d9296227447741d7913a075a52cc94b17b1206616d89bd0b3d159e574854f14fa159a1c2c389167e0e1202fcb8d00be20624eccd5702f91e463c881de846f08dc60582fb15fe2c5a4e9ca471a0a0bec2378ce9162d1bc6576844f8f7a29f407f844e88a31bc422849958a2a20d43798a4314bd08e652382388a3b38dc28e48df9c6e237a060ce370181226e71a88de910f2acc711418193a60602131c2631a89210e1318d468017098c005425b84b6351241ac25b1a8d145612d800a85830b0428a45e78582179a400c2c11a8512a65ae84a8852b2d7414a4237846e12a23d6c7ad03bd1b4635789d88a8b1b442a2469589361a523fcc27710011e2e14088428e671adc399439592de278203ec78b15d901ae03e806b072a0e2a39ac2750ff11c7e44d89948e0f2964571457386de1c1a13cc963110d016613c80588a1f0f9c287436581d62f7a099c13306c9155e4498556867b15642b941c5867a0712074c0df0e69039e07380e88d671acc38f483389f620d441981528d2f226c34b4a678076126c19b8c4105b61e5a38ac71515dd29863168a33074528161e08128883709fc24b841a88a31bcc228474d8e9a35e45028d470e42303469b859694bf3034390445188a21c8201dc03b029a0a045964a47846e0a52521cd4d0c5e281a502c00b1a8e1bca4fbca4d12510d9608c83648bab24f427985d493cf2b940ae8a1703c9196632c8ae489972b8c1a684ca82cb23dc0988b92825f20f4439843702ca239c098812f0b4d25e625f8afd148e21a21c6c1050719045e08b88a8827f0fa409f83dc92bf01540634955866609fc18d47478f8e1d1a0acc8e902b1249652d8a0503c9197e14f89530cbd241e24d899889972b8c02d84ca91fb296c5ab478b94fa1e2a2c6c58d15e123a64f3885e8ae7153438788f70ae522f627c810f0b4d057627e815c904b21cc54f456b954e2a8c2b545f39802311416485f28ff30ccc54147e984b2097a3eac9630b35144e49e8512887310dc21c8a5b0a121e1a3a6c25b16ba0a5238dc27f092e0f7238cc4ed11f916be49285ae8dc728145bc8a8e8d371dcc3ad81f48d2b0d34168832289470bfc25181228bdb0a2c2b0459585be10fa2c9c93d142d16361b8840089872bb4261802889df096441d44c384b214e2244c33304ea2df2237ccfb09762092228c5971819101e51587b110750fee4a287a881b3037c06c85ec86ff1c143bf837e87f3085c60d434f87f6101c57d42a184b20a82130c2610bcd0976277883c843f1f5c34e42158fb2296c58c41ed81e2257a0ebc7d913ed0716101848907f211420d8c32f0631064e578843f12e60d9c47441818e321c6c1648e20819b22a41774017802e2b8a048c6e304be258c55f40798fb6097401b8abe80db34dc2cb4017802e31f411b8c4700c617fc0db8635057a1b0401b40618fb20f444d74035816a0a8a019c34d0985009e0e281c90189005e00b8b5d188e07ac031401d96ba11ba00cca5f0d21005e5ae8a4d19d22b94623819300c6024467d846f006a2ba463e8b29002e00640138063117200743be86b5036e079c06684cc80332ce40fb875d0efa343c688869b0d2a22e435a803912aa14342c08af315da153c05a83d90c6e015c2fc83bb03be1f4c42f89531292254410a8060802f311c03180170efa290c5294017988e1814031819319d2024467d846f006a2ba463e8b2915ca005c526874d00021df46878d110d361a540d881ad1172006435a8a43081a29840198079000200543ae86d900da087c3be8a430c6e1d7435a895303ae0604577820b12a61d7435a819115462a9c1ae83bf156e2bb4231854f0d4e11643228add1686241c53341818eaa28540f687e90b2a164c4a1818115da22f459187b71081087e10f8979075d087e3be8a430eba1ad4577820b0b1a06445518aa706ba2adc1a78463077e1a9c57684590a9e087a2c6caef0c6e1d743be86b50eaa28640f3858d128628d42fc805d0faa19d203cc7f914ba2ac424d80790e3e2bb23fccaef04162ce418b835d069e2edc57d421f96862b744838bb083af00cc31b875d1752075c10f854313721fe252fc2591665005e00780170c09024652f8c4700c606dc0488c4700c606dc2ae86b50efa1332048c77d14861ad40f681e715d202440df840d00a60492048c3170fe607040df88a90122) (q (ReplayFast.packedGroup 6 0x15e4526806081bf15d42bc83d1150d00ce5718227069a0a7c2be84cb15c60d342ba8579127a0a8c11480e705da00cc4548be516e20b6c09b8ad48083010424d8af0808301043578071127a16cc339850d07b21fcc0f287b70fa2037c038867300821abc49e85b30fe607943db80b50eba2aac1e885310a061b442ae87550e061bf455382830bfa0a8c0788af10f6a210206fc4370d26276c022c6af0fe610dc555883712a6174c06f40418312127c578804100e214340db856315c61f6449e854f15ca205406b80c7097a254c2ae8ada808301c40c4893d0b6619cc28687c315ca01043ae83d110d61f0c572814f0fb206dc2a78ae304560114114897103c610341ec8aef06ce137c15e8c33176205ba022c3d110d60614151846b0aae0114367418995e2126c0db81890ac60f5c038867310c624f42d9850d0ce21d743ec893d13e619545558a4d08d625c454f8bd707b22a9c5128823105e21a45b5895314ee0bda235c75d07a221ac49e8655030a2aac2a783bb15be2ed42ae8a770f4214444a985c30b8225e45538a8c83130f5c0388a4d0eba2aac49e854f0a1a2b943e184fd146618b440a85cb0aca2a9c0c487d915c6035c06384bd12a6157441b846b097d0f5e0db84e30ac60f5a271c0710f862b94020c67300e214341e8886b030a2bc4571853109960d342ae84e315be08a457c88a900810f5e038893d0a9e2b943e188150a1a0f5a256cbe115c50f5e571834d01ae138a17ac53f03bd06c662d859a832324c41fd40f78eba2b9451984fd142e1f3c40d81e50e06152409885a6810b06445cb407195e2126c07b405195c62bb4042807100a20bd209cc5f31ca103de57880f7036204e4576422b85260c7c5968501095a16a209cc5750a861ae4339875d115a29345f681391316264433041b183622bc20e1cd05110506c60d880f70d8106c6576867081ef03dc5784193928a0cbc05e854081ef1abc0c9886309222bb44c080f7149a258c51582d10fb2218c339836708a62cdc3f989cd086e263c00d819881ef03dc09c416394560b440e186eb119220dc2a487f310c61d744ad86a50b4a15ac54641398f3a218c52682d10fb21d7409c83d703622b640e188e90fd61e1c2a481628273218c168875d0ce60e5c3ce8a2b12c612442868ae302722684431895b0fe61b841154139844204e41688b75063e0a445cf49a19786150441b801f0f9d1e7616888630f8a2b8a2a0ca37177e15243ce41938a822bc45778aed05a2114c0c945f790ae1c122a0caf10eba19cc576898115de15042fb850d05a2114c1b38b370fe610dc41b86e192a6174c2f445f795e20a2c2028845161e266425680bd13cd15064c08aed0ce61d742868af105a2150457686708a831fcc21b89a1106e27ac4b78971006e17dc4a180f10eaa1b8400f854093d71fcc21b883712a629345eb8a25145e174c06f49a195da2bbc22982d1130a26844038ab493431f6455f467195de114c1688a4d0fb206dc55a89c30ce126161688bdd15c526063578673115b15f45548af9179a03ec4d047cf821622b23dac7b50af2250c5718a8704520d3449c8ae48f6b153c3ae87cf05ba0b6c3da80f10a022af40ef47b595c609d4377834d0f6a16a23e7c3d515c516d61b985b48dc32c3c52682d106561d743ec8ac5072e076c13d828111d220dc3028ab315de258c3e78bed13d62f5c4c289810dc12ace3ec8a4d08a62ad44e681cb03ca083c2ac8ab305f11d2e3a2874b1429064e35a87450e96064a587c2750936076a581c62f02f92bfe4b78b5e95f31adc31e8bcc908b0a2c24b884495ef017425780fe80ff01fc61a4af588b203fe576893d04b203fc491424987820f920b1c163049100b6571834d005a22a2463c2d108a6231a575c25904ae0662573c3bb0f5e054a016c02d01891b862a486e0839f2bbc3de81ce93470a2c3a347eb92c628ac51b875d017a268c0f24041808212b418b817f06362dc416d8aed015a1fac09b818515a9045e265811695bf0a8c1dd8ade95ab2bb42a7875d054608a420685d90a022cb221ecd370b2d06ee31681bb0879013e12b8453009d2b4e1dc838480d301a4389caed067e01cc38942c397fa0b0a568ce0901012b2612c8394835f2f440d78800957b08a42d14ab7821204142b2439591220e52559c02511c924de5e88c5a8d43041c35045e3926e2b72248cae50bc612422d2c75d049215ac2d24aab95461dc2040c887010117262e48ae4934328e44d045c98bc6172254fca4d14d116ce08381050b6502f608380bc952f0dbc30346a1820a16c2297c52f0d410be6576825708a60be24b3c967152d1c4e576825708a60bc22e9c55d0249037e4a889490e25037606e80df0ba527261b3837113922bba54dc2d106562d6228ec49700890b0e58082c30a3913ee27d8958932f223c09448ff88c6117c57d454b949a152a42eca431a72165a41ecae50b26265a2d9c75d0b65200e2298b368a8327c441e425d8a1a23fa0c8caa915462a9c0c8816b13e231242bf8aef02d625cc4b88a9b15da1f6452785ff0f7e1df4578863704ba0b7c2a087d90bfe156c58e88e7109a2174401868102260f622a0c03711fa142c34081d5031a239c2ae853084bb31242bf8aef02d625cc4b88a9b15da293c3be8af10c6e2a7c59b845915d209741088547112615042aa88f31442) (ReplayFast.packedGroup 6 0x13fc3918a7515ca0b6c78984a51a82086419b82691c1239944428e771ca22ae47308a0f1ce629b47628641077a3bc214bca4d146620943ec86e507a210dc1ec88e7041a09262ad8a86821334dc252807f0492254c18b81631d8239fc2028e4b1c2a186c6a68c7d148e145431786f701f6380414b8ce9046e20d452187170e3a13fc3148e5d0e4629d40848f1315c6350410c833704d2382473288851cee394455c8e61141e39cc5368ec50c823bc418f829118810a5e03f84a514e6041a084ca4d01f61abc03f8ae5146629cc3a187530c1e1acc10682a2820f009c074803481f710145538aa3170e1294571807f02c60ccc3778a4d0fb209244a9894902e2255418e8297112a1b9422287d9149a2bbc1fb893901fa0dbc1898381086a04cc3c48603086e1f2c4e388a303ca277c4f28107021203ec57e444595ca1d6c5198833143611142b28743136207541eb42498fb20922222c43710162adc4514405894a01fc4cc83bf12a61f64124c837041e10da067c255049101fe202890715d901de03f89fc80972b8c57680cf00ee29fc02589a6880b2bb424d83eb004e10b211cc23918150fd652786371439058e0b18862873f2514199839e87d7254c4a583be8533380414c437b95da0b44389866486f311341f540c9814a03220b8c94b0d79058e57881710f2a058a0b8cae50eb618b42e4416382c6125c578416382c62b8a03ec8f70a9a1b7c03e889507f5058e1fa840504762b941bd828b15e20d340b18379067205c21bcc9d311f20de41c8440595e22b8c1fa80270fb2293442f848f10ca252c1df84370dbe23dc2a68895003e01f21facaed07ea2b8c14582ef15e10fd6576832f15e20b4401387d91072293442f43d78d5e17da19bc017066d0e5e51c882703bd0df60128b7286f7211457843758082152a189ca9715dd0bde0df81328433353431789d881eb1d74074867301e906667608aef1e262bc47298e671cee2ae450782191d8a29b40cc8e7283af2bc41688802828f13e40eb405380a6051a17ac62b142507f61f381fc855728cc15542ed92862052134ce011c2a186c13442ab92562c8214cce0911090a163dd857084930df41bd888c8457293c189407b913601ec46f421b991a16fc6454045927a011412340f986ea03e210cc82b093a19020cfce1517fa067a0f1c8651045075e2df85ae839318dc26741c59c16387448941bb8c361212082caed07b204120cfc61b1601066672e8e60832727fc08d406d906a01b42c54189957205be789884a80132a9c00441638d5e15643878298826f156c0eb411b94720bd207dc7570eee1c2c34f40f581f603d43aa41058a8e224c2aa40df955227fc04e408f851614ea038c88f18bd011628980338f5e250a013c045011e01c402285790aea00dc0478027134a1e42013ca4d01be01041b086af008a15e42ba8037011e153c339875d0a1a00d41e887d90c7a17f454789cf02060ee4082811b0fb2293457182270392009c019879b12a6042a08dc7f30da6118451a8af6820b0d842a78bad020a1fcc369846101fe28d402e410b841e10da082c93d0a9e119c30983c10252248c08584f91202017206fc041011e011406f8ae50d5e15e42ba803715c615f43ae866b006a08a44d2840d023601143ec8a4d00820d8435785790aea00dc571808f0a9e19cc3ae850d020a0d84013895315b61bb437d86a5088a273c22c810315a504163f9816305be10d4082866b07ee103411486071592250a082c03715ca18b4543839504ca09640f28109020a04dc55b4163808a19cc35787f30fb229342bc8575006e2b8c2be808f0c2e254c1a688e9151607941dd85fd139e072c41b41378cb628d4588411b8fb229342a786170886254c1a6845907ea23a435286e91686273c0e5883681ef093402e4045808a1aba05ecb8f0509011604786730a1a24f42d98045011e24f42d9854f0082119c0db811b089e2bbc1b080f6808b1fcc0f28045011e24f42d981e500821b3c1b083d9017a153c0b187df1762225422c8a21100e1652022ca4d1016276c02240f78c26092205ecbcf011f02f42ba85790afa04dc33986af0fe62bb41688041006e062405e8aed05a215f409b86730d5e1fcc020875d06c2114c28f8399011e1f645268437032629342be8ae300820d84168851f0732023c1d2846308a610fc5db85790aea00dc35786730a1a10143b289990f520fec4318bd705560c9419680f7146a067c1c4843101fa05bc47f419390d2254c4a48951003e2d9407b8193145623220c9cc3504b22bac4208a35144a28bc2c48b510711062657789a51456077c51b87b103ca09c408589b503320e5c5e9416f843200b2047c2d1011e0e5c4318b8c817b04dc33986af0fe62bb4168875d017a1abc33988ac817b06244cc83fb02c602f457781e512c605ba0c4c6af0ce61fcc2868437106e254c2e985e882df28ac51b416388a6010416882cf01160a344c2413795da1abc08dc2d10082119c08d851f15de15f43398a4d17a60dc400d84050b1a1e640b1411b8082119c168875d036e12ac08d8673179a19b208dc13715de27140b7821b08ce0b440ed83970c2e29340dd8ae5026a071408d416f892228ac3ca81930f52268208dc11b05a214342218a91089a065c24a8ae2826f0d8446340718aea15e45778a2b07a2073a020c04100e2))) (q (q (ReplayFast.packedGroup 6 0x204c3fe81c1044210bc57688470d6a07e42628ae50bfe013c2ad870110a61c3c4b1881b0ebe1f444fd404f8d2e182c0344025809e2bbc3ec8013004e2b8c5768221085e12643fe81c1108e252c229881315ca29cc526802511d20b5451c81f70c0a0ebc127855906fa0bca027c01315c6013c5764069947a081c32784f509c1013e0138221085e12643fe81c1108e053c09b81f910262b945398a2d149a1f6434b84e10c1607b4103401380262bbc4b1802715c6204c5728a2d1169004e57682d10025009652680ce8027009c5718221004a07e44098ae5002628cc5768453016201da012caed065e004c0138ae3102601dc5728a3302a2124c539802507462bb40a6814906d6013c0e080cc80bf23b45b9895308a9013e5198aed08a61ac455a836d042201cc1788259043e24443064025804e2b8c409807715ca28cc0a883a30fb2293448f89028027004c013805f0936139a009c02715c6088402f81f9004a004c02c805b15da0b445768257067e114c57182f90e26013c31f895701360a7c2158353011a11b404a847880bf2b8c0128aed067e052403482730d29004e02d8aed10262b941108419097e092c0fc80690ee604640098623032e040c3458658804b2bb416880d900ee152c2868aed04ae0cfc229802715c6204c572822105f21c4c0278025129629343ec88e90a9614342298151029a1f5431f836d010e02bc02f81b70d62172a012c1f912ae10ac2ae8077129629343ec88e916e60092043cae3044203142ae88e50049017e04d825708a62b8c2368477012602340928519010e03440698ac300bd036603b894b149a1f6447482cd0a961434576802715c6204c572822101b2227c06740d986c2114c223846708c60e6422f862306c229342298ae30faa2e3451a890f07de0fcc50d8aa1154a1ac441689bf082a1ad458440cf8fb2240a058c0b7016220c42e6408f9466195a03bc02715c6204c572807715de29344b188a080ef009c571881315ca28cc576849b00ee075c583872a80ef2bb419782d1004e2b8c24d831d12a6241c3ec8a4d11d201dc41b842d1cba393463e881319ce08dc3a68d79148e20d469b8597181a11ac27f8269080a2b945198e011a8239fc77882210ad2171470488851ca239842058ab90682023c395814504a21e1c14788b10ab229bc3b988e502c201fa047caed175a1ad4307867280ff3b0425b407795da126c168837b0f2e052429340519d82048c5774027804e2f3c03f404b87a2037a01fcaef07ee11fa013c16315de009c161807f15e2058c577808f15ca009c01f836106ea2b8c02d8aed065e0b443ac834d00a100fe013816315de01fc5788aed08a625cc0478ae505a200fc025878f06da0dcc55482cd0fb22a7c30080d9086e20745b381928097033c572403f811e04d4572402795e2058c577808f15ca009c422807f011e2b94576816315de009c5548af108a62b8c357834d05a2012c03b80f5145204d401b803f15522bbc0ba8a35149a287a01fc201007d01de5768aef04aa01da013c07f0a962bc424d8026822b067408a81e080d30164576836b00d112fe0a4805915da092c1b58713138111562ae8b26888b3b04202862514ea191c25b4123888a115c2f7831f08aa048a248cec115de39842058ab909222e6c762873b14de0dfc73782ff120a12f618f89b7147d12561bf8494850f0c7c17f408f95c601fc5768af105a2058c577878d050e125c357808f0a960b343078672896f3b1424844ad8aa220220c4c72310aa29d40c44495892a0bfa255ca4d02b1129651f831e892b17bc18f410b821621a2248cec115de111422b85ef063e0bfc22ac455090b1cec22684d71da111d6762844488d7385430d871c862339cc188444f89ca3b6a226ca0f0e7111165078eda8817399c73c44059cca1c9a1dec5150ded002e00586f6870b1454379437f9e261b6a19bcf130db90c7e78984b680fb01f4576431392e6272210fc21f03bd0bd601b8a8e801b003461d42ed94762bc2027c04f15d906be11b81ae80131dfc00442c386ce2bc2051c62310910136051804c85830d7c3e442a98af20bd2143c51d15e108ee1c28aee82e305c41604227827a15ca106c0ed0cf10166006805883fb0b0c0cf417185f6200203fc07f15e1045e1548ae482130d7c20581fc820f14b411940fb949a286a074ca330fd902b64a88aa70f022a3203fcae300fe058c57780fb044e0f44074834d00b60a7c256854f127a02b408381170b6a2dea083cae501ce0bb2074c0fb0f2a1f64526807f07a22b9424d80e70a9e24f40138943102a03a442f847516be2b7a07dc49b0212058c07d810715c6058c577848705220ef2083caf115de21143578041149a228c2e285e081f701fc07d8a9f020d042603f810901f62b940b8823b14c105c6572807f046a29345398a330eb61abc14b83bb041a183c4378871086e1ddc3bf854d15b90426571810914ce2b92084cae30dde0ccc07d86af00fe08d4530849b0fb209fc38d8171112a20dc47188ed0c1e171443886f506fd03ee57184a501f604245728373050e0b6c6204287821203ec572837315c60d342528317050e3102084c4a500fe29cc08340fb9a6e058c7608e7f0212397403f8629080a392c70a861b1a9a31f452385150c5e1bdc07d8e0115c6225414b8ce9046e20d452187170e3a) (ReplayFast.packedGroup 6 0x84e1098c1b15f50ade2a4870f15110ad652f8ae48143028457682c301422bb45d28aef05160b4424b8ae902862b8c0da83f9033a160451487f104460ad462482b685872e945778ae915ca1db443a42b785d22b8215ac28b05a2125c221837106f225d214bcae509fa1db42e484070c150a3e2a184c88143126c14b82b515da0b44147849b052e2bbc2298443175a25cc574863b170a17fc62481ef181e028457142b595da2bbc5d68973149a2852152c99d15c90a5e5268928851f2bb4168829714560a3a14bcaef08a62e5c24d8ab4851f258c1fa42878d8a235a139c2c5081509b672e840484cb24f44b4896b03be25ea12ac40703bd064e1458192807f038401f425185b60b744e085268497077c132424992a22b6a11bca3301f5081e4a9834d02b10816126836912fd07fe0d38198829b0a640a6419d868e0672043ce5d0532021c73f891f120507f627e880483c32b9449e884f03c207b2043cec1080a29d47688e51010d07b65728a33107907862dc841c83af096c1c241c581a62e3a028cec103fa382442a8e1d157201447628a6f1cc2394430d8c00837700dc3284175851606d2043ce6102ea2ab404341b5869a05fa0cec3250645065e17382e11505065616e8818832705540ab81b480671d8c57687f5006605720c7c577061105d67688e6d060a18a4445849082df2fd422241178c461dac3428116824733ec09140d399f62b94674801d01a5058e286847c82c30e741d08388829b3b045778aed1c9607f472884051cc229d42058ab900fe2e6c537873b1cda39bc182837f121212f417f414995e210a427b82dd05b626f2058cec5089e02c41bf82ff0a661292069cbcb12da034a09bca9903c9048e5728ce7097623ba090c1c51ca1046652b86230dc503d61ec818e81d31ef451e82b681bf22ec42840d994660ada06ac49b159d034e63385e706aa03bc2ee40d1824216c2067ce15037502c6299844c815f3b940d38b890da902ae28582a8814f1f6452d8364813715d401b4095852a11ba009c01315e1024e1318a42811b2b8c11087fe8077223c01d408795722e6c3928a6f14ea3b1439d8ed51dd61252012caa1004901de51688d480d3223c0a9405f9de217ba02dcee90bbd01661b68750809f215c532402b8bbe00aa016c2890f8d00ae19b8286804f0ccc4d683228027126c0094025925a1dbc3314013804e0094571822100be009c0a68ae310262b940098059068600ac35581c106da18145398a33029e009402781510746052449583d1111e016c11087071232103401680cd0aba0a943f48ada80bf07e403b81ee8057009c012804f15c6204c57280591466053c0a883a3154a2a84009888f0ee603a4015805f00d21f4406b874e80b3009c0128ae30442021c012805915c605241c8408783f201dc0f7406995c608845358a7112a614a2027cae30442013c0fc806903dd01de0df8ae300b608841a686bb081a00b453580ab150501a657186bb14a5013e0a6814915c60884529834d081a07d418e80ab14d50136229836b0885009624d802480870ffc15a403b8fb2252c40b402580261f64012888f129612aa012c013004e2b8c40980250ffa088421781c115ca00ec36c8a4d0fb20a5c085895316e100ee3ec841b111e293448140258fb2004c3148e5d18fa009c571881319ce08dc3a68d79148e20d41108d370b2e30342358d411c2a2b947788a4d004a004c0138ae310262b941a1814d029210340264025898a07bc2b486b514e62ff40128723011a39fc01d829902160a5c034804312a622541dd8e61155a0c741ab8a6f073e0d6403f403b837e1e5c01d840c809b009c0a6814902a2293477880130c52397463e8ae31026339c11b874d1af2291c41a82211a6e165c606846b1a82385457287d51d8201340138ae310262b940a88a4d0faa3b0477887d9002618a472e8c7d19ce08dc3a68d79148e20d469b8597181a11ac70a86b500c606dc5fe80250e46013c52687d90f2e223c481404f8532172c0218855060e01a4730835700fe29bc73f891f059a2a8455286e5009e154c43788710ece01da026c1f50d362d8410281ff0126009c571822103ea204c0098087004e2b8c11081f51026052452687d90026114c026888f1205021e0a68149149a1f6421f836d011a021a049ce010c3628cc2e58b6f01e6286c3918c691c9609a442a83070126223c5508aa50056154a049cec11cfe0d7455c807f14de398472882990ad2119c2328ed10b4205ba046c88f1205021e3ec8617009a254c0ca826c809b08143ec86170752254c21689ad15b614342ae8677009a146203bc8f515f901a652687d91ca2392c1f5883710be183c339404f95ca03a442887a7127e2b12021c61b1135009630d80f28027004c0138ae30442053c0fc8853004e004c0a78ae3044212642628aed085e07e43fe81c1004a0a2402d85ff108e1ad4021889f05ae289c0538a710cbe15743e88c4e8087009c012806915c6204c5728013029e088424c84c50ffa0704217828915da07e40278aef14e628cc1b383df0ff2114c02d85ff108e1ad410287a509ba23fc021836709321f6c3e887d70ea2206c394870103ee0922021c9c700ee2bb402184f5144e28e412789570cbd01de356881b0b060792039ca0d1406270a034cae306920354535404f8026009c24c814f15c6)) (q (ReplayFast.packedGroup 6 0x644053413388a60b44221412f9c022bb472586f10c522b447608188822f24c4572876d142e28cc0ae879f03c9014613380508217223c0f040f595da0d8423386131409028e19682030479014651584e10c7216aa019c5590e1e2992015c49b006600ac0518051174a2bb457480ae81bf17fc3be89dc815f296c0c28060808b2bb435b8ae716bd00ce0518051006603940158ae9014601445d28aed030a24f42a783670eba1df402280a300a200cc057802a808b028427c80450b4e18c406f40e5974a2bb449e8ae90a9e0d9c233861307822c3434488730a12295c45140df8bf219fa050caed07b202841dd85950e66036622c8bb0815f2e9457680b515d21abc0c2893d0a9e1bc41b3875d028a0fa424381330526103421f845901fe191402e843708c20ee44f7880b071a228a028c02b15de0142051cae9005618d404d40a195da153c49e8b0d0e6602d40a987af0c21026e3ae8b9701360722028c63704f100ae24d80af00a22b9457480a1174a2bb457187fd0066028c52d87d906ca24f427e80e51da2385430d8d791c02319c14a8ce705f620d41c284d10e3a392c27f862919f6007425d8bd10c3a3034134872518fa1bc4760876d0a9e0d1411a809d011e177473f8131060229d414c8e51155a2ae45cd873b1cba39845378ec508ae3b540158ee505a60922051c0af00a22ba40508ba515da00cc49e8ae509fa039452d87d906ca206c11a876d014628cc08b80d9136604bc08588a512a208cc28d40af80a22b94250409d95ca1db427e8931051e153c0b980f480a3014424c80a114ae050c5748ba515da153c57187fd0b3e07c4118809d014201445d2803315da295c3ec80af111e240a057c05102861264574803301422b8c2cf82311af2073c5d28aed1c961ff46a68e150c360a5404a89950e3a13fc69b825b0b2e350410c8569033e18a414c8e51155a135c72e8e610bfe267c2ac8c7d0e4a3b041838357089a18bc49e8e7f14de3b1406f844f08ae034c0158b8f015d02763ec85ff133e270c2ad83d10a2e00dc61685d480a3028424d8051175a25cc1b0816a80a301446258ae280a32bb43148e4b1cba126c0198ef115d202840e78ec11af2186c70a8e01052a353431783bd09a21c7427f872315c61fc41128221012a20d442e8c0d04d2215418382e1047e02742b48e7f00a108fe04a8d371a81053670a814c839f27dc5d286f081d30d8424d8bad0de102860508aef15ca03a457682c313ed02860508c4b15c50286577857f014200cc5748aed05a2126c4e288bb0462063e2ff85910fb904561338a2907c60e5a050c93d15de1d8443687bd14560c2c3f18ac715d22cf40c380a10b1e1acc16a40a195de29f42a78b42806702845748115030a1d7449e803315ca13f4065814595ca13f40738a33091a077a096c46706c20bb41e081850eba24f42a786130a721ebc5af86a50cc20f942a284f9128617645718229069a257c2cc4033828a04540508ae90eba00cc49e854f031e04b41458ba506122c3412c88bd0f4504b60c7849b025a114c1688ab5172d04b60c283d116be1d7449e854f161a04b42ba8655048e10cc0f2412d87a22934096418f89360b7c0c7836705162e9461980ff0611063e0c283d111262934096414581422ba408a81850eba2bbc3de8a7d127a153c51583d1117a258c13881cf11261b9a08ac0a115d204545728ae3093600cc2cf84fd0eda24f42a780e7146605140c9818f02e6194a0a2c11515ca2b8c24d80330b3e051451983a283c324f45778a7d0f7a28ac3f182650a4a24ca08ac03318962b8a087c49b15c607840a2852680672ba40198581047e2bbc08a836700660284574854f09320bac3e18ae502860fa45148413079e07c462485d505d208c40c3810e85d72ba401980a10af615dc07a8ae9047e2bbc17581148613050c1f4802907b904560198ae90b02126c08a42f387a20ba40dd4115806608fc57780a1127a2ba42a781150f862b944478a2914462b8c4a3894d0fe217fc52783d115960ba446781bb074600f40b98a25175a1da4178c52d0d05045601980a115d215ec2bb80f515c62ba405087f1044a0b8207acae501ce13f45198652806708fc57780a1127a2ba42a7811506ce125c1458ba501ea1d740c286af0e8e18dc3be84cf17ca15d416f8b0d021e2b9427e8a330aca189c01986c6822b126c08a410f879e293c01b813a81eb0a2c24b8aef127a2ba42a7810f15d22bbc5d28497127a153c1758ae50eda13f457187c503260b7c0f78a33161a089425a89590cae03d436587f2821f1f0c5728143079e0fa41ee8a4f046217fc0148259021e1acc4cf855903e22a4c2ea803685d7125c42283cf0fe2312452782250bfe267c2ac855b05d230b44b881a4822b2ba405081150d660f445278c0f05d200dc27984ea822b028457482eb030a18dc05a81ba81c303842ee800502290bae57480a115c60bac3f8823105c10bae2508ae483c30d3411081e114d50b8611083d10bfe293c565855b181e25c4616423f847e028449e8ae90a9e1f8c4478abb07b108fe574817f047d0b563de8a7d127a153c515810f04ca14dc2ed83d911862b1c27983ba82ff0a2c24b86f102fe0d34571423f81422ba424d86f105a21ea4175843f047d023e57284fd142e023a087c4f9021e16ba0e2c1c515090b16572860b0e19) (ReplayFast.packedGroup 6 0x2afc4e587db01220282057c1b718922ce4571817514520ba449886b500660d9c0df81c1051202bc01b84f30af61a1c47d81e4815f312417485ff157e272c3ed8091037e07040ee81f700aa077c4758471078e20ea043caf100562ce40df81c10512021c57681b515c502861128ae303ba01543348021114e07cc1e2820302ce011c25783490785024616b8750810f2bbc574802b15e2070451480870a7a07dc34b8ab0810f2bc401581bf03820a245778ae315d228a45768a2b010b24c4133808503ee01544758254810b0dac0ee800101222ac412c85ce808b0fa41af897680572bc401580c1010a2e945768ae9010e02ba015c045014200ac04280c1093a0392022c0a1010e2ba40608085174a2bb40c2893d0a9e00ac1b3875d093a0a2c096804500561274043808501820d9c5d28aed13462ba431b828b127a153c3ae873f17ca0b7c16e82db01f62bb449e815304b200a409f80ca808b1f0c1238ae5008a036407a82df05ba0b6c0a98245027d03d661980f481f713e41c685a7023e0f32050cae90056021c04280c1174a2bb40c2893d0a9e0d9c3ae849d01421d4c12340f581d603bc5e040c195de0304042802b010e2aa4574817f15dd03062bf80f505a2021c577802b010a28244fc849d138a278c06088ba81eb2bbc3788ae8810b00ac24e808501ea0b4407d8bad070625cc3ec8abe81f7021c4318aee81eb021c0158ae90eba1274576854f127a06141e88b5f01ea25c401b89731286155c12380d881eb03d4043802b15d22bb40c2893d0a9e2e1c3ae80fb010e1d4c01540fb93e6091c07d87d9105e054c1dd851681eb0214043802b093a045c576893d15d2153c3ae812d01ea03ac1c688cd08c227b4451411795d21bc457740cb95ca13f43ae893d030a032c0a2410f95da18541784085810e2ba4357802b0eba12743a18753021e02144b98bad15da153c49e824701b21fca042c087021e00ac3a9874315d21abc5c3875d093a045c5d68361026201040998084822f043c01580870ea61d0c57486af0eba2bb42a7893d0caa091c08b845902920b7c2e887df0ab21c0a0a4c08715d20614015849d087e12a401a40d995da0f6449e854f0fbe079406c859482671cac52687d903c504c6527813a822f1abc08b881b03ca04c4381411795da24f42a7839b17422ec2087caef12c6021c0158aef14562e1c07d401f8322007c52b8bd881d3040c46240c195de1e140f287b913d1029e3f08932810f00ac24e8ae9010e030405380e9021e04cc26f82d905ae26f41ad8116826703a40608ae9013a2bb2087cae901d224c40608ae509fa1db4147829715dd03a60538d791c02319c14a80c119ce0bec41a838509a22b9427e8ae90eda021c015849d1cfe043c5d28e4b1cba1bc45718c7d0ff6167c0a4819519f6064c76884bb003a385452d8d37035e186c38e8597036213fc606814d137627e450482bd01d20c5a087c0c1010e00ac5748aef14220a92074c4a7091d029e0608ae9010e00ac053893115ca13f43b6828f13f228440738aaf0e1a1fbc2bd89170316077a053c08701d203045748ae50eda00ac24e8ae3014e089421781ef02ae103457284fd093a27e450083db09aa123c18b40e981822ba4043802b15de284415240c181d2021c5d2808715d203040158aed111e24c44fc810f124e00aa087c79f12961922074cae901822bbc08a40c1810e050c015849d15d22b8c2cf8231014e021c57181430a4e2ba4015849d0b3e08c457786f105a205d42bf89c514222804582818e814f2e9457689f90bfe267c2ac8460810f2ba40538ae501ce1db427e8a33010e24c42e6828f07c613a445a40879af238046338295014e339c17d8835070a13445728ae90eda3bc4015849d1cfe0ad457780c11da21f6407480c10fb2293457480a715c60ad45778d791c02319c14a8ce705f620d41c284d115ca28cc778802b093a149c69b81510b2e1cac6068bad03022bb472585931166043c27f8c7d0bba179413481711696021a074ccfb0c4612ec45b801d175a2f445768e4b0c3a153c49e834503fa164c0f68c0d18fa04c42ee8181060213fc72e814d109a2b6a060cae9014e0ad45778e7f1af23804633829519ce0bec41a838509a22b94778802b093a0d845d68aed1c96397449e86290b2622cc63e85e501822ba40538ae515c60ad4577802b093a0d845d68aed0b2622cc2f28c7d0c5239747258ec11cfe35e47008c67052a339c17d8835070a134430d8ef1021e094470a8d37087a108c38e8d41181a35342b484ff0bba09a42f382990e4603a2060ccfb0976177407a8d3702e20c042138d4d14860c0c0be8e0915a202f41208e530c4a1b140c0888710aa03040b740e9971e29d40ff40a781d22ba4514817315d203a4053802b093a04cc0ae4173949a1f641f18c49017105763ec8a4d129624c4576854f111e205c2f587de81d3029c571802b093a2ba43f8815d1af23804571802b093a2e046a6829515d218bc1de84d10fe2088404a8835140e30340c08a57044a39fc0538ef106c203a45d68d371d8239745768e4b1a8218a427f85690e46382456885ff07a229d442a8c7d15962ae42ad807f159a29bc2858e61150e0714728415d82d617fc4b989f115962eb42ac8a44814f2ba457786f114562b8c015849d05a21fc42bf89c50bfe2b2c2ac87dd1192)))) (q (q (ReplayFast.packedGroup 6 0x6b42b6404f95da153c23983e4808b0ac401a403f81b600fa01ac4f10f8100ae38c81e4803f09dc2014003800600ac0db8af080072ba400186f115de007c57680b5030a2bc401586b5009e293401a83d1006e018425485fd05ea2f5c4868103146a0112027cae9003e000c57680cb0de22bbc05a818515e200ac35a836707d2293401a83d1006e01842fe82f5121a040c022c3b9070e2bd41c440038006011400f8ae900561ad431a877d11761f64360809b0bc2183c05680df09a600dc551870b12920242022cae90006007c57884970efa00ac35a860f0fb2134c37582930522181201ec2590849007e03c8003003e11845178a2515d2153c49e802b15e206dc35a803d1176295c1d787df12a2252446c804e807b007c31480030c3638546bc8e01052a00ac5788d3703ae134438e8ae9036e096c5218c0d16de03cc03c843703fa005c14c8e0900f61c942308a2f144a0164760862f1a9a06fc0e08b3905a201fc778803d086e0b3201ece7f14ea20dc4a88ae318fa00f45c781a70331007e0018d7915d200ac57881b7052a34dc12d8a43181a39341348aed00f20164760861b1c2a38040eb84d10e3a2dbc079862f1a9a06fc0e08b390d6a0b4403f8ef1010239fc45d8a570f5607941d7850d003e31f450b8953008a0a647288051034e2e3c0698673024a15742664081800601e421b82cc80ff10dc36c8ad9106d01e601586b515d22bc40db803280b3000c0158af115d21bc45158b3900b200ac5748af1036e1ad40194059886e1dd44a282d1158a20da028c273157209b41838287015d011657880b0807b34dc6748ae900561ad463380d30bce08846468c8b11b630aa016ca4d086e1e6a001c02b00062ce4578400395d200b42a7802b0d6a2bc40018ae5036e06fc0e08ae3127a027451980a1071e2c34088803280072bc40158b3900062bc40168ae90eba153c49e802b03ce06fc4038581007a2f943b28ae305be10341a6805511d6290201ec02b00062bc457488070eba00b42a7893d0d6a091c571838f036a2c3406f40038056000c0db8af0800700f427c821b000603b4075802d0c5235e47008d4d18ce0a54574862f077a134449e802b15e22b0459c81bf1a6e096c5218c0d0302016473f880700a2392c37884ff15de3b042ff8ae318fa2f7403c8e5d05b610ec20684351c120204391885503ee29d455c808518fa2bbc6bc8e01008a10dc778884100fe09645378c351cc21544728808d04c202f2042ced1010a01640168ae915e200ac1e8803d00a21bc457788070d6a211404382250fed0216778812f01ea26dc2ad8acb061901460158b3900a22b8a02cc05915d228a401e802d07a20ba40738037127a153c5718829149e0304047888f15e213e40158807010e0bcc50d8aa5124e2894042408795d200b42a7893d02860c240fc82590ee622f2042c2470b5e1da42de810e80b32ba4514803d005a2bc40158ac1127a13e42fa808f07a22b8c1748829010a293c07380b90fb603ac40382d10d2a0b9c18480e500b21812042c45305d22b8c0158b3909f2000c574802d0a9e24f41b080d9010a07dc0a0805511c2077c01b88a703f2011c46682e304060d4c1a4890101d101c61558ce8807b00f4574802d0a9e24f401586b515e201c4571838f00661f7a03ccc67002e018c25d807880e300ac01e8af116720144571403d805a223c574854f127a00ac35a80330fbe2ba4514802d07a20ba401586b50066293c2ff808f00e200f40158ae9005a2bc404780711582021a01ecaf108a62b8c44788070d2a0b9c54581e5061224643e5803d1869021e229836115c606fc59c893d100e0b3c05182d1033a021c0cb830d115630d2058c0b100550116144804481832a843b84071927a1f8c038408f9452042a016c02d00562ce4578402d95e22b8c0168ae915da00ac2c0805080f3177411c4051900e06d2016caed00562bc40db81c1037e01440158af1037e0704576802d01422b8a028c05115ca2ba43b684fd00561ad4498808f056d01460508ae2805b2bc40608ae300a200ac35a8ae9036e00cc514802d18920ba42ff8a4f15da2bbc22981c105a2201c072860506da093c3a8825f186a01e4073873c81eb00dc0b540e78af61f9a072c34d12622ba40fb8055006e06ec115892703ca20a40a3829e81832bc45718051018200aa042caef06c2114c0df81c10c0a0dac31f824f0109021e577836108a60704043860514a2015401088eb01b32bbc1db8551146a13bc61a40c195de0d84576845312620704168880701460b3c0ce860514a2015433488a705da2edc23188ff0c860ecc1d883f107120a840ad82c7086101465748a29005a0142058c017097600ac633801700c6285c2ee8238815f02c403f40a1915206d2048c02313f502161cc8c34805b00b40158af103822ce45768ae915c605d45148091000226f40158b3902ea2ba4514809112622b940cd8259010a31245728ae90eda00ac59c817512622bbc229836709fa06fc0e08289010e0774010808f0c4608b4256409195d2039c572876d05620b12043c2d715010216574802b167202140ba8ae2810b24c45148296805b2bc401581bf03820a240db8b3915da2ba435a8143010e0d9c1f48045005a0f7c1ee8a4d081e17fc6248ae302ea28a42c082e9012205d41448a2b0109024605789f50276) (q (ReplayFast.packedGroup 6 0xd41238b47150d00665788ae3000e293c5768003093629cc00c82df0776185c4a9834d0fb22c6200cc00715c6036c24d800304ea2f7416d82dd00322bb408787d90dca049200ccaed021e126c3b686230a9e000c0178a510c0a16b40f881ef15de05a40b6882906da0f941ec801881b72bb449e8ae3000e036c07b8aed0fb21b94092caed0a9e28cc586811081ef2bb400187d90dca17fc24d876d149e153c62a80810d6a06fc05d881f174600dc2ad8b1d0e02254c4cd89390231036e0038623046d02ee00181bf038226b419a8206810329cc2ff86230fe202f41108acb0f2624942ad850b019501ae24d876d15da153c00180810d6a16b4577836107720fdc02e82590d2212c41ec806b023102063118aed0a9e1fc408980bd04420e6c492404592de011401b407b96d204b2003caf1093602045718af100f602ec0038ae5000600bc3028a2901b62bbc0df81c109020db420680f6824317fc35a82251052277207bcaef000609340008a4f04be0f8c05c408195c62bc403d800715ca000c06d808115dd001e57287f101ee02ec5768ae50006036c57783f715c62bc403d810f005e293c2a78225044217fc5148acb0ab2001c22c80fb04b203d462482e9165e103455a400795c617fc5658559017628a4110822515da223c578807b021e293c2a7839b02422bb4571821d0bfe02ec4478af100f6043c49180070446085c11280f701b62b94001802f149e2bc4577836100060fdc13a834d081a2a0c5b0833b064e0cc41d5839911fe0afc15d84310a1a11a2090cc4905d22f1a07ac45915de03d41b08399071503ee2ac8aed111e293c34888f311a62f1c31c8633006e1a7207bc0bb15da2b9400180db15de0fdc5718af100f6043c1b7822701fa1fc43018aed111e293c0018225044228a4565855901ee11640b0823b18921f2c1748bc681ef180c5658559149e2bb42a786831246234c1c0839d0e7a3124174882881c3216c28580b881b702ec5768ae315e201ec087854f12c629f404382670562223c51480a3176623c447a82e90cce112412383e481772bb45718af100f6000c5728a4f0936312c13a807f17ba17fc11481bf04a202f44cf855b07a2301415140159cda39bc18280e512120bfc4db801480f72bc4633829519d20bec41a838515ca31f45718a4f15da153c7258d790006126c6258d4d10ba17fc3178c0d0162048416f80fb1cfe185c72e89530c521f641078393024a1ad40e08063033e34dc42a8ab906b201ec05d845914fa2bbc08b83f714de398408f8b8f0bce034c10d866b11b601ac302836d0e7a03da05dc07b1c962bc4571800315da2b9409080fb1cba319c14a8ce905f620d41c28c4b10ba35e460680b10c520e4c0928063033e215473f8ab906b2126c16f81bf038226b422d8d370d6a224c44882e91742185c31785ff1a9a31f4527854f0ae2096400380bb0bfe293c4b1890d13061d2205dcaef022e0fdc5378e61023e2e3c2f380d31916086c335813511b602ec1b68b4300ba1f2c06d80e080f7392c5788ae300062bb4572812101f6397414a8ce905f620d41c28c4b10ba35e460680b10c520e4c0928063033e215473f8ab906b21f6416f849b0c2e254c10788930bfe385463e8225044201ec69b8ce905f6018c3178d4d1af20884069887b171e05e203dc07b025b39845378116824b2bb40908af115c6000c57280fb1126224417487d905be126c30b8953041e293c3f88829075d03ee16f849b0006226444b8915123e03ec1748a0b0a4200dc5778793129e07dc3f887db00221812090caed127a293c3ec81211cfe240a090caed15ca2b8c5788c4b0fb21b94725862918ce0a5467482fb106a0e1442e8d79181a02c472e83930c5e17fc6a6849b18fa293c001812108b229f45778ec114ea044c0e08063033e34dc42a8ab900be29bc730811f171e179c069821b0cd601ac302836d0e7a093461a412195da153c00185391042203c1f2411f9c2a0482089caf1189617fc24d8a4f017a1fc44cf82210ab6044c578849b017a29f457784590bfe293c001816b121a03d41b0844307720eb416e82db186a089c0ee8a5104b207dc3c5839508f9045e5778ec100bd044e4b78c05006d043e001892f127e126c62b410b92fa19d202fc475090a039417f831f01d2017c26b8ed110cd03ee44c891f149103d653e84b9078103ce5728a2d0c462c2a00ac0e9063d00460088015183103b61648a470385017e775805e81d73ba419b40e99dd2017a073cec50da90396778837e81bf03cc39140d98d5e037a065c037049501360268af081831afc17a401f8932007a05ec77d0461003e24d8a9a801b003c00640a3954a028a012ca3100490026525800881630c3c23540af88a211aa051ca550a5502864a5864b120607943e98187006502760df81c1135a035204dc7ad03be07942ac871e8123223c5b8408f8eba2bb42a78a7d011e2fac52e8246811f2bb453e8b2a811b13b42828320803f0dc400f408795da29f444b8be6810b2ba42a789410bc500ae57680b515d21d742a781d1167a29f44dc8a991356250c01581de810300bc302824d06a101fe017840d17b901ee52b8b3d180d01e649e8b0c80d72bbc1fb83610cd601e430286a700d616da03cc66b05ee1032030c1130c4101660a1866e809f2b945768a2d14fa013a028cd0f1a22) (ReplayFast.packedGroup 6 0x82413540578bfe015c514805918922ba451482e9010e00fc5a9808c80b32bbc18480c104b2181405e80fb133d015e57680070932000c13b834d012200bc0a183ed021e1f142b0807f05ba0b6c4b281bf074e0ff41fc840f00522744104892315de0f0407e89d6807f2bb42a78130803b00fc5728aed0fb2293c003849915d2000c13f801d112222544498ad916322a1a00ec03f15ca2ba43b68aed0a9e007449782cd0076207a00ec003000e09fc14a8d3703ae096c04a859715d233ec01f8ce7003a2b9425d8937160602c43118aed15c61f6452784990c52392c73f8e5d07260164003849915c6000c13f803f15ca2ba45768057010a04642cf81b302ae103456c864880b3353431785ff0ace046437281231d82021426383130a6a29d46bc819f171e215408f8ab91cc21134537847500b2055c0aa840d062e036a02cc003000e2bb4572856715de0f9c7608ae90eda12641ee897f04b2016422c80eb09460c7c02d8ee510ce2c4c1c481030905016657683d90d1d015e5748aed0a9e29f454c80f311ee155201fc0070286000c1f68aed15c61f64527849915d2153c13f803f1742224444a889308b62b6410780570fb2293c576854f00ba2ac40f2850710bd015e577808501820d9c1ee897f04b215c408981fb0c0a0e940fb80b8807f000c003827f028612645718aed15d200fc497809d0a962f3c577878b01820d9c4bf86050226248a01fc00715da2b8c3ec8a4f09322ba43728059010a00fc07b8081157e27ec05d806a807f39fc5768629000e1264571800304fe39747258d37012a03446a68811052a096c2cb8ae90c5e05f463e80d30a6a067c42a8ab919d201645778367028625fc12c839504a6075c05883931d8229d406087d90bfe293c2a78d79171e047c7308a6f08ea12140568459022629ec30281f711a21e2c02b8ec115de33ec57686291c96001c0018c6709ae00fc07584a3063e016c77280e705ca189406780791649015e3df80730172015c33d855b0f0607540c688e6815b001c57683670286000c13f849912fe03fc57440858bfe293c31b80ad03061df443e8085054d0166001800704fe2bb457187d915d2153c53e857f06e2036c02c833509850346003849915c6000c13f8aed18aa2f3c04f81b70286197410183f907da03443788ae881a32bbc1b383dd170625fc1a78259072a1f645278183135d022e70a8bfd011503060038205000500d64978034816b001c1bb84990006014c394404381da210a004c003000e09fc1f08042800f2ba4003858100122bc2042caef15da02d401b86af0a9e1d7400182bd121a0d841dc81d513ba0f640dc83950182040c11d8459010a15c2030c38d00c219ea055caed14fa04da047c7d915b204ba041c6a110c20474068405d95da29f414240098936001c3ae8003149e18dc004832b05a2076c09287a90c2e09ec302895302761f6405688dd106e23a4285805d0efa17fc2678aa3082a178438485590ab600dc0b589fb025a2dfa02ecaff0e9500260038a4f00ba04ec001849b15da225430b8953001217fc357877d0a9e18dc3ae84cf15462b8c1ea8139026620dc20a870480bb001c527813b000e2bb405a85ff0efa153c31b8a4f09361d740018ae30272017413a810f17ba023c4f982dd05b62bbc28080ab1382168c11481bf008a03740788ae50106042c62140ab800e2b8c31b875d099e2a8c55380b5027d0176003875d15da153c57181390c6e133c5518aa7016a17fc357877d149e000c3ec86e5027e01745d1850b0156302420a868115ca14040d08083026a14ba042c6a50e160212022c037008a077a02ec7d9000e02d4357854f09361d74001803717ae0af44868a350ebe2bbc1b083b900ba09641ca8a8703be2b941148207127104fe3ec85ff0efa18dc52788590cfa060c01b8bd703a606343248207172625242ae86cd07ad04e6123810f027104ee2bc8575006e0aba099c7d90c6e293c24d8003112a224430b895310be142c5af813282731f641564133912a0eec4b885fb12ce1cb443b413195da29f41f24011838207ba003c01115e228a45718007000604c401b800f01a904c65788007000604c4008807700062bc40038ae315ca003c04e413195de095c3bc80df95de17fc527816b076a243206ac94b04290276514826712c617fc5278af10a961f6424d890d0a12142c34e89d50ebe260c4c4898d103615242dd856f06c61a8a01ac57b0069022e30d80de80232bc4571800700060cac04e82d1093603540078125063a254c41b8a4d0fb22374474808b0fb2126c3f885ff0a162b2c2ac855b006e05ac4fd875f00222bba045cae501162bbc2298ab5002227340e581e50ab204c2045c96311410046229849b05a2000c176808b07560042098cadb11ca241417c412f91021e9a096c36108010496140831881eb17c409c4087810e117200acbf51736017c39d8015062101ee45f807a81b72934103400795e2126c003404595de31243eb8a4f0a9e000c28789e113f609641dc80f508950066539892f056200d4543400795da0064447892f15e2001c52781250d6a06dc5398a290066011406d412595da0064497800714e628a40228a73145201dc577892f15e21db43118a4f0a9e000c50d8ad70a1e249c01a87c1150e087c3268c4904b203d42b740db925e1db42a78ad7124e))) (q (q (ReplayFast.packedGroup 6 0xf476080091cfe2bb43148e5d1c9635e40078d4d0c5e004c67d8263140e3034005830f08d60e4c53a8333174e26b45628019042231f416488111696067c42a8ab9022e29bc730811f171e2f2c58b8ce907a22a1a01ece0104d2215455c811714de39845b488bf169600f4408405394ae1b6456c8bd90fe5010e52b8ab1174610dc3f9403d98fa0b2201bcaed0c52392c30d80091cfe39746bc8af1002638540038cfb044a02f44658c7d0f2e34dc52382c90086380403680af00c609a41c988bf10aa2da455c8e6106b229bc3788116804b003c52b8007065e2b1400e8bd88033004c02b8a570a161f343a7859d0b0e0c82004caf114ae0024447891f15da00440078a5700322ea45778bad0d6a017200cc94b001e2bc452b803d000d00265788a5700220024009800f1296015c52b80190026252c02b8af10d6a1bfc21f803508a604545774019929600cc02d4009801e001c05e86b5001100464b980be801f2bc40038c5515c5001e01b8ae514e628cc00c807315da2bc40128ae30912001c16f838f07761ea41fd89870222036440d855904de02dc0fa400780262b9401b8a33003201cc0128623149e29cc57683d115c612241ec85ff00222a2c003800f15ca28cc00c803700e6188c5278aed15c60d341ec83430bfe014c571821d15da2bc40db834d02560cf422c80d7166a031c04481cd00aa0db4354405382221f44473855d0df209743d0400f801e2b9409580330d92061c36583c8801f04443e887b711ce054c2ad893b126a0a8c3f284f503b220fc035802311120a0c08384d8800f00dc5728a33003201cc5768ae3069a0094578828b03260ce40a987b701b2001c007402595da0f445728a33003229cc029888f004a24ac53b8b6d15161f7c48d8421023613d403540739466293c3118af115c60b44177828b100e01dc50d8aef08a62ad2035cae514660bf201bc01314ae2b943118af100d61ad40db81bf03821b8c2ff80110066079452b803712a625244a8894b077e2bb403c89ad00d101ae57887d90026295c572862300d62bb43718a730bfe2b8c039807f05be23644498891158a2b2c47e80b703e901fe0098ae50c46295c3ec806b15da29cc37183d900e625444a485ff00221b9447381e50ab6032c5d18879035214b434740378fb2295c42f84d30346142c0e5855b006e27ea03cc80b03ca214449d802280e7217c260864880d72bc43ec8a5715ca188c19782d1158a217c26988e915c6142c539815914722bcc21c886d0b8a156406c826f03de0f6c3ea8715046d01a61068333174e0c6c16f89531635019e57686af14b617fc3ec85e90e0a183c01983650e161c4426989dd101625244a888d913b614b42e3812880c31ad43a2860880bb00cc52c405b953a028202ccc5515c5015e52b8b0516f20262029ca33003200d2027c63b182a0ba201ac03515d9012606a854b02d61f6401b85090ab60f6444e404580d22bb2020c4990d860484465403f8fc2054a01ec499003a019a01dca2b0402258c2dd8013149e258c2ff869715c607c401481f30d6a105a01ac92b132d00be6bc8c0d1a6e024a015c5510d2200f42aa40298c76107a00fc8b908121a6200dc5ff146629cc00d401d95c617fc2ac803315960a6a00dc92b003a1edc4c38243003500760f2890b1019006e0e38522801f003c088401989f62b92008c77b09b500264a58008801f2b8c3878559006609bc4604009806610e2003c49f0326167a001caf10012000c003800f15c5001e57480190022002406a8a290fb2000c12b800707ce00dc4fd80df131e099c3a04019800e002400d8002802300240018011001e2b8a008caef00222ba400c8a7312961f6452688e912c628a404d821480332b940088ae9013a2bba008c009000e006c001400995e22b8c5748aed0a9e001c00184990032053c00487f9021e17fc5778a7d0ace2b940de801f12c602d454a875d00921abc609400995d22bb42a787d900121db45268011125e223c4a5803b10d2207a008c0070032053c24c800315da00242b38aef06ce29343ec8ae904fe04244bf8259072a004402082a9135d00460048ae900322bb42b38aef000629cc003814f093209fc060836712fe2b8c3ec82210a4e00442178605029607dc14e83bb01b6157a004c01915c62ba4572800915da00ec4a5888f000e000c02987d90442053c24c8a4d179e23a43fe848b085e02ac302827d01822bba004c019000e12645748ae30442236c001827f013e2b94526805307da053c576854f00520d9c06083dd0012181420886190ffa0fe4101804916b6057c00e85950882023c015861f13ad00a657486f115dd00763ec82471242020a00cc02915ca188c574876d15da2b8c00e810f0006001c13b8499069a02440278aef005e00d45148a7300320004624804514f20b02017c00715ca1db43118aed021e12640018277069a02440278aef06ce293c2a7819312fe096434885ff00c20f62014c01d0006001c00f8ae3005e050c576810f04ee1264574854f069a024402b8aed000e12640018277069a02440a1810f0a9e06dc1a58c550cba0fe41658203005215f41238655007e2bbc1b3830917060f7c12c82bf13a2084c071822f0d2100a657680070932050c0db83f90696000c13b834d012200bc1f6810f0f8a158416e82db12ca0e9c1fe802913a2) (ReplayFast.packedGroup 5 0xc1c39b80e505fe0c7c0748b9b06ae398407a8b8f179601c458b4011817a01340084021800e2bc462a8ae2802f2bbc00b86f080331ef453e888f0a9e1b5a00bcaf10012005c57780070076266200bcaf1000e3154571400d95e20024576800d037e07040668ae2801b2bb4578800d08a6004c003805905a21ecc05e844300232eb44b9801d03490036003800915e20164576899900762bba004c01100121df4578800d05a2019a008c00715e2003416d82dd14a2080400b400d80122bc40038201001a004400b877d00cd005e0938ae2802300340048007028607a40f5877d00ce004c52b80090c6e1df458282b9039a00b407780d8801f01bc04480c8801b004c004863714ae0cbc562805717b203bc06c400995e238540038201002633ec6bc800f1a9a18bc00580090c4618ec3d98061002e07e40f9802f037e0704390846b00320b442068e5d15da392c314819f01162154006800915e200641688020801b3b04183800d0c76295c18a80390a1a12cc58a400d9cfe2ae40068e010c3622fc5b48e6114de045c36c80390a1a1eac2ff8a62801b0ccc4d6800d00220c6a010caed14fa22ec59e810505d100666bc801319f6003c3178d4d0016001c57880090c7600bc390846b040207cc3d98623002e018431986391c2a39740108aed1c9618a41dd819f01162154012802115da002459e8a7d00320ba2012caef1d820c1c0128af100121ecc0e081bf000e080431d81f9004e1e5c57180c3001a28a402740259c02186c45f8b691cc20d5c01288bb14ae0282012ce7f00ea29bc1b381168043001c00780090c76018452b832f158a00cc5ec4009802633ec007862f1a9a002c6bc8af11c2a001c00482df05a20b7416d8e5d15da392c2c2891d14a2309431481bf087600bc390846b0726009476080371c0209a430d8855060e008473f8ab90056001c007801c80571eac2868c7d12c20b2436c806300f5008657688bb07b22bbc52b892b15c6012418a8a590042153c116802a806f08945768af1002626b40348a5715da2c143a781e502c900960fb8aed167a29f44ae801991760412008c0c315c500265788a570022004c30d80091cfe397467d800f0c5e35340058d7915e238540128aed1c9618a401b80190d6a06fc0e0879700ea34dc70088931122098c2688a070e3a30341c9826910aa2ae41ac804315de3b04029805f14de39845b488bf00c631f41644019804a2bb43148e4b0c36002473f8e5d002633ec007862f1a9a002c6bc8af114ae385400382010d8626a40fa82b9087e02cc04b8019004a1bc200ccaef1d82082c69b8263140e3034187846b072629d4571835d00a2)) (q (ReplayFast.packedGroup 4 0x2a405283cb0e6204040d58b5b07e205ea005c7a904022b8c1a68127043a2f7409e800a801f002400887a906660fec0078aed15de258c53e8a2b0f7a01f40534011801e2bb4495800d0026000431b888f0022003c576800115c62aa45278af1000e1cbc534804a802317a443f855908f5003e000800915e226642c0400d80021df2005c00f115100065788009000e00440df8001081a264c571400195e200440048807004a001c004801715e200440e088070042004c67d8d3704c6290c3178d4d001635e4606830f001a18a472e820115c6264c1a6873505de18141b68e011c9600040c08393003a00ec2ff8c7d1d8200a4164806315a2215400f82590f6e0d4434681210d320104768830718fa004c5278e4b1c0218bc67d801b10f6006467489b7162e011c5e582b3171e0f4c07a8625002900965ee8ae2802b398400a401f95e2002440382ef1256223c009852311e223d4051803f008a2894517887f0ef62bf2008caf10012001c10087b3135207d42eb80bd003e004c003801700421ecc4d48609028200440068af10402175c05e81f500122b8c52785ff10fe21641e88acb0ab6038422184590069007e3d48ae3069a2f744548a4f0bfe0974565855d115e19da00cc62f00260b244088b4b1c0224ac4478e4b0c5233ec00c801f1d82) (ReplayFast.packedGroup 3 0xae90006000424d8af08003004c003820100122bc40008637001a002c16f82d105ba0b6c5768a51002a1abc52785e90d82216443f85ff01b20f4433e855d15c6143400783d90e0a00143e887b700220d34018870b02a6148c302840d0796251449d89350bda03f40d580f902ee271c50c8aa7004500560038af100160b6c16e8201021a2b8a008c28d149e07dc0b18038801f2bb457786df0d9d002e0098a4f001200443d48329001a000431b8af1000e0804007801500120044578800b000d00562f4885910fe17fc06c855d15c6143433e800513260d3452980c500622d840f480650166))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4408800080a400008081006000000000000000084000000810000004000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4408800080a400008081006000000000000000084000000810000004000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4408800080a400008081006000000000000000084000000810000004000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [26, 52, 59, 86, 91, 157, 158, 168, 175, 183, 202, 205, 207, 215, 231, 235, 242, 246] 0x4408800080a400008081006000000000000000084000000810000004000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j11.mp hpred)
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
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 79 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j9.mp hpred)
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
    exact (j17.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 101 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 36) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 36 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j15.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 123 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 58) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 58 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j16.mp hpred)

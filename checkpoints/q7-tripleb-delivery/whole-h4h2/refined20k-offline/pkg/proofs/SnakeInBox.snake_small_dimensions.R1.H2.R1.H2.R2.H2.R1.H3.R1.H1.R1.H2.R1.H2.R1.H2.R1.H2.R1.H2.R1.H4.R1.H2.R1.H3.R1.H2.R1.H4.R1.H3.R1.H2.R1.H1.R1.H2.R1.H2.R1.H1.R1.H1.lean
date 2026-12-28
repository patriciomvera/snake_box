import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x16fed829e)) (leaf 0x1622b45282d)) (.fork (leaf 0xba15422815) (leaf 0xda1341680d))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xf21dc39857) (leaf 0xfedf625e)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xea19431845) (leaf 0xc758723e))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1de3ac7186b)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x13165b27a))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1ea2e45a895)) (.fork (leaf 0xf61742d853) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1b235464859)) (.fork (leaf 0x11e23445883) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x19e3346584b)) (.fork (leaf 0x1d61b43582b) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x10914b) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x14227c4e899) (leaf 0x1458da)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x188f0a2ac)) (leaf 0x1622bc56831)) (.fork (leaf 0x1ae1dc2f857) (leaf 0xbe15c27847))) (.fork (.fork (leaf 0x720d419825) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1f61ec3585b) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1c631c61883)) (.fork (leaf 0xde19c31827) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1de3ac678af)) (.fork (leaf 0x17a2744d81d) (leaf 0x1418d2))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1822e45b839)) (.fork (leaf 0xbe16c2b84f) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x105139) (leaf 0x1d6394718c3)) (.fork (leaf 0x16224446889) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x19e32c6388f)) (.fork (leaf 0xfe1bc3382f) (leaf 0x12b826))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x110a1f)) (.fork (leaf 0x16e2bc538a3) (leaf 0x15deb4294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(inc h 54 6 (by decide))⟩,(up h 86 [88, 82, 22] (by decide))⟩,⟨(up h 42 [46, 34, 10] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 90 [92, 74, 122] (by decide))⟩,⟨(up h 45 [46, 41, 61] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(bitC h 36 0 4 (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(inc h 61 7 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨(up h 43 [47, 59, 107] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 92 [91, 96, 28] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(bitC h 27 0 2 (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x153876)) (leaf 0x17e2bc5588f)) (.fork (leaf 0xb215c29817) (leaf 0xde19c17827))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1b235462895)) (.fork (leaf 0x1021e43b839) (leaf 0x1035ff3fc)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x17e2ec5b8af)) (.fork (leaf 0x1ca1b432845) (leaf 0xced96242))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1e23b4758e5)) (.fork (leaf 0x13e2744d893) (leaf 0x1376674cc))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1ee2dc53837)) (.fork (leaf 0xfa1742d855) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x13e2444788b) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1da3344684d)) (.fork (leaf 0xfa1b43582d) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x1141f7)) (.fork (leaf 0x1822844e821) (leaf 0x15369f28e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1e62ec5a8b3)) (.fork (leaf 0xc21642b819) (leaf 0x2023c440871))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1ee35c63857)) (.fork (leaf 0x2022043f841) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x10d1c7)) (.fork (leaf 0xe21a433849) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1f63dc798d3)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x144e82286))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x17a2ec4d83b)) (.fork (leaf 0xe619c32863) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1ca31452865)) (.fork (leaf 0x16a2744c895) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x7e0bc15827) (leaf 0x1a233c668c9)) (.fork (leaf 0x1e61cc31833) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x2102202402803004)) (.fork (leaf 0x1762bc568ab) (leaf 0x1656c3584)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(pinD h 58 0 (by decide))⟩,(up h 87 [85, 95, 71] (by decide))⟩,⟨(up h 43 [44, 41, 11] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(prev h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 91 [83, 123, 27] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(bitC h 58 1 3 (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 89 [90, 93, 121] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(bitC h 34 1 0 (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 93 [94, 77, 29] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 31] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x176ee62a2)) (leaf 0x1622bc558a7)) (.fork (leaf 0x3503a05c0b015422014) (leaf 0x13e25c0f817))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1ba3646a8d3)) (.fork (leaf 0xfe1dc33857) (leaf 0x130830)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xda1a432825) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1f63ac5586b)) (.fork (leaf 0x1b22644b889) (leaf 0x1346614c0))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x17e2dc59837)) (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1c23746a8cd)) (.fork (leaf 0x19a2b44688b) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1a23346288d)) (.fork (leaf 0x1d61ec3584b) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1822844f891) (leaf 0x1468dc)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x2b7)) (leaf 0x1e22c457831)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xb215c2a853))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1be35c69897)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1ca334648c5)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x12581a))) (.fork (.fork (leaf 0xb212423809) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1ba2f44e895) (leaf 0x14167b284))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1f22e45a8a9)) (.fork (leaf 0xfe17c2b81f) (leaf 0xbbd702de))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x1a625c49883) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1de33c4784f)) (.fork (leaf 0x1021c43786d) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xe214427811) (leaf 0x85)) (.fork (leaf 0x1d22a453889) (leaf 0x161ebc296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(inc h 56 6 (by decide))⟩,(up h 87 [88, 85, 83] (by decide))⟩,⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 106 [105, 108, 110] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 91 [89, 95, 27] (by decide))⟩,⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(start h 3 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 78 [74, 94, 110] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x15587a)) (leaf 0x3b8580af1542984702e)) (.fork (leaf 0x1ae1dc2c857) (leaf 0x7e0ec1b833))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xfe1ec3985b) (leaf 0x106605262)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x17e2dc4f83f)) (.fork (leaf 0xde1a433863) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1da3ac6686d)) (.fork (leaf 0x3343685d09e13826c4901a) (leaf 0x13a66d4d8))))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0xfa1742a81d) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1101df)) (.fork (leaf 0x19e2bc4788b) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1be344678c7)) (.fork (leaf 0xe21bc3582f) (leaf 0x12a824))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x157ea8290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1e62ec598a3)) (.fork (leaf 0xc21642a819) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1b235c6a859)) (.fork (leaf 0x18624c41803) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x1b232462889)) (.fork (leaf 0xe21a432829) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1be27c4b81f) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1762ac4d83b)) (.fork (leaf 0xe61ac33863) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1181e9)) (.fork (leaf 0x13e2644b893) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1a233c48851)) (.fork (leaf 0xf21d432855) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xba15429845) (leaf 0x14620c11803)) (.fork (leaf 0x1762bc558a3) (leaf 0x1696cb594)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(pinD h 60 0 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨(up h 43 [44, 59, 107] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(low h 77 [78, 79, 73, 93, 109, 13] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(bitC h 46 1 1 (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 89 [93, 81, 121] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(bitC h 51 1 5 (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x172ede2a0)) (leaf 0x15a2944682d)) (.fork (leaf 0x1aa1742a815) (leaf 0x13a2540e815))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x1e635469853)) (.fork (leaf 0xee1cc33857) (leaf 0xffdf825e)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1822f45a8ad)) (.fork (leaf 0x1ca19431845) (leaf 0x120810))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1d638c6586b)) (.fork (leaf 0x117197) (leaf 0x13365f4bc))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1722dc598a7)) (.fork (leaf 0xf616c2984b) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x3b03e0700d91ac3204c058)) (.fork (leaf 0x13a2444688b) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1d633c6588b)) (.fork (leaf 0x1d61bc3582b) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x14227c4e821) (leaf 0x14ce92522)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x18c7112ae)) (leaf 0x1822c457891)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xba16c2684b))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1b235c63857)) (.fork (leaf 0x104a07) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1aa334628c3)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x18e19c23843) (leaf 0x2023c4778e9)) (.fork (leaf 0x1ba2f45089d) (leaf 0x13f677282))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1722dc4c839)) (.fork (leaf 0xbe16c2781f) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1a22c448889) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x19e32c4784f)) (.fork (leaf 0x2dc3b83f0700de1a82702e) (leaf 0xf15db256))) (.fork (.fork (leaf 0xe214427849) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1161a7) (leaf 0x15eeb6294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(inc h 55 5 (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩,⟨(up h 42 [46, 10, 106] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 105 [106, 121, 41] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(bitC h 10 1 5 (by decide)),(prev h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 91 [92, 89, 83] (by decide))⟩,⟨(up h 45 [41, 37, 61] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(low h 108 [107, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(inc h 62 7 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 51, 99] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(low h 55 [56, 53, 63, 39, 23, 119] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(bitC h 18 1 4 (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x154878)) (leaf 0x1de2bc4782f)) (.fork (leaf 0xbe1642b817) (leaf 0xf61ac1d82b))) (.fork (.fork (leaf 0x760d419823) (leaf 0x1ea35462895)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x1318b2)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x17e2dc5789f)) (.fork (leaf 0x390360680ca18822024) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1762744d88b) (leaf 0x1386694d0))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0xfa1742d81d) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x19e27c4888f) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xfa1b43284d) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x2023e47b8b9)) (.fork (leaf 0x15a2a4528a3) (leaf 0x1488e0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1762dc59893)) (.fork (leaf 0xf21642b819) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1c23646b8d5)) (.fork (leaf 0x12622c41803) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x19231c62889)) (.fork (leaf 0xf21a433829) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1f63cc69873)) (.fork (leaf 0x13e26c4b81f) (leaf 0x145e84506))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1f62fc5d83b)) (.fork (leaf 0xd619431843) (leaf 0x11e80c))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1aa2744a815) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1a233c66851)) (.fork (leaf 0xfa1d439865) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1d62b4558a3) (leaf 0x1686c929a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(pinD h 59 0 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩,⟨(up h 43 [44, 47, 11] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 106 [98, 122, 74] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 89 [91, 93, 73] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 93 [95, 125, 29] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x152874)) (leaf 0x1de2c4578a7)) (.fork (leaf 0x3502e0580aa14822014) (leaf 0xda19416825))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1aa34c62855)) (.fork (leaf 0x1ee1dc33857) (leaf 0x1025fd3f8)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1822fc5d8af)) (.fork (leaf 0x1ca1a432845) (leaf 0x121892))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1722844c889) (leaf 0x13666527e))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1ee2fc5b897)) (.fork (leaf 0xc21742d855) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1ba3546689d)) (.fork (leaf 0x19a2b44e88d) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1da3446684d)) (.fork (leaf 0xe21b435865) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1c22844f821) (leaf 0x150e9a28c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x2bf)) (leaf 0x16e2d4598a3)) (.fork (leaf 0xf21642b855) (leaf 0x1b235c2c857))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1ae34c4b857)) (.fork (leaf 0x1021fc3783f) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x19e324638c3)) (.fork (leaf 0xf21a433865) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1f63d4798d3)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x14267d4f8))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x17e2f45d8b3)) (.fork (leaf 0x1021842c821) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1da39452865)) (.fork (leaf 0x1aa2644a893) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xae15429813) (leaf 0x4f01e)) (.fork (leaf 0x1d22c454889) (leaf 0x14c868)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(pinD h 57 0 (by decide))⟩,(up h 87 [88, 83, 119] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(prev h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 91 [95, 75, 123] (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(start h 7 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 93 [94, 95, 89] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x185703604)) (leaf 0x1622bc568a9)) (.fork (leaf 0xee17c2b847) (leaf 0x20230440841))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xf61cc3585b) (leaf 0x1328b4)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x2023045c8b1)) (.fork (leaf 0xde1a433827) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1e23bc758af)) (.fork (leaf 0x13a26c4a88d) (leaf 0x13b66f4dc))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xc217c2d81f) (leaf 0xb4d62234))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x2023846c8d1)) (.fork (leaf 0x12223c46889) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1be3446788f)) (.fork (leaf 0xde1ac3384f) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x15a6ad292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x17a2e45a8a5)) (.fork (leaf 0x109159) (leaf 0x17e2dc4f897))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1c23646a8c9)) (.fork (leaf 0x19224444809) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1d21a432829) (leaf 0x12781e))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1822f45d8b5)) (.fork (leaf 0xe619c31823) (leaf 0x11f80e))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1f63b4758cb)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1c234466891)) (.fork (leaf 0xfa1d42a835) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x15222414809)) (.fork (leaf 0x1d62bc5588b) (leaf 0x16c6d129c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(prev h 60 7 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨(up h 43 [47, 35, 59] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 96 [92, 88, 128] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 90 [92, 94, 82] (by decide))⟩,⟨(bitC h 43 0 4 (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 117 [118, 125, 101] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x150870)) (leaf 0x1622b44682d)) (.fork (leaf 0xea1742a815) (leaf 0xbe13c0f80f))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x1e6354698c3)) (.fork (leaf 0xf21dc2b837) (leaf 0xff5f725e)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0x1ca1d432863) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x10613f) (leaf 0x1de3ac5586b)) (.fork (leaf 0x32c3585b09812e24843016) (leaf 0x132e5e27c))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x17a2d452895)) (.fork (leaf 0xbe16c2984b) (leaf 0x1da3ac568ab))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1f23646a859)) (.fork (leaf 0x15623c45883) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1d63346588b)) (.fork (leaf 0x1d61ec3786b) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1822844f89d) (leaf 0x14c69128a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1578fe)) (leaf 0x1e22c4578a9)) (.fork (leaf 0x1ae1dc2b817) (leaf 0xee19c2b847))) (.fork (.fork (leaf 0xea0e41a833) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x1f61ec2d83b) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xee1bc33827) (leaf 0x124898))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1de33c5786f)) (.fork (leaf 0x17a2844e88d) (leaf 0x13e675282))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1722dc54839)) (.fork (leaf 0xbe16c2b81f) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x1e6394718c3)) (.fork (leaf 0x16228448889) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1de33c6588f)) (.fork (leaf 0x1de1bc3384f) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x34c3985b0a814e28843026) (leaf 0x15e6b5294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(pinD h 55 0 (by decide))⟩,(up h 86 [88, 70, 22] (by decide))⟩,⟨(up h 42 [46, 58, 10] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(low h 75 [76, 73, 67, 91, 107, 11] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 90 [94, 82, 74] (by decide))⟩,⟨(up h 45 [47, 41, 37] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨(up h 43 [59, 11, 107] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 58] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 51 [55, 59, 19] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 83 [84, 81, 91, 67, 115, 19] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x17def42a6)) (leaf 0x15e29c4782f)) (.fork (leaf 0xbe1642b847) (leaf 0x620bc1682b))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1ea3646a855)) (.fork (leaf 0x1021e434859) (leaf 0x103e003fe)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x17e2ec5789f)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x122814))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x17627c4e89b) (leaf 0x137e684ce))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0xfa1742d84d) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x19e2444788b) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xe21b43284d) (leaf 0x1298a2))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x2023e47b8e9)) (.fork (leaf 0x14e29451883) (leaf 0x1546a128e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1e62d459893)) (.fork (leaf 0xf21642b849) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1ee35c4b857)) (.fork (leaf 0x2022043e841) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1151c7)) (.fork (leaf 0x1d21c434867) (leaf 0x12689c))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1f63cc718b3)) (.fork (leaf 0x1be2844f81f) (leaf 0x145683504))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x17e2ec5983b)) (.fork (leaf 0xce19431823) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1aa2d44c895) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x1e2344678cd)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x2402803004003004)) (.fork (leaf 0x1d62bc568ab) (leaf 0x165ec4586)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(inc h 58 6 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩,⟨(up h 43 [44, 47, 35] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(prev h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 89 [90, 73, 121] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(bitC h 34 1 4 (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1776e72a2)) (leaf 0x1622bc5588f)) (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1422741081d))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1b235469855)) (.fork (leaf 0xfe1dc2b837) (leaf 0x101dfc260)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1fa2f45689d)) (.fork (leaf 0xea1a432845) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x10210418821) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1722644a889) (leaf 0x134e624c2))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x16e2cc4b837)) (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1c23746689d)) (.fork (leaf 0x19a2744888d) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1ba3446688d)) (.fork (leaf 0x1d61ac2582b) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x1f23dc798b7)) (.fork (leaf 0x14227c48821) (leaf 0x14fe9828c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x2bb)) (leaf 0x10e1b1)) (.fork (leaf 0xc21642b855) (leaf 0xbe16c2b853))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1ae34c63897)) (.fork (leaf 0x1021fc3d85f) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1ca354668c5)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1ee3d4798e3)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x141e7c4f6))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1f22e45a899)) (.fork (leaf 0x10aa13) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x1a62cc49883) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x1021c437831) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xae15429843) (leaf 0x87)) (.fork (leaf 0x1722a452889) (leaf 0x1626bd296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(inc h 56 7 (by decide))⟩,(up h 87 [88, 85, 71] (by decide))⟩,⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 106 [105, 108, 42] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 91 [89, 75, 27] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(start h 5 (by decide))⟩,(bitC h 23 1 0 (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 121 [122, 123, 113] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 92 [90, 76, 124] (by decide))⟩,⟨(conC h 4 (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x184f022aa)) (leaf 0x2f8580af1542984702e)) (.fork (leaf 0xee15c29817) (leaf 0x1722d41c835))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xfe1ec3583b) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0x109121) (leaf 0x118a2f)) (.fork (leaf 0xee1bc34867) (leaf 0x123896))) (.fork (.fork (leaf 0x103145) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x11719b) (leaf 0x13ae6e4da))))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xc217c2d857) (leaf 0x11a804))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x116a2b)) (.fork (leaf 0x19e27c4780f) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1a233c6388f)) (.fork (leaf 0xe21bc3382f) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x16a2b4548a5) (leaf 0x1498e2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x3642e85b0b416628849032)) (.fork (leaf 0x1b21642a849) (leaf 0x17a2d44e895))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1f23646b8c9)) (.fork (leaf 0x13224444809) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1d234464889)) (.fork (leaf 0xf21a432829) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1f62ec4d83b)) (.fork (leaf 0xd619c31823) (leaf 0xc4581300))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1da3ac718ab)) (.fork (leaf 0x16e27c4c897) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1e2344668c9)) (.fork (leaf 0xfa1d432855) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x12222408809)) (.fork (leaf 0x1762bc5588b) (leaf 0x14e8ec)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(inc h 60 6 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨(up h 43 [41, 59, 11] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 4 (by decide)),(conC h 11 (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(bitC h 12 1 5 (by decide)),(prev h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(low h 89 [90, 91, 93, 81, 73, 25] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 93 [77, 125, 29] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x173ee02a0)) (leaf 0x1da2f45682d)) (.fork (leaf 0x1aa15422815) (leaf 0x7e0dc0f817))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x1e635c69893)) (.fork (leaf 0x1ee1dc39867) (leaf 0x1005f925e)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1822f45689d)) (.fork (leaf 0xea1b434865) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1f63ac658ab)) (.fork (leaf 0x1422644b889) (leaf 0x133e604be))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1ee2e45b8a7)) (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1151d9)) (.fork (leaf 0x15a2744688b) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x19a32c4684d)) (.fork (leaf 0x1d61ac3184b) (leaf 0x128820))) (.fork (.fork (leaf 0xda1342580d) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1c22844f899) (leaf 0x14d693524)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x2b3)) (leaf 0x1e22c457891)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xf61ac2d84b))) (.fork (.fork (leaf 0xea0d419815) (leaf 0x1ee3646b857)) (.fork (leaf 0x1021f43a86d) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1ca354628c3)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x2023c4768b1)) (.fork (leaf 0x17a2744a88d) (leaf 0x142854))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1822e45a8a9)) (.fork (leaf 0x1be17c2d81f) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1e63ac71863)) (.fork (leaf 0x12e25449883) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1de33c6388f)) (.fork (leaf 0x10a16f) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xc214427811) (leaf 0x2023fc60881)) (.fork (leaf 0x1622a453889) (leaf 0x14b8e6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(inc h 55 7 (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩,⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 22 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 91 [92, 83, 123] (by decide))⟩,⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(bitC h 43 1 4 (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 6] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(start h 1 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 58] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 78 [74, 70, 94] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 47 [45, 15, 111] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1816fb2a8)) (leaf 0x3b85f0b015e2984702e)) (.fork (leaf 0x1ae1642b847) (leaf 0x1622bc1882f))) (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1aa3144a855)) (.fork (leaf 0xfa1ec3585b) (leaf 0x105e04262)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x17e2dc5783f)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x17627c4d88b) (leaf 0x1408d0))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0xfa1742a84d) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1be33c4f85f)) (.fork (leaf 0x15e27c4788b) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xda1942682d) (leaf 0xeadce252))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0x2023e4748d9)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x156ea6290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1e62dc598a3)) (.fork (leaf 0x1b21642b819) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1f23646b8d5)) (.fork (leaf 0x18622c41803) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1b232463889)) (.fork (leaf 0x1d21a433849) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1e638c69873)) (.fork (leaf 0x1be27c4d81f) (leaf 0x146685508))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1762cc4d83b)) (.fork (leaf 0xe619431843) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1d239454869)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1a233c64851)) (.fork (leaf 0xea1cc32835) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x11620c05803)) (.fork (leaf 0x1d62ec568ab) (leaf 0x168eca592)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(inc h 59 6 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨(up h 43 [44, 35, 107] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 95 [91, 87, 31] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 89 [91, 81, 121] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x17a6ed2a4)) (leaf 0x15e2ac5388f)) (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xea1941a825))) (.fork (.fork (leaf 0x102131) (leaf 0x1ba3646a895)) (.fork (leaf 0x106a0b) (leaf 0x102dfe3fa)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1822fc5b89f)) (.fork (leaf 0x1ca1d436865) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1b22e44c889) (leaf 0x136e664ca))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1ee2dc53897)) (.fork (leaf 0xc21742d81d) (leaf 0x1de3ac678cb))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1fa3746689d)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1da3346284d)) (.fork (leaf 0xda1ac3284d) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1422744c821) (leaf 0x1478de)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x1e62dc5a8b3)) (.fork (leaf 0x1b21642b855) (leaf 0xd219c32863))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1ee37c6b857)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1ae33c638c3)) (.fork (leaf 0xd219c32829) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x142e7e4fa))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x17a2ec598ab)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x11d88a))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1ea39462865)) (.fork (leaf 0x1aa2744a893) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1e61ec3a873) (leaf 0x12d82a))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x6a054)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x164ec2298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(inc h 57 6 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩⟩,⟨⟨(bitC h 23 0 0 (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 91 [83, 75, 123] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(up h 89 [90, 91, 121] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 93 [94, 89, 85] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(filled h 41 (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1568fc)) (leaf 0x1622bc56891)) (.fork (leaf 0x1ae17c2b847) (leaf 0xda19426845))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xf61cc2d83b) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x18e31461883)) (.fork (leaf 0xee1bc33863) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x13a26c4681d) (leaf 0x13be704de))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1822e45b8a9)) (.fork (leaf 0xc217c2b81f) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x16224447889) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1de3446788f)) (.fork (leaf 0x1de1bc35867) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1f63cc7587b)) (.fork (leaf 0x16e2a4538a3) (leaf 0x15b6af292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x17a2e45a835)) (.fork (leaf 0xf617c2e85b) (leaf 0x14227c4e89b))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1c23646a859)) (.fork (leaf 0x19226444809) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1d633c668cb)) (.fork (leaf 0x1d61b435863) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x2943283504e09812c2100a) (leaf 0x1f23d4798d5)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xda19431845) (leaf 0xc658523e))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1f63b47586b)) (.fork (leaf 0x1ae27c4b893) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1a233448851)) (.fork (leaf 0x1ea1d432855) (leaf 0x12f82e))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xba1340e80d)) (.fork (leaf 0x1d62ec558a3) (leaf 0x14f8ee)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨(up h 43 [47, 35, 107] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 125 [121, 117, 61] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 90 [92, 94, 26] (by decide))⟩,⟨(up h 45 [46, 47, 61] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 53, 5, 101] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1706d929e)) (leaf 0x17a2c45682d)) (.fork (leaf 0x1aa1742a845) (leaf 0x7e0bc0f80f))) (.fork (.fork (leaf 0x820c417829) (leaf 0x1ae35469893)) (.fork (leaf 0xf21dc33857) (leaf 0xfedf63ea)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x17a2ec5689d)) (.fork (leaf 0xea19431825) (leaf 0xc758730c))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x1f63bc7586b)) (.fork (leaf 0x16e27c4b817) (leaf 0x13e84c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1ea2e45a835)) (.fork (leaf 0xf61742d84b) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1f23646a899)) (.fork (leaf 0x13623c45883) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1d6334658c3)) (.fork (leaf 0x1d61bc35863) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x10c14b) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x14227c4e891) (leaf 0x14be9028a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x15787e)) (leaf 0x1822c4578a9)) (.fork (leaf 0x1ae17c2b817) (leaf 0xde19c27847))) (.fork (.fork (leaf 0x720d419815) (leaf 0x1be3646b857)) (.fork (leaf 0x1f61ec3583b) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1a632c61883)) (.fork (leaf 0xce18c23827) (leaf 0x124818))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1422744a88d) (leaf 0x13de74282))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1f22e45b8a9)) (.fork (leaf 0xfe17c2d857) (leaf 0x11b806))) (.fork (.fork (leaf 0x10a139) (leaf 0x1d6394718a3)) (.fork (leaf 0x1a224446889) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1be33c6584f)) (.fork (leaf 0xde19c2782f) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x2023f47d8bd)) (.fork (leaf 0x16e2bc53827) (leaf 0x15deb4566)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(inc h 54 7 (by decide))⟩,(up h 86 [88, 94, 22] (by decide))⟩,⟨(up h 42 [46, 34, 106] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(prev h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 90 [92, 122, 26] (by decide))⟩,⟨(up h 45 [46, 37, 61] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(bitC h 36 0 5 (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨(up h 43 [47, 11, 107] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 10] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(bitC h 27 0 4 (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1538f6)) (leaf 0x17e2bc5582f)) (.fork (leaf 0x1ae1642b853) (leaf 0xee19c1b827))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1b235462855)) (.fork (leaf 0x1021e43a869) (leaf 0x103e00260)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xcf597242))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1e23b4758cd)) (.fork (leaf 0x13e2744d88b) (leaf 0x137e6827e))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1ee2dc4b837)) (.fork (leaf 0xba16c2a81d) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1c237c6789f)) (.fork (leaf 0x15e2444788b) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xda1ac2682d) (leaf 0x129822))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x1161f7)) (.fork (leaf 0x1c22844e821) (leaf 0x153ea028e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1e62d4598a3)) (.fork (leaf 0x1b21842c857) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1ae31c4b857)) (.fork (leaf 0x2022043e879) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1131c7)) (.fork (leaf 0xe21a433829) (leaf 0x12681c))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x14227c4b81f) (leaf 0x145683286))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x17e2ec5989b)) (.fork (leaf 0xce19431843) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1aa2744c895) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1c2344678cd)) (.fork (leaf 0x1e61cc29833) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x610a212422843084)) (.fork (leaf 0x15e2b45588b) (leaf 0x165ec4298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(pinD h 58 1 (by decide))⟩,(up h 87 [85, 95, 23] (by decide))⟩,⟨(up h 43 [44, 41, 107] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 91 [75, 123, 27] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(bitC h 58 1 4 (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 89 [90, 81, 121] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(bitC h 34 1 3 (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 93 [95, 89, 77] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x176ee65ca)) (leaf 0x17e2c4578ab)) (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xee15c1b817))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x1b2354698c5)) (.fork (leaf 0xfe1dc33837) (leaf 0x1308b0)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1fa2f45a89d)) (.fork (leaf 0x1ca1b434865) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1422644a889) (leaf 0x134e6227c))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x16e2cc53837)) (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1c23746a89d)) (.fork (leaf 0x19a2344580d) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1da374688cd)) (.fork (leaf 0x1d61ec3582b) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1c22844f891) (leaf 0x14f69728c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x2b9)) (leaf 0x3603c0600b11582a048030)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xba16c2a853))) (.fork (.fork (leaf 0x720d412815) (leaf 0x1be35c69857)) (.fork (leaf 0x1021fc3d86f) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1ca354648c5)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x1ba2744a81d) (leaf 0x141e7c284))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1722d454839)) (.fork (leaf 0x1be17c2b81f) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1d239462865)) (.fork (leaf 0x1a626c49883) (leaf 0x125e44486)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1021c437869) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x7)) (.fork (leaf 0x1622a452889) (leaf 0x161ebc576)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(prev h 56 6 (by decide))⟩,(up h 87 [88, 85, 95] (by decide))⟩,⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 91 [89, 83, 27] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 70 [69, 102, 6] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(start h 4 (by decide))⟩,(low h 88 [86, 84, 96, 72, 120, 24] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 107 [105, 111, 43] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1558fa)) (leaf 0x3b85f0b015e2a85302e)) (.fork (leaf 0xae14c23817) (leaf 0xf61cc1d833))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xfe1ec3585b) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0x240280300400420780c010) (leaf 0x1fe2fc5789f)) (.fork (leaf 0xd219c31827) (leaf 0x123816))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x1da394668ad)) (.fork (leaf 0x10d19b) (leaf 0x13ae6e280))))) (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x1822e45b8b5)) (.fork (leaf 0x1ba1742a81d) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1141df)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1de344678c7)) (.fork (leaf 0xe21bc3384f) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x149862)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1e62ec59893)) (.fork (leaf 0xf21642a849) (leaf 0x1de33c5788f))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1c23646b899)) (.fork (leaf 0x18628c41803) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1b234464889)) (.fork (leaf 0xf21a432849) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x148689288))))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x1f62ec5583b)) (.fork (leaf 0xd619c31843) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1de3b4758e3)) (.fork (leaf 0x16e2644b893) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1c2344668c9)) (.fork (leaf 0xf21d432835) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x18620c21803)) (.fork (leaf 0x1d62bc558a3) (leaf 0x14e86c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(pinD h 60 1 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨(up h 43 [41, 35, 11] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [15, 12, 8, 32, 48, 80] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(bitC h 12 1 0 (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(bitC h 46 1 3 (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 89 [93, 73, 121] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(up h 93 [85, 125, 29] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1736df2a0)) (leaf 0x1da2b45282d)) (.fork (leaf 0x1aa1d42a845) (leaf 0xea1541a815))) (.fork (.fork (leaf 0x820c416829) (leaf 0x1e635c698c3)) (.fork (leaf 0xee1cc33837) (leaf 0xffdf83ee)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1822f45a89d)) (.fork (leaf 0x1ca19431825) (leaf 0x120890))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1d638c5586b)) (.fork (leaf 0x13225c4a889) (leaf 0x133e6027c))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1722dc53897)) (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1101d9)) (.fork (leaf 0x19a2444688b) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1da374668cb)) (.fork (leaf 0x1d61ec35863) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xba1342580d) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1822844f899) (leaf 0x14d69328a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x18ff1862e)) (leaf 0x1822c457831)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0xbe16c2784b))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1ee3646b897)) (.fork (leaf 0x1021f43d875) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1ca334628c3)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x2023c4768d1)) (.fork (leaf 0x17a2844e81d) (leaf 0x13f6774ec))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1f22e45b839)) (.fork (leaf 0xfe17c2d81f) (leaf 0xb956b236))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x1e63ac718a3)) (.fork (leaf 0x340580a012223846010) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1be33c6384f)) (.fork (leaf 0x10116f) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1171a7) (leaf 0x15eeb656a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(inc h 55 6 (by decide))⟩,(up h 86 [82, 118, 22] (by decide))⟩,⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 91 [92, 83, 75] (by decide))⟩,⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(bitC h 43 1 1 (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 102 [101, 110, 118] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 6] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(prev h 63 7 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 92 [91, 124, 28] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(bitC h 54 0 0 (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(bitC h 18 1 5 (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1548f8)) (leaf 0x3b85f0af1542984702e)) (.fork (leaf 0x1ae17c2c857) (leaf 0x1622b41882d))) (.fork (.fork (leaf 0x760d419813) (leaf 0x1ea35462855)) (.fork (leaf 0xfa1ec3985b) (leaf 0x105603262)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xd159b244))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x17627c4d893) (leaf 0x140850))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0x1ba1742d81d) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1fe37c6789f)) (.fork (leaf 0x19e2bc4888f) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xfa1b43282d) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x2023e47a8b9)) (.fork (leaf 0x16a2a4528a3) (leaf 0x1566a5290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1e62ec5b8b3)) (.fork (leaf 0x1b21e42c857) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x14622c41803) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1a232463889)) (.fork (leaf 0x1d21e434867) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1e638c698b3)) (.fork (leaf 0x17e27c4d81f) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1762cc5583b)) (.fork (leaf 0xd619431823) (leaf 0x11e88c))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1d239464869)) (.fork (leaf 0x1aa2d44a815) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1c2344678c9)) (.fork (leaf 0xea1cc32855) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1762b45588b) (leaf 0x168eca29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(pinD h 59 1 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨(up h 43 [44, 47, 107] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 89 [91, 93, 121] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1528f4)) (leaf 0x17e2c45788f)) (.fork (leaf 0x3503a05c0b015429044) (leaf 0x15a29416825))) (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x1ea35469855)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x102dfe260)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1822fc5b8af)) (.fork (leaf 0xea1b432845) (leaf 0xcd593242))) (.fork (.fork (leaf 0x9611421803) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1b22844c889) (leaf 0x136e6627e))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1ee2fc5b837)) (.fork (leaf 0xc21742d84d) (leaf 0x1da3ac668cb))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1ba3546685d)) (.fork (leaf 0x19a2744680d) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1da3346288d)) (.fork (leaf 0xfa1b435865) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1822844e899) (leaf 0x14785e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10410f) (leaf 0x63e)) (leaf 0x16e2d459893)) (.fork (leaf 0xb215c2a819) (leaf 0x20238440861))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1be35c63857)) (.fork (leaf 0x1021fc2f83f) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1ae33c648c7)) (.fork (leaf 0xd219c32849) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1f63d4798b3)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x142e7e284))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x17e2f45d83b)) (.fork (leaf 0x10218428821) (leaf 0x11d80a))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1ea394628a5)) (.fork (leaf 0x16a2744a893) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1e61dc3a873) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xb615429843) (leaf 0x5b036)) (.fork (leaf 0x1d22e454889) (leaf 0x14c8e8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(pinD h 57 1 (by decide))⟩,(up h 87 [88, 95, 71] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩⟩,⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 50 [54, 58, 34] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 91 [95, 123, 27] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 6 0 1 (by decide)),(finish h)⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 121 [122, 125, 89] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 93 [94, 95, 29] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x15687c)) (leaf 0x1822c4578ad)) (.fork (leaf 0xbe15c23817) (leaf 0xba15426845))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xf61cc3583b) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xd219c23827) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1e23bc678af)) (.fork (leaf 0x13a26c4a81d) (leaf 0x13be70280))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1722dc5a839)) (.fork (leaf 0xc217c2b84f) (leaf 0xb5563234))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x2023846c8a1)) (.fork (leaf 0x14224447889) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1be3446784f)) (.fork (leaf 0xde1ac3382f) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1f63cc758bb)) (.fork (leaf 0x15e2a4538a3) (leaf 0x15aeae292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1ea2f45c8b5)) (.fork (leaf 0xbe1742d84b) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1c23646a899)) (.fork (leaf 0x15226444809) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x19e334658c3)) (.fork (leaf 0x1d61bc3686b) (leaf 0x12789e))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1822f45d89d)) (.fork (leaf 0xea1b432863) (leaf 0x11f88e))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1f63b4758ab)) (.fork (leaf 0x16e27c4b893) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1e234466891)) (.fork (leaf 0xea1942a835) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x19222424809)) (.fork (leaf 0x1d62bc5582b) (leaf 0x16ced229c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨(up h 43 [47, 35, 11] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 90 [92, 94, 122] (by decide))⟩,⟨(up h 45 [46, 47, 37] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 117 [118, 125, 85] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1508f0)) (leaf 0x1da2c45682d)) (.fork (leaf 0x1aa1d42e855) (leaf 0xba1540e815))) (.fork (.fork (leaf 0x820c417811) (leaf 0x1e635469893)) (.fork (leaf 0xfe1dc39867) (leaf 0xff5f73ec)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1fa2f45d89d)) (.fork (leaf 0xca18c22825) (leaf 0xc8589310))) (.fork (.fork (leaf 0x10b13f) (leaf 0x1f63ac7186b)) (.fork (leaf 0x114197) (leaf 0x13365f27c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0xf617c2d84b) (leaf 0x1de3ac578ab))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1b23544c859)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1d633c658c3)) (.fork (leaf 0x1d61bc3584b) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1c22844f89d) (leaf 0x14ce9228a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x18bf102ae)) (leaf 0x1622bc54831)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x1ae31c2b847))) (.fork (.fork (leaf 0x16a0e41a833) (leaf 0x1b235c63897)) (.fork (leaf 0x102a03) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ca324628c3)) (.fork (leaf 0xde19c23827) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x114a27)) (.fork (leaf 0x1422744681d) (leaf 0x13ee76282))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1f22e45b899)) (.fork (leaf 0xfe17c2d84f) (leaf 0xb8569236))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1e6394718a3)) (.fork (leaf 0x1a228448889) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1de33c6584f)) (.fork (leaf 0x1de1bc3382f) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xc214427849) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x1131a7) (leaf 0x15e6b5568)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(pinD h 55 1 (by decide))⟩,(up h 86 [88, 118, 22] (by decide))⟩,⟨(up h 42 [46, 58, 106] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(inc h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 45 [47, 37, 61] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(inc h 62 6 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [35, 43, 99, 107] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 90] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(bitC h 18 1 3 (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x17e6f52a6)) (leaf 0x17e2bc4782f)) (.fork (leaf 0xee17c2c857) (leaf 0x7e0ec1782b))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1ea3746a855)) (.fork (leaf 0x1021e42c839) (leaf 0x131832)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x122894))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1762744d893) (leaf 0x13866927e))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0xba16c2681d) (leaf 0x1f63cc758e3))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1be35c6789f)) (.fork (leaf 0x15e27c4888f) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xe21b43282d) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x2023e47b8d9)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x148860)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1762dc598a3)) (.fork (leaf 0x1b21642b849) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x2022043c871) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1181c7)) (.fork (leaf 0xf21a433849) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1f63cc698b3)) (.fork (leaf 0x1be27c4d897) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x17e2ec4d83b)) (.fork (leaf 0xe61ac32863) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1aa2d44e895) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1a233c66891)) (.fork (leaf 0xf21d439865) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x640a813024043084)) (.fork (leaf 0x1762b4558a3) (leaf 0x14d86a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(inc h 58 7 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩,⟨(up h 43 [44, 47, 59] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 89 [91, 93, 81] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(bitC h 34 1 5 (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1776e75cc)) (leaf 0x1622bc5388f)) (.fork (leaf 0x3503a05c0b015429014) (leaf 0x14227c1081f))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1ba35469855)) (.fork (leaf 0xee19c2b837) (leaf 0x1025fd260)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xd219422825) (leaf 0x121812))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1b22644a889) (leaf 0x13f84e))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1ee2fc5b8a7)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x19a2b44888d) (leaf 0x117e2844e)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1da3446688d)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1822844f821) (leaf 0x15069928c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e03c04007806) (leaf 0x2bd)) (leaf 0x1762dc5a8b3)) (.fork (leaf 0xb215c2a849) (leaf 0xf61cc2d853))) (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x1ae34c63857)) (.fork (leaf 0x1021fc3b83f) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1aa33462845)) (.fork (leaf 0xe21a433865) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1f63d4798e3)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x14267d284))))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1722d44c839)) (.fork (leaf 0x1021842e859) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1021c434831) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x4e01c)) (.fork (leaf 0x1722c454889) (leaf 0x1626bd578)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(prev h 56 7 (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩,⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 91 [95, 83, 123] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 7 [8, 3, 15, 23, 39, 71] (by decide)),(start h 6 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 90] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1857032aa)) (leaf 0x3b85f0b015e2a85308e)) (.fork (leaf 0x1ae1dc2b853) (leaf 0x1722dc1c837))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x10760740c)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x2023045e8b1)) (.fork (leaf 0xde1a433847) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1422744d81d) (leaf 0x13b66f280))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1722dc5a899)) (.fork (leaf 0xc217c2d84f) (leaf 0xb4561234))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x2023846f8d9)) (.fork (leaf 0x19e2bc4780f) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x1a233c6384f)) (.fork (leaf 0xfe1bc35867) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x159eac292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1171b3)) (.fork (leaf 0x2b03603c0600b215024018) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1f23646b899)) (.fork (leaf 0x15224444809) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1d236464889)) (.fork (leaf 0x1d21a432849) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x148e8a512))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xe619c31843) (leaf 0xc4d82302))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1da3ac7186b)) (.fork (leaf 0x1ae27c4c897) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1a233464851)) (.fork (leaf 0xfa1d432835) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x1322240c809)) (.fork (leaf 0x1d62ec578ab) (leaf 0x16bed029c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(inc h 60 7 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩,⟨(up h 43 [41, 59, 107] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(prev h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(bitC h 24 1 5 (by decide))⟩,⟨(low h 44 [42, 48, 36, 60, 12, 108] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x151872)) (leaf 0x3b05e0b015a2a85208c)) (.fork (leaf 0x1aa1d42a815) (leaf 0xbe15c0f817))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1e635c69853)) (.fork (leaf 0xee1cc2b837) (leaf 0x1005f93f0)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x17a2d45689d)) (.fork (leaf 0xda1a432845) (leaf 0xca58d240))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1f63ac6586b)) (.fork (leaf 0x1722644b889) (leaf 0x13466127c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1722dc53837)) (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x1f63cc5d8b3))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1181d9)) (.fork (leaf 0x19a2744688b) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1da344668c5)) (.fork (leaf 0x1d61ac3182b) (leaf 0x1288a0))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x14227c4c821) (leaf 0x14685c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x2b5)) (leaf 0x1622bc48831)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0x1a233c2884f))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1b235c4b857)) (.fork (leaf 0x1021f43685d) (leaf 0x1338b6)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1aa334648c5)) (.fork (leaf 0x398370680ce18823026) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x2023c4748d1)) (.fork (leaf 0x13a2544681d) (leaf 0x1428d4))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1822e45a899)) (.fork (leaf 0xbe15c2781f) (leaf 0xba56d236))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1da39471865)) (.fork (leaf 0x16625449883) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1de37c6784f)) (.fork (leaf 0x10c16f) (leaf 0x12c828))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x5)) (.fork (leaf 0x1722a453889) (leaf 0x1616bb296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(pinD h 56 0 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨(up h 42 [58, 10, 106] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(prev h 22 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 91 [92, 83, 27] (by decide))⟩,⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(bitC h 43 1 5 (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(start h 2 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x181efc2a8)) (leaf 0x3b85f0b015e2a84702e)) (.fork (leaf 0xee1642b817) (leaf 0x720dc1a833))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1ea3544a855)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x105e04406)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xd259d338))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1da3ac668ad)) (.fork (leaf 0x3343685d09c1362484501a) (leaf 0x13a66d280))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0xba1542681d) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x3bc3f8700df1b43584f05e)) (.fork (leaf 0x19e27c4788b) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xe21bc35867) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x2023e4748b9)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1576a7290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1e62dc59893)) (.fork (leaf 0xc21642a849) (leaf 0x17e2bc4f88f))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1b235c6a899)) (.fork (leaf 0x14624c41803) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0x1a232462889)) (.fork (leaf 0x1d21a433829) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x17e27c4b81f) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1f62ec5983b)) (.fork (leaf 0xe619431823) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x3d03c0748e61c832054068)) (.fork (leaf 0x10e195) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1c234467891)) (.fork (leaf 0xea1cc2a835) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0x12620c09803)) (.fork (leaf 0x1d62b45588b) (leaf 0x1696cb29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(inc h 59 7 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨(up h 43 [44, 59, 11] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(low h 77 [78, 73, 69, 93, 109, 13] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(low h 111 [112, 109, 107, 127, 79, 47] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 89 [91, 73, 121] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 93 [89, 125, 29] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(low h 116 [115, 114, 120, 100, 84, 52] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x17aeee2a4)) (leaf 0x15e2ac5382f)) (.fork (leaf 0xb215c29847) (leaf 0x7e0dc17827))) (.fork (.fork (leaf 0x104131) (leaf 0x1ea3646a8c5)) (.fork (leaf 0x1021e43b869) (leaf 0x1035ff260)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1822fc5789f)) (.fork (leaf 0xda19422825) (leaf 0xce595242))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x13766727e))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x16e29c4b837)) (.fork (leaf 0xba16c2a84d) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1ba3344e85d)) (.fork (leaf 0x10f18d) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1da3746684d)) (.fork (leaf 0xda1ac3282d) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x3ec3f87c0f71cc3585b076)) (.fork (leaf 0x14227448821) (leaf 0x152e9e28e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10f) (leaf 0x1762d459893)) (.fork (leaf 0xc21642b849) (leaf 0xde1ac33863))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1be35c4b857)) (.fork (leaf 0x2022043f879) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x38c3986b0c818e30843046)) (.fork (leaf 0x1d21a433865) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1f63dc798e3)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x1438d6))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x17a2ec5983b)) (.fork (leaf 0xd619c32863) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1ea39452865)) (.fork (leaf 0x1aa2d44a893) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1e61d439863) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xb615429813) (leaf 0x6d05a)) (.fork (leaf 0x15e2b4558a3) (leaf 0x1656c3298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(inc h 57 7 (by decide))⟩,(up h 87 [85, 83, 23] (by decide))⟩,⟨(up h 43 [44, 41, 35] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩⟩,⟨⟨(bitC h 23 0 1 (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 91 [83, 75, 27] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 5 (by decide)),(up h 89 [90, 93, 73] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(low h 99 [100, 97, 107, 115, 67, 35] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 93 [94, 89, 29] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(filled h 44 (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1887092ac)) (leaf 0x1e22c4578ad)) (.fork (leaf 0xee17c2b817) (leaf 0xea1942a845))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1b235c69897)) (.fork (leaf 0xf61ac2d83b) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1a631c61883)) (.fork (leaf 0xde19c31847) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x141852))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1822e45b899)) (.fork (leaf 0xc217c2781f) (leaf 0xb6565234))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0x1e63ac728e3)) (.fork (leaf 0x1a224447889) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1de3446784f)) (.fork (leaf 0xfe1bc3384f) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x10ea1b)) (.fork (leaf 0x16e2bc548a7) (leaf 0x14a8e4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1ea2e45a8a5)) (.fork (leaf 0xba16c2984b) (leaf 0x17e2ec4f89b))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1922a444809) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x19e3346588b)) (.fork (leaf 0x1d61b43584b) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x10314b) (leaf 0x1f23d4798b5)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x1ca1b432863) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1da3ac5586b)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ae354698c3)) (.fork (leaf 0x1ea1d432835) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0x13a2340e80d)) (.fork (leaf 0x1d62ec5588b) (leaf 0x16f6d729e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(inc h 61 6 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨(up h 43 [47, 59, 11] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 92 [91, 96, 76] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 90 [92, 82, 122] (by decide))⟩,⟨(up h 45 [46, 41, 37] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(bitC h 36 0 1 (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x7ba18dca0d06350cce5db8bca86432e645f542d990de21b40f7428182da0a0416c431f98aa1232183c30717bd0c763f28b1e8637282c0f7431997b622bc64688a6862b20ac641882c8627122c5ef431193c627945f5430f891e2f7a16cc2d917b50c365c98b9717d50c2e2948c3f0a550c264ea8c9913a50c1e54c8a9f17ba0c161e98492857f0afc5ee43038a9e31142a84301965e1f9417fcb4105e725f458b42eb85ea0b8216cc86b05a50b5e4bd894913490b561b3836103d901e6292852d00f2156c0f842d397b62e6c45242d1840a218c3d787a6859f218c5c48b708597116c22b81f085932f5c04880e2858f279c4f081f2858b13842f242c38eb62f5a157ca6b055d0b061f583ed03d90afe0ee8a37055f29bc0f942ad8ebe2f5a155c60b0c1a22aa154c109021607c2153c9ff140607ba14acbdb052a308c14841dd97ba28cc0ee8a36848b2f7c1b58244854b412c82d423d847a3b12151c23d1d850a3611e8ec0851308f475f42238446376a143c2231bb10a161118dd68507088c6ea427f8446374a117c22f1b9909f61178dca84f708bc6e44279845e371a13bc22f1b8908c61188dae84eb08c46d64271846236aa136c2311b5109ae1188da684cf002c6cf42398472353212dc2391a95096611c8d4884a308e46a34127824e34b2119c2331a39093e1198d1a846b08d46874229846a3432112ccff044a08a4678424d844a33b2125cbd10d3905be5e9816e849302ac26780fc848f28245ef84c50915091624f848c848720d4639883284830f9c0f6423f8f221e4c5f5406f80de07b211eceb900023aea015c0fd0056040211dcac9159607ba11bcd251a4e025e374809717b908c66d182051b4908be6e08dc302db1f0c0b68bda845736c460d8db2844f37740cd8dde8447373c1048dd08443363c6c68d63182a3592005cd51001608b411c8d89044234f46a68d5d001608e40938d890442362c6b88d731ac635946ac8d4b047634ea110cd7b1a66304469a400b847a08fc11c8d4f045a350411b8d310466348c1188223044e08ac11782210016416482b8cb28017002c66042218442333a117c22f19b108ae1158ce6844f089c67b42238446341a118c2311a2908fe6a88d60847b08e411681271aea35dc6b18d651aa235746a68d3f047734b46928c091a4d08961128cdb03ea3372112c22519bd08e66a182071a8908b609382371a5d049e11c823b045a08a41128d011a0633ec6778cf119d6337c0938cdc847708d468842398466347a11bc237046a08c468942378466348211acd090006342a119cd1704063462118c223045a3412111c227044633d2113c22b044e3392115c22f0456335a117c22f0462415c82a8cb08463002c65f422f84423332116c223045233ca111c2270446338a113c22b044e3352115c22b045a41548298cae845b002c65e422b8442332a114c223044a3382111c2270446334a113c2270452414c8288cac8453002c65d422784423322112c22319a20894113904f209a32a2113c00b196d08961108cc48447088c1129051209e32aa112c00b1971088e663822197a6330a005cbcf196900260048c670015087e0048c65001508760048c630015086e0048c61001508360048c5b0015001e0048c39001500160028bfb000d08260028bf9000d081e0028bf7000d000e0028bf5000d00060008bf3000508160008bf10005080e0008bef000507d60008bed000507ce5ea8bd117cd07c65e98bcf17c907be5e88bd517c507b65e78bd317c107ae5e4800a83d32adc00541e392e6001a0eec971000d07564b78006837f25b400341b992d6001a0dbc969000d06d649e8002834f24dc00541878fae001a0c2c7d3000d060e3e7800683031f34003417f8e3a001a0bec71b000d05ee38c800682f31c5c00341778e2a001a0bac713000d05ce388800682cb1c3c003415f8e1a001a0a1c70b000d05063698002827f1b24003413d8d8e001a09dc6c5000d04e63618006826f1b0400341358d7e001a099c6bb000d04c635c8006825f1a14001412d8d06000a093c68100050486003867f0009047e003867d00090466003867b0009045600386790009044e0038677000903ee0038675000903e60018673000103d60018671000103ce001866f000103ae001866d000103a6001866b0001037600186690001036e32c800881b3195c00440d18c9a0022066c6230011032e2e980088193135c00440c786ba0012062c35b0009030e1ac800481830d5c00240bf86aa001205ec353000902ee1a8800481730c8400040b7863e000205ac31d000102ce18d800081630c3c00440af861a002204dc30b001102560c1800480f70604002407982fe001203bc17b000901d60bb800480e305d4002406f82820002036c13b000101ae09b800080d303240024067818e0012032c0c50009018e061800480c30304002405f817e001202ec0bd0009016e05d800480b302e40024057816e0012026c06f0009011e0368004808301a4002403b80ce001201cc065000900ae0318004805300ac0004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x179e0ab8262898f3dbc7b8842f098d178e0cc82da89ff128c5ee8b8509fd17865ee86e314f628da2efc2030db21b5a2eecbdf07d2131424d45db8406021403e45d997be127c25245d7965e0bca0a2c20509ca05340a2443f840610fa2eac203015201f22e9c20300f90f5e2ae83d68ba308140cf816702890cce00483328b9f080c1b04461889a311422743d98406029c1ec846088970164033844a8b971144607844a8b8b2f5c3ac8c770559031616d8c2705bd02f605e80c50a5116f6499800916862aac5e5438f871e040a2d8c8ad17b516a64548bda8b4b22ac5ed45a1914e2f6a2c9c0071275104e2098bdc8b2300044a2458f800a25e22c6c21f0ca1038e0718bd68927124c5ef449189222f7a2c5c75717ad16163aa8bd68aeb28e45ee4573946a2f720b7c16d02dd0c8e00083228ae328dc5ee456f80061b2a2b6c205028910462088bdc882b10545ee4417882e2f7220dc41b17b9137610684dc8ad7080c03e40e581ca2f5a06fc0df17ad03860708bd68acf07d40164073800601ca2b2c2050f4d0a3e1478bda85230a445ed4317800e0c5a149c29317b5158610f8bc48abf080c36b454780121972138c5610ace2fa212ccbdb116a0c6211ac27104b2365c6c78d8d0a8e09646cb82211b1a363c6cc87891af635fc6b48d510469151e5eb811084b309642a3855f04b2354411a8d6b1aa609442348237049e08a4241824d19d22ffc675455f84b235946b48d510469151e6b18d691aa208d22a2c2ef05c5150e30b816b045d14ee255830e8a4338444208e128a3b13ac0f645198012197228ac1f512fe1ac4343451397ae043c070451194f62a0c5f5450f9636326c5894483890633f21a8c351203d14361a8901c84b309646c24237846e34a2234c4691a6d142e0ca819d04810dbe1b5836f16822c4a284cbdd12aa2a6c519450784c2307413245038b7e16cc5f444ff97ba12ac4aa8a3a878b3cac1e28f2c89fb080c1ef846089f3081c3728a870e3d13de73188bb1cc913be7b78a711ee113b601581f089b7213c10b81f3000a07c226cce9f05f63a7226bce711ce6398c7328e57186e393a266cf2b13d23cb2263ca7d17d512fe05680a9097b22945ed448b89162f7a160c2c10bc912ee5948440896f1b9454d845d858e11740f944b182d224845ed44ad97062dfc5f544a587a6124224dc4911892122a24acb4108162c4a247ca6d14d22faa246c32b0ab614a2244cbdb0156121e30b828a890b2dd45008bdc884f2f6c38082d284cf066416d42318ffa1ffc0f7422f8b86109a116c1f50d0d08ae3fc87f303dd088e4be8b271359049e07f8c0f0209002e1158485044608bc1198dbf0462002c6a881271ab2099c1108d6c8017099c110822d1ae2361c0058da0890b089c6f4422b9bf637e4242822b1bd512161198dbb04fa0a1c13ac2271bcd08ce13a848504b2361c119822d1ae512166ce82591b0635ec6cd8d8f182e363212cc2331ade354411ac2251aa908ce11281271ab5089612c8485090e08cc11a84830449121e11b8d2a890b11a469c448399f21adc67d44819d56001c756447d9dce0014774447b9dea260477b44759f3a134c7cd44739fe62cc47fa425ba076087c81e4239a0860024822422d824e357c11c8469045a34f2093c25b08e608dc093447388d234ea11bcd25046e2f5c0498d2688e33b6c1a68ed885170a2c5ed446f89be01e2235ce63057a3992234cd33015a34d2232cd8d1b1e1e7c3ce81f288c73c9479b8f391e563cb478f8c4f1e2d1186044807c88bb253c4d64459952e2a445f54455916e22d4163444580020da4193832288832c6c64e8b14887f281c36e86d6887b1c8439181ee887725f421ccb27163110de4178181027e07ca219cbdd0866327c51c443394622f72218c21917d106064158181105d0fe65ed83f9014607c2217cf6f1ee20e7c5428bdc885b085c0e0442b96de327c5bb424187c60902214cb15190e2c7205dc44701761132213c34b0a9110965608ac303dd108e3c181f288432f7c264848e883f2f7c247441d8eba2f5a20cc15103f20722207c1690515102e4c3898903dd101e271852707ff156c2ae81f087fb28cc5ee43fb8bd6139c2f243f985160a4403a83f1853a07c21f7c09101bd0fb65408a8703e50fae4248bea87af054c18543d58aba054c29443d18aba054c29543cf8682156c1e6c553184215321e5c34108ce11221e4c7a10f462faa1e1c07103e10d4680c901b06a22e2c5ee43c1a0421864811417b97ae05ec18c814302be1d521dfce171c590ef673182a11cc90ebe37a88aa8757253c0f943a994762f72190cb95064105ee5eb817b02ee1d521d3c5f304c50e9618889a68437401410d900682eb050c0ba877e87470bbc082439f9ede11747b8439b83e60e5e4a78a3a872724a449680fe87232e545cc8310871f303407f438d97be123c629848a87173d247ad43898fca2d044be8356870f3e9c1068fa8870b2d0458f4365a04a0d921c1c2f501fd0dfe5ef83e509150d9e4578bda86930d248174365869240b21aec35d17b90d8639086d686bf12345ef435d882e30fc20c435b96822c5a1acc83b10650d5e58c8ca7162d0d5641d883f17d50d4e7ec855f1fb50d4680c85fd20350d3e4d28c9913450d26814821d20550cf6597897d0fda2c5a19bc98b1326275a19ac87310e2)) (q (ReplayFast.packedGroup 6 0x1b0a3a3c37706e607b23a2c9d7192e27623a1c6a913ad1d060c582dc87132cbc1c4473f9c22211c709415b8c1a391411e8e5b0c3a39c43128e85071609b431482830c5e3c3c3188f2302b61c167e683530c663f447ef87048e7b3b1c1988ec88e730ca40f647379f1e12cc7c847359d8e255c76447338e662c5a381c5590e051cce5af8b188e632d5c58c472f96ea329c5b94437916610da390c94f135a078c1d4471d83e611744a7871b98da26aa0f5c8b703e622e422a84a309661c740df81eb13b90e5e056871b089a07cc54083968e3f06fc0f986e50ae22a1c1a68450837f253c0df83a88e371c6c5ee471d97ba22dc45981f308ba253c5958b23075229e45f5471b8dca05cc2b84719806e07c238bc2a9020d1c562b281ee8e270d1c1e642f785ee17042a3471183de1eac2b2470f85ea03f221bc8b917d504fe7b38f78826b04fc09a883480ff01fc2b5415b9e6e3f147a38fbb1eae0a247b38f791f0d04566d9815b1b6103ee08a80fb026a10da386c0530cd51c2e0658be88e130b1c0f9895b13b91c1e251835e8e0b120c23a834909b209d41b282868e07155c5f446f187660edc24546ef916e07ca376c2f717d11bae5ef849118960d7a374c7df0fc607ba36bce411cad1b363668c970da51b5634b86d08da71aac5a089d88da32cbc367c9a7192226a2366c6ab1682275a111c2c703e6254411146cb916e1be42d246c98db6157a363c68b04591b165ed87bf116a16c2361c9a5027226b21cdcbdd057e0abc372839a8d830abc0f9894f0ae91afe37e855e8d7b2f5c54c869917ae1b9c487858a8d771fec16d46b992061a0a35ac2ef01f91a9e0f7867b04591a76304861916dd1a4e2a4844702da02b418c4687869a2984223468591fa1a0e3f088f68d03071460c81ca8cff06ac0d682408cfb1a3c116467b8fea1fc40f74679832a07b22c9c2ed05c506e64e989d7037210da0bec17d02fe164a33bc691045919d627284e303d919ce01883ee8ba70f9c2e946718fee2d0458940a397b60a74051828e8cdf252c2c8466d91fa14763f688f6812f025c5eb44e989d214721f7c3ef17ad19ae018818d0acd19a61a383228ccf054c0e4466597ae021406f46638b5a055c330c1c1184a070a32fc1f903fa07c232ec0910825196e26284968cb31fb459784408caf17ac2f2465585da062c17145d3815202142e944bb8fda12ea329cb85157e2dc2328c72b0abd12ce2598a9b17b9193e1bc837b03d919365628ac703dd192e562864992ba1642323cf791ef60e7c7b18f4d1ea519165eb80e5180e0382321cf511ec919067a88f608c7f3cbc7a1463d9e0e3c6a13ccf071e41093e12782788c7739a473e46399cd23a0a2fac2d51ca5136e71e8e5289ab38f472c427f84fe38b2240cdef1c0d089e1138e0088fb37bc700447b88e6120473f447388e211f4735447185aa11ec72a42d585aa11cc71f42d584fe11c4717427f84ee09fc70c4277844e09dc701422784d6089c6f8402d801e00340fa805105aa00b223cc4d3155d01f6101808700f911a6423820f09b50d8650686db0406219437e8360850302b417d8280843f244410f8a97166a2e3c5e2438197822ac21a8c4d508f10a9626a8380844b08942fa4237844a35fc11b84691b2909ae112826b054a360210dc21b06a1120e24183508c6f3f547f246359fae3f8a319cfd51fc518c67de8fc88c5f3e2c146462d9ed63dfa315cf6d1ef918a67b58f7c8c4f3d247ae46259e4e3cea311cf291e7518867938f3c8c3f3ca479e461d850a3c4a11ece8904791856745823c8c27398473a460d9cbe39d2302ce611ced180671a8e488bfb38dc725400b801638922fcc00b1c4517d66bf826a844b17d41128d568beb354c6b54239a06608e2143d031047109f6819903684eb40c481b42338466382a126c2331c11002e119800b1c1d08d61268df2846717d413a828704fa08d41198dbc8beb09346fb450d849a37d211cd03504710d26813834886a340541a844d9a022143210dcff10435120e7f7821a85473fb415144759fd60a8a146cf9905190a267cb8288870f3e541c384751f410e1e1c38fac850b3b5c14242839daa0a0a13dced104f509e67668278847b3a6c11e426d9d3209b2128ce9504a1093e748824e8903399c23ece5108f738ec239ce2b08e3385413fcdff04ef089c6f6426b9b2608da113c469044e09fc13b8db51b2209aa113c2271bc111a66be82a59aa6359a114cceb0451096e674822884730a9411c825b208108e611c9048854b0a94234825b207d11a611c90468437086c80184731ff5086e10d900c85470a8c80084731ff10a8e10d900a851b0a3423a8fa4851b0e1c7d84289851211d47d14289870e3eba142c285051211c4772428988fa3bca142c47b1e010a0e141828508e23b8a142c47d1de10a0e23d8efe84f709ec14184711dc10a0e23e8eee84f711ec77e427984f209ec2388ede84f711f4776427988f63bea11ec23d04f21364754427989023ada136c2a304da1364753426d89023ad2128c28d04a21364752425189023aca127c289049e1364751424f89023ac2126c24d050a08d46dc827a849b089c6f24237846e0a0c13c826d1b6d08de1138de2845309442348237049e08a412684828be300fc5eb43eb94da29a41f582ae890b17b42ff85fb090917a610180a500f9) (q (ReplayFast.packedGroup 6 0xd5a411cbdd03de20344a483fc8e471c8c3fc867c904306ac0d681ec903f1fec24a481d877a39c240dc4c1062520660cc81c2902f24943fb88f6902b15cc6488570901b281450381ee901702fc0f84663807a198a1aecbdd07a60b2c1ae48039cc60aec73247ff86d20db40f6441197ba02442fd84108ffb21ac5cd8b6e8d3b1a7430b87f190d62f6a3f7cb4101f61b4a252cbdf094612923f5c19305b51fa65dd86708fcf2f74251835c8937126c5ef47899b1e1e246c647df85de0b7a3eec09101260ff23edc08b053a09923ecc1570fb11cc62fd87308fb300f42d681cc878b0f143ebcf1f1e063c2a182cbdf09460c123eac5a1191212f23e9c97b12fe07ba3e8ca9917ae2f7c62a853a8f9f25f458c47cd97be0dac3e5c4a7063f0c7c18747c9964e2c722fcc4d30719002e37885f90016109c6fe400b849a002a39ecfb3159a3ed2378cdb102b236ca12dcb411ff908a611486f117ae1a6c12d47358e6a1cf45ee47379f223e3c39b87c7953e2f5a360c6c117b91f1617a87408f8715242a680db0e051e860cb87a08b7306642dc85968f7314846f547b78062167c3d8c15703851ebe3df884710651eae0cb879a8b8f171c2dd8b168ccf07e433347a993b2060416347a78b8e16ec58e44578682115c2e547a59b1e04446c647a38946125a390c72117b91b2e3658bda8f4301443cdc0310acd1c1e3838bde8f332e6c397479797361864228479597ba255c37383fc8f2731dc1d44045805e01142b347918b76165a058cb2701611e3e4d589ad0d362cc40e145cf8df6173a3c6cb2f06391e2e0d2878785ea0b723c2cb31134d0d1619483448efb2d0435989d283ab269c0ea89a48ef71a6c0cb856682df07bc11587bb02dd0d161a283228ef300d42b34777827a04e42c24183830620b23bac3ff060501fe04e807e8ee71e343c58bea8ee32f7c1ba876d8982122a04ac09503e11dae41c87bf04851c76163871c8ecf05b4121471b8e3626b23acc60b0bc901f6052807c8b3316645f44333972e0cca3a4c83903e51cce1a98fde80d72f7c035849109891cc604887668e3f3f3c7ee471182c2157418143af9cc62314732431982da0c6211bcf531ec63dd2112cbdb058e11541d74221844a088411b46f184b600fc11446939e163c7a343c18b03d5140e5888b0b16e111de071803b01bd109e70882011c25088e7b7846d1ee107ae0f8865f006e1a020dfc6170696111c62c845282e307d40f6416f84761c4208ac54d18861542035c06b05be0bba039c1ed01661492036c0ab01f901ae5ef81150446031416d82df0d76130418984a317ba2e245c285ff00d6026c26084a7096607ac254849d069606fc2ad85590aba1c0c308849d0952026c2818bdb09462f740398549088e1144349806d02de016c46488c502e106fe1ba85ff01622d040df43a1919207ca0f5c00302ae097c0f580d781160ffa058cb310ead01ae2838263010a01ac3a340738952127423b85bf07620e84213854d0ab6157438180b1015e17f40f8809b00e6035c28345fd81160ac4283442797b62e6c0b68427015a12f2213c16d00da109c3a38103019e15aa23bc5530ea10f06708884f1c250d4630c86090e5d05c60b881f306a22a0423b43979c7239021c0cbdb0f7e20cc0c3836684b309645ed4223822a2f7c254849d0de20b7c111834b0c32154c3a842238e5e182434f4115822a2f7c2518bdd171217fc5c282db0ff62d0426283130b2a00a40ab819304be02140f680b30a4a2cc40df41eb8a56149c5988748837f1cc458b415b97b61efc2d88187106504565a08bdb17be04540ab86870e5e182434f41158ed62f7c06282db0ff637f41c082231f7e0b7c2518bdd07da3a347fe84a7099a3c5c7268bdb0e6a12cc39b8f4d1e063ecc7148f811e8239e45cd8b991ebe0f0430c84c5062616547f383890e6637ac08a8157046a0934702800b1c4238cc2fe815b17be088c59884a70712128c2598bdb1736131430c8b9917ba12a424e81eb072e0d9c38f81bf0dca0ff44ab85290ea1056e71c8e451cb6181411e861d0c4a0e2c314862f0c621a7c807815b0e0a06fc7e2875f1f7639c41448e851f0e09b47bc82831ece3c3c3ac476b8e5e182434f468789462f7425389e70daa12cc0018b9b0c321a1c3a082f48d0f1aac36984c5069a1a1c228805d07fe15340b6882d105604dc42787fb134e2cc40e4476782ae097a3accf571e463cdc7a3469f8bda179223cc9e70da90e065a08bdf17b612a424e80c505b60b7c3fd87bf1066061c2d883670bc6055c0cb8193015a1ccc2ed8b27166213143a881ed062602cc294424b85ea0b720f4c75906cd06fe5ef84a70966128c5ee82c703e6253c0df81dd075226ac4ec874f03d200fc35986b1049611e41c0869e8ea72b243a9475f9cc62324732475b804e070a0adc75b17ba0fb47f38ffd17b60f0439a84cd1e9a3d7c7268f171e82223438f8e651c72056a3adc75b17ba0b1c0f981bf13b90fb67b783ed1ee11c7e30c8bdd0e3e27744e982c7103a1b94399875d931e0ff23adc17706321d660b981430ae105de0bf81770ae11d5e0ab852a8a1316940c184bc86672cf419944ff965e2c520bcc3a902f20ff2111c4a70966128c11184ff02f214223aac3470a9109663df82588ea725242c8475185d20be4381474d8c0615642a6474992ae) (ReplayFast.packedGroup 6 0x273612081ed0c9e19a24e5c49f07a6125a029c0530ef527165eb8a990d32162a4e1cb8914022dca387c0550e1d27060ab808904bd26fe39288ff11ed26f607c80f30d6625aa4ddc1550aba14aa26bc4ef1ebd0e5e73884d709ee0e5a4dcc86b17722e645ba45e58bda18241f285e4936b17ec12f49b396622b3c566852492631aac49849b197b60e0463d815a935f1acc492818093433cac4f88f2c91530ef4736483d8d5620f441742bf857e2f722a8c00503e50a4643088a88517022c073407597b60bbc148807505150a6e14d8262857f154415f499985de0a2a14cc29f05322fa204fc09f020926563fd82da85272f6c14d8163052521965918b39163d218e431886503dd1b3607d86cc932325945b7498d8bfe17ac5bb498b815613142234735929e29e42ba42338e6a08cc4bd8e04846708cc70f497b9c22384c6168dfc92f33d044b28f3e92ef1ca433e47158c9a1c524bac3dd0e0d25ce0cc8544882f17fc5c2841692e313d443d472d8122097a0e5c03f03950cee19d83228e571cac39681ee83ff07fc0fd8be88abf1b742af41a5834a0b8a015c4c5005525be11785c3069625b662e854a841f054410781c892d708ac415451d9776248c392851c92d31c9447b431d96820c724b3c09104bd25961f48bde92c7102c3464425901a10924b0c263181609924afce63056e3992309cb851125181630986051cc6399472d8e4f186e39321a1c011002e09041a184c1088d224e5b88c8d16f118c6395872d047517460a785d089db2f7c1f1881a851b090426280bb09d9010629481c9038601041ff427b851a18c2128c25104f509361268e1e8e6b08cc710428591263f1a141c2830e6a0a1478a48bf85063c4243ac2831e1d21261cf8bdd07da213442484c6884b03d421246f181f22b24378466f81ea19ba1edc72510e90d161b983db068919765ee85fb0cb9051e0a388be8ea7260c3a946bb8fee1aea4adc33115aa055c2ff85248c97282c325485f90be1b7c32842c997ae128c1644723930a1c8a3cdc04f0f35103e348840e902b20545ee495787ce1752199caa50665111627183e3068e1112240c473090124be4978bda8fab0bec17787d517b5254e59781d492a3255459389a4928f134c248494597122dd24a1cb9b16e913ce27984f503d925064308b70927f0c8c0f6493d8d2a26aa49dc92110d61ae2144cf8705110b3e56582ce92731acc41549378346014c2b341b9924206e249aca01171224ce42e87988f671f043d985648e471ab43914931907a20c2497c2ef05291a26344822c925b040460181028a1b1434318479b831a1e6a13bc27704fe0efc2138dfc820b04046028104912b3dd41c3c8951f0a0e1a1c1c055070524ae031806904c11d2641e8748923f248c47b486790d2219c0f741179b1e363408b491d88461dfa2c8cf2b13d23cb2212c425129a164248bcf2b189e3cb248ac6b313ad24464be8b3116392436088879d17ad242e5ed86f9119216a62d28c810b5124262ae8163022923ce17781008257064c0cb81ec824b1c0c092812b07fd030e06181f080c3097c030826291d72f6c72684f711d3395c736479397ae35943c943f185360fc246fc3dd0bde1792339cbd7094619cc5eb483990721efc4194371835a00341b880330fc511be2fd832d08dd09c6086810f04e20aa22ccc59b0b31135e73984d71c9a395a09ac9a703aa04d40f947e38ace07b2346c6b10fc61a3411648d7875e1d7c0f9440f8fc6145210acbdb0c2e103a108c211042a2fa246ac0a70ad51b8e4498fc48aa31b8c0f9441b8b7615421e1c1c910a60f0a20acbdd0836301c20a48d3865a07c2468c9230979233e025838e812f23fc373858a8127024c04b48cd8006119c0f848cb829e15b429c852a85272f6c1498c0d051d231e5978b1e91870bec4908bdb01560a2a0e3c0470076071a460c8fd038922fe0ae81950ad903fe07f805901f922f645c802b017607c245dc4cd1e650f865ef84a307c21baa0f1c9ad0d86078c0f948b982120284080405f81be017c07048b39c22384c107821703e122c626787818156111a211c781084501de0e18077038922be0b6854c915b04340878be8915705742b640c7818e07c2454c9250d09229e2ad88a58656148a451c06500be097244cc0350f2b065c0e1425384aa094c292479384d61e92208cbdd012210442fd8c5108251cde10481f28cdf1934337470597ba2e243ca46f186621f4c2c8462f97ba1e4c2b9425b84b61c12286c7370c5d0e1e39b838688e71bc4286424f8e6a093a13dc73504f508a6378822908e63a0a141c7350505187639a861c849b1bc412642358de208d2119c6f1046517d637882290be911c6378822908e1089e11486f1044d11ee378822908f51cf611486f108e639f213fc6f1045209fa13bc6f1045209da135c6f1045209aa110c6f10452088216ac6f104520b5472c460180161802241c25b0905086e12d821a8547096c151447584b611d2318c73d0c610a2639b8288851b1cdc7c6828c912b1cf47dc48938e7a3eea448c7270e5207ba446ca9d0ac122265eb849d01c50cc64ab833117b922165eb810b006e0392440c7270e5208ea43dc1690ad916062c08b3106ad21de0f68241068e111a43ac8ff102d21560f883ff065a149a429c1c30082072241dc19f034607b241ac5811662)))) (q (q (ReplayFast.packedGroup 6 0x2ae64d98b16956f0f9c0954ab5924a24e2559c3bf09b52ac65238e6d077e200c45947379ede3dc41118736955f131424d4737950e1cda556cf330c363d4a1cec5ad073a070a554ca69000a235a552ce111c2622cc54ec207108d291e7218e4d11d6395c5234a959d020942228c3bf1c86395a040c0810ad5031e228805d018d01d60558074853f17cc14f85e688f711ec1274579814e03f22bbc5770af207c2533c2c714cd23060ab804081af03845eb803701ae038a18fc31f17bd087647c890111822fac10e81fe8d5f0284496422d8e5607bc357822c95271fb44634a8f815603f237ec1ef0dfa217a2c6c4a90b192a062548be883d322dc0f4463f8c7a18fa537ca6f1029104625a841092832e244a0429197760a4253aca8118aa29d2546c14f0ad926664cc8bda951714e42444a8996fa1cba463c97d118d1476435851c950b1f042b2496381ba258a2afc8690abd29b66fe8a6c950721ac16d4a81953e0d7a2afc6ff0abd29b61138a6c94ef1ac41164a75953e0c3a324c94d0c9129ce269846088cf3dbc2338f7094e32c9c4be8b1e94db0efc3dc8276919b3dbc7b88223119a0fb22e7c6dd0b9d29ae23681f08d131a8c3444847908e213c0f94971829625c2534ce63056e3992352c6a50d1308c434481ee8267052c2b64131826610740988137105d04ce099813b105d299e367869508b901b6262806c90731ebc41c81c894c7055c46e40d581aa162416d4a599546275a0c3c3d30489060e0c3818294570904189481b92ca206a411c72310451dee54c8822808700bc021458b8ef6162a0eec5ff03b927760a68818939b276463889dc92f31ac4415485b8d2a07ca33ec6af0cf9136642d85ce827b04f4369437f8d6219f21b2c4d906c903562bd858302ae23742c380d5048e22045dd897916e20dfc5ef497991da035246ec5ff170a149206ac0d511fe2184531478d97be131420f40d581aa161c12344cb9c4e28aa13bce271aa209da12dc4cb04b518fe4bc863e8453354471382288c4f25e4313438b92f20e2a2facd511c4e17d2238cd511c4e11c2113cd51044d11ee6a88e2708f51cf66a88e270e7909fe6a88e2704fd08866a88220877f389c1df42d59c4e354416a46019c4e1802005ce27001638d4725434989960d221b2c4cb06c9186e4bc8f448a5f389c719438f9c4e38c209ac9791e8d03565ef80d5026a055c2bd85891206070c34d887311ba0e3c28a823a871f055c2c1857b10e621c44c18a670a4a17fc385886b17b616245dd8b790c36028a09ac1570af6162448181c30d362a6442981c91776160c2c38b45071e296455f8b0915ee2c2c38585290a4a14d402085390bfe081c0a28b750a2a08ec101843f01462734490889d006a1ebc09a409d813a02042b5438f94ca14bc03083fe814714a4051804081ab2f7c0ab85830af616245a28a6310e221ac4398bdb1306299c29485250fee035411d868f0a2903563fb85fb0bfe260c54c8bbb02ae1e340e1885301aa024c132829d07fd035634d89830b16208c06a867d0e46131435b838e94cf2eec5a28abf164e1fdc58f4a639776298a532c5ff0bda2dc2051c539014507ee0fd81c8870b1fdc5938bbb157e25f41c24a638fee23dc490897317b5298654c869b0b15297e16387448087010c2b34a5d89920c4a377c8b50ddd00b601a802c94b705342b6470b82ae17b4292437f898a0dfa066c5290e161494066852894b32b343c84a51877a3932523ce6f1c72136a522cb8501222f72159c2b317d1290e3598b41105d1a8635086c68c7318e41284a4182da20aa51dc03d147528f65988b149477053451cc5ad038526d60a789b481872c9c55f8b14809b019c02680c2946f055c4da47f18c2e1fc248bc9171e2d132e810861920450b0e1ff80ff0972132c38142ad858631ac1564a3597be13241c642b785760adc0f8481d97b6393c72d881c94672f7c253835e8f2703a43588792946314b460e8528945f011c0f84a1b9532286a33cc6e31fa106760ce86788c7718ec12749df8d62277a516c44f18261142515cd511166045c13b4a2785de0b7a257c1570fb50cbe257832e944b2f7c26484928f27102c3a2426b9aa209ac3c948a99c86395c454499981562662511c8751e451d5e2cf875694432f7c25184909307260c4c281ee8f1307b4054844684d709ac11087891af528762fd859f02ae2704274852a939713044e54a1b8d1e26aa50cc093012215ca208c49d061d0cbe5ee832f0821285e195848d183a14b24fdc0a113f51e5601887948e6f119c5408736807300dc01c81c0942b185c1a882d917b5283e0f8832d00f128265eb810b0c891e0630b878091630d2c30b88b08a8f18442a3445b88b6028423049fd84a239b474049fb88da11824fbc9f7088d27e61eb89f493ef314422445f193561e3c2f849db93b62dba4fac2cb08ae113405081f093e30bbc17048a582ae179c42981c900c201ec1ff88a503e127be0b4814484a33a34128424f9d1a093a136ce8d04d918567468614847b3a3411e49eb8bf6055c2918c5d0a4927965ee8b8907f9276e6458b78906f07b40a688368e6f1cdc0f848378cea0ffc18543398fee2494417432386720c8a3ddc04f0acd06163dd8565030a20da4eac037042e07124e8c0ab11e519165eb80370c890176228805d088d273e304861916ed) (q (ReplayFast.packedGroup 6 0x24fa4ffce110426384a2afc279099a2b4a127ce3908e218ec528824e88d71c9c2af42b39cc6399423582b293e337ac31d824f0ebe25ae56c8e10908f064c56e47358f8225aa352ce11108e384a313c72901ba1a92212c0eb01f2109228ec9030a3918565ee8a910e69174627285d086e30044007837085071854141423d847a0a0a30ec6150c390d2611e861c84fb0d2413e4275869209d209ac1350c4d278609a8f588a5f04d47ab424d849a14ba119c2330a5d09b6743826c871f38741c741e983d22f6a4e5c3631395218e5618bde82df218c0b748d191a22f7a39ec73d17bd10862108bde92eb25d45ef428f851e2f7a208c41117bd061e0c38bde8c9327fc324496381d2258a4d1ca6117ad1e4e06e87928bcb13842f246f181ea1bc2237c021003a11ba337c0eb0cdd1e4626f818f0b3e1e421bec98106f9136636d84d8855b0ab45eb434589c60d120a3c4f5028d1d4e502875284a30944523402d832e00b2468c3dd1441233e1188983162d1b1e08588ce8d471a8c363473d87ba128c37545e997b61c044684089811217a2040c099010106360c58592831306340c481ec849f1cf412745778aee3f6245dc92110ae23da454ce6d0c71094645d88a8827304e42e242298452094204bc09717ad0ec64d58c9b13450eb61d683b101f926f61df84d488430d8c21049938d5a20aa4c5cbb317022de2088c111024d24b64be8231045a265c2e3475d93261d7230dcf350c35244e154892c920f08ec22548fb959a138422548c1832628ea45dc3811cd90f2e1e58a6a8de71bcc5ef47c992fa01ac1ab82fb0f91208e3e18822911b2ecc59589131119217e0c583cf03d51f263fd82dc8f8724a44de4689898a03dc22345e187fe14b22dacd8f023a36322a0cabf0f9114b62968c190a4d14e637d885e8997253c4f089aa88db0ecc78b444b977625021c0c4f71c9d0bf609582da85cb131424942c381560bf407e4237846e0e1a147c4c5092108465578bde83af358c6f58ae7077e001426540a39176186a01dc0a3168a075c5dd82110a1e2b34596803b059a25f441a8a311515028e0eb8b2d00762f6c0ab8b45177608442878acd0c2e028c598897d162d08463fb81d683cf3c7c56941d780762f6c30b8b4503ae2f7c16d8193032e09040f3897d06ae20d45938a310cfa14dc29c82df05ca1f0c25a8a2d0193032424841e78326065c1208bdb0c2e2d142a0853112fa0d5c41a8b2702ae19d4147852283af00ec5ed87fb13e1035e17782e0807708445dd8b2d02ae079c161867d16422f7c06b85b50b8225f42e38b310a522b7c29b81d704222cb45a2815716422eec06b897d03ce171c59885290a1e2f7c33e803a83af2f5c0eb8189031a07946128241038200dc58583ff096a112c5f482b1062d035e1088b2117be0e042f080d707ce0f8c09540d7977621ac5eb8b450a1e2b245658b2d02ae079c33e82c312fa0d5c55d883516562c8c2ff85ed0a522b7c1ea89b90e5e14dc29c855b01ae11b439584c50b960aa45858491019200e401b8127038202bc3e1446d8ab62d1441a8bbb10d6248447b82cd08da13141548b07161517861088bbb16422f7c1c08b2d03ce17845eb8b450d122cc44be8b168d13055c29487950a722b8a2f0cb2d160911b65ca8a430d66069c190831114b10eae17482e2870308444908b4517762c842878bdf165a055c0f3886b1532220447b85e5120e23ec262846d0326065c120897d06ae2aec41a8b230bfe17ec2948adf0e5e14dc5858ac710ee0c843cb898b000602b42f08a7d07020eac317446d84222d145dd8b210a1e2b2c5648bdf12421314596815703ce17944408a99160a0f4c4be835715762cc42ff852915be230441c8537040e11b4577862f01ba1a241d54b05898a2d14582897d16620d5a590c7f7042119f60ab85ab0bee1492161c5f30ab2149a0f3cb45159a1fdc28741d797ae055c0e481fb164207fa01dc97d1776171c5988157110219f426281d7031206340f28c2503ce09040e0812700762c2a0ebc15710a607240fd81d703b60b0a33ec97d0cfa2c5259bca47077a39b2596cbbb168a2afc3fb850e9653197c0ff84b500b908465a282db0ff6065c0c98b29165a2f7c120815712fa20d4292852915be17dc29b84c50b961244064875105bd035e5eb81570b7e130458580370382084402380d6937b1f044de4b2d85b6065c0c9853f0a7a19d45ef8241158f13145634b29957e10ea51cc03d147120b63df882c825304a409247a186ee1e82592c7031643049406bc49d01ad2c5656482d90b9e08ea588c23b161f08ac2874b0d97ae157413880d6961714dc29a855d018d2c1e01c8126960b055c294885315be0f5429b80c6960716b444c4b019d0a09b2578cbdf098a090424d4aef82ae2b7c4f58ae114c62304449846d04761b742b84aed9c360e3a575cb1719462c4a574c3c111ad0a3e05485d504aa0a3a573cd6317ae37ac1df82770e7e1192572c19313dd1e26120878895c709040994ae1959a14c444985ff0a452b7e29e85351461184e55f861288db0284236844895bb052c43d4ad988d2384a56ac4b5093a1242569cf330c351f2e045825c8de70d8c3e545df8de6177a567c1eb05521aba3b6c76d17bd2b1e053844694cf2a645334ac590d2173a2bbc5771fb52b0e262849a957b0efc7214abb8a1e) (ReplayFast.packedGroup 6 0x2b345648acb02ae14b44d9867d17be15742ad897d1576233c0c8846b17ae07ac451808b04ba0ac444487028a8316ec057453f8036006400e81ea8a7b3cdc09a453592fa1502298c0af03161e1a273c675048201aa236c59f0871118e55c8b1288873c5c266863e8873055c0e443eb8ebe0b06401896a81932f7c24e84b9092102be06480af140e281433d82c1168a2b3462f87cf19361fa21d7c49d0e050e4e0428a8a858303240578a07168a28145dd8bdb12fa0e4c58886b10cf625dc5eb8921105e2b9c5988385058200dc10b815703810e4e2c38246858302bc5008bdf12ca13145858a3084b7167c0ab8818819711f4110826b1af61c8c6b240c9815e2f7c5008a0512ca281c5a280c9159a14fc62f853d09c6139411587cf1662091c563812b03da055c3ad40c9815e032c5028a07168a08ac4be8add06ae2cc406440cb815e2d140658587048d033617d82de8197281c502822b019503260578a0112ca2b7c33e8a310a6e0b7c5ef84c50b9603243a840cb957e10ea057c0af158202bc1d784e117be17b429682db0a6a065c0c982c0816f25f453340af816e2f6c06684e7015e2b345ed8b9b16622d14065886f10da260c1ab87fb1505032e2158bbb168a0b6c3fd897d0b0102be5ed80cd016e2cc42738b45072602bc3fb8bbb12fa2c5a057c0b7019a2f7c5ed84e70196096c33e8b9b16621cbc2ff852d168a0fac5eb819700620b7434080db015e2c921f5c7eb17ae09043e4439390de21b44c183570d75096e0668bdb173602dc59884e7168a096c43587f7177611ac5b78b17130a08ea12dc0b7019a2f6c2738b31168a25f41ab87fb05b5032e5ed8b45157e2e143cc886f10da032c3fd8a82816f02dc2708deb046a08cc0058bdb019a24d471c8e450c0a393472d900f016e14c45ef84e71fce3e042778dfd1c0a0e4c4f5815709c613947a68ae10a462eec2ff8e790f322a0c0cb812b08862f6c06680b70a622f7c2738393126a055c29185ff0f3221bc4368983168a138c2728ae115061fec1ab8b230256065c5dd8e79176e27ac7a68fbf1bd608d4119800b1c7239143028e4d1cb62e6c566898b201e13bc6fe8e0504b62a64709873f07820fac15f425b95da39041cb8e5716020a0c12d84e5010a10e212dcd6304d611f44e48a95117e3f9c26686230716096c78b83b3076e0904189444397ae3594042826b148e11f4781838f0692164472083971cae2c044e48875152a188c785838b08c609042ed844315d211b424542bf95de0afa21cc24111a90e4e5668b45170a1e64437886d01961fec54140b7816e0ebc385437d8fee2eec3f488ff110222ea05bcbdb019a298c3cc886b016e2f7c5a284e710de21b41be8a310cfa0b7c06d8b0486fb2afc06586ba816f2f6c0668a6317be139c05b837d17b6033453184e717b61e6455f886d10de2d1406587fb15050df67df867d13d628c47f38f4d17b61e644358e791c9a37ac11a8233126a38e47228e5b1bfa38146b1826b08fa0e3c1cb8b011c82395c4e48a95117e002c3028283201e13bc43584cd15060b7c311819703261d441c584b904b63c5c1d9824106250a960c9824084b73e047918f370a5e18ac286825b0dc60a247bc8f691ea62bc43eb40b797b603345ef84e714c61e6405b86131462156c4378b9b16f208ec564822b13d60f544368b4513062b9c1548b2b16461a3c35885150e7620543ae8793076e0ee41c98333105e06041f540b794c61e64435886d10de139c5a28ca705b61aec16f80b70197260c21c40b787aa19f451880cb01b6065c5a282710ea212e424e830f09220ecc05b85c90256173404282a501ce00f41be44e789ce317c2c4857b14c61e6443582da960f13142524081810207b2582cbd70ea212745864aef929e18ba574cfbf1e163c7c56989e10c56143412d86e305123de47b48f5313d63d32573cb1d06ae1fe411d4ae3898a124256ec19905b5033601d80cd03320b6a066c03b01aa2f5c62f857b070a2f7c2c485870b6e104418f84a902ae0eac0664ad99af60472561c037038129a646b800314d11636053846086cf17dc2c6427d8dea0d9a11cc27d04712b0627387f715822cc45a2897d06ad2b061d784e10e1523ae0508102862f084c18b469f858e23aa2c1cbdb1242215c45a44e7875e139c2cf870a875f0ebc2c1869e870318e41c08228920324041884ab18d6225da557c6cb12e129be3728a6e8d3f2f7c1f286090d3d25e60b6897883c705e40f183a88307060c2d84a8b91aa193a4c9c9251325276645f8f2291d71aac4ec48b597b61efc45a88ea92e30b1c38486ab0e890a1e63d8366832b0654099411d9c9a2f6c71c8dfd1bd6358c135847d023a2f5a0ebc19512e104760eb84db023909d613a828693e31b741fe43af965a0eba475c36718f61b12422c8eb1529210e421884517d5025e5eb8a990d1e025a1d7cb4512fa2c9c16d87fb06ad047631d83af100627c46c78d8d08ca04740028a688c932b043244a6b914220aa530c22108f92966791891d9e6e14ba37bce111c261cfc4598d7b08d200143598aa70dee1c94492891c93932cdc5588e6d077e00145744735930e102c4e48734948f00f425380de84c317bc04882608abf3c0c2af47d78fae2b4a51dc0a70205135671c8e4109aa2cda516c95d0ea528867b48f78927f01241ff479b8f36))) (q (ReplayFast.packedGroup 6 0x2d044be89b112e20b1c26985f9192e251c3a2837b0226128424c86b701fe0be4174875114be28740ac814d10b2193c18d800686672f5c39e84f10bd60aac2cf8129040e0c7446f88ed11ce23c45a0897d136225c426988d084c309845eb87290e4e08ea130c2610c162f7c1ee83fa84c31cf418e88df11da239c4788b41136225d44c08bdb11a2134c4b88b9b0d96242c130431d93ce2f7c26283d306f60de4155859f09be0e1422d83d7106e0b2c2c642ab85562f5c01b8bdf09460fba155c19917be0aac021c37b00850aae1ec8bdf05560de44f342ab8b3e0664393872911ea07b40a6831d10a5056e39387290fa6224418d895d0cdd001e5ef83bf11be2d0427883df173623b447388f111ea17ac32b875913820ccc1c288810c0e056c365888d16f621943848aa1128e12b421b84a10932001c1558703015a14b4200856a8133128c0464083810602642b5447786f60de423b864e82530f5c0944ae18bfe17ac33e4a458d9e11542d848df83320bd4171480b80c21ef2274c049024d11de0b384e8882f2f7c1b58a32882717fc5c38a45082e097c07184771016104a28cc4f111bd1346268851893cf2f7c1c684c489d307b42748a5a90b7216c1a7415383f2054c0e6474393ce1d0a3bac4df0ee915ce2b9862f0126037a1dcc12b05b50ede1dc83b701f91e8e1e987a28c93261c324412983e20ffc0944a8d82da05ac25e49ab8d360e644d54a2580b207c24e3c6b70ef11e2630b8788935319d4546408d97ae0aa404681f092d326a44d648d782a607e40e44863869611223e4cbdf0482218a3c7c3bd0ebe2f6a353c1ef0d5a1a9a38fc6b70d660bbc07e424d849a384411982351bd630ac7094381894e235a18ec97d063908a61c082288e372eec38f42bf97ba2a6415f45f18e3617c234fc71b0f1d09fe118896884a309fc12841a183421f22089c1130d3d1cd64e387348c4f03ac31343db90c20f6a4bbc0dd12ed0dd65128bde81870dd4061459b8e4a166a298c53117ad0ac61588bde95631fd45584a6f94de2f72464cb7719422dc22d4c5a917b50a1e5ed82870b611dbe17d876e8ac32cd42b0470d86ee1c3215bc8c9056d22365c1888c88d7280c2354adf803a00644594add8046007c45944498c2e1122560c05f0cbd1e061a6895d0f010256295809503912aee1a0854c945f0dcc3a3812b13dd02e659787e506ad01be55f8a2e805302e4014806e805702ac0154ab9948e2f6a463cb41118d0f6e5dd83da94cf154c611854e9377249c199480b82a2202a2b7c9e70add04a6196852c812b214c04a412588161a9a091c1250252048c1ff42c997ae2f7425182c9012217ec23b87e71376019c50740f1859203c417142d390da0bec17787c105a529765ef8a5c8a6f283450585370635297e26f87030615202e033880a8ebb137c1ba875c94bb0dd451a4a599682297a4d4cc6b1351261604c856a92ef2614118897694a3055c3d88c25038128962518a24948f19f465287fc902f2eec40b44ff8fda13fa51aca5d17bd28be593842892cf17bc4b3475b8eb607c203cc1f1065601e218ec23b165e0c724f6c8031165106e0f883ff08350e1e7bb838693d3018432f408d811a038a475c10911d52776053856a891f2464493848e9393167c4ee405780c6015c226405980ce0164226485990b22a124d9ce41103a39741cb49a1803e006405082cb0899262e120878093072cc459781c892d3102c116494589820d2c02e40c39302030a15cc5f30571250e4e78ac684a309ac2398e0515da390c16a8251045124f61a387808e1f132438749058126021c40a41d78ba6075c32748e98ba6193a0a1c14302e6205246bca9b0946078a467c4c50482122a444c9e7127911c61e9828e870311c41c046af82121aba443c0850e291f5e26184b503fd1f260f6864f0f751f1e6bd87a5044d1ef626f83ff0ead110e7818442895712ac3e3476f815a1dbc07e47ad90d62dba03bc68100ee28ba20ac2cb082918e633a83cc89ab0f744c843bf97be0dd451a424f9aca2f5c6bd87a5049d08a613584731c0a2bb423e83bf09aa38e4238822914a218e23aec59f0b711d6e1ff833f0aa51c7e11d8a92890f2f6c0b584868b37249435c43678b360d9a38ac15704bd0e964be83a48d1f248c435868e8e17291c5eb46ed871618a20fbc18f0cbe07da2b0c9050ac11b96372888685cf0b9c376439b97120e6a28fc51f0a36098a37eca990d320d3a347c90312d119f643589428ac32a5c2b0463f90c225122b0cbb51702158215cc2b504b90a9e7e683530e3d06a615386fc834306a40d042b585720ad40f844dd821e137220dc1610835188604580e48b9b23a454a409f8212027a0d0c1a103d9172602a84c913d20eea2c8c9650ed9162678b86250c423cac79689a11e4627b443a88d70aa339b413642b7918a154415b4581959a2c4a2a0c87514b102be05785e517bd14de3de87ad0e29025e5eb8729012d14c601e84a701c10ac624e84b5092102be29880af0a822eec1588a07140a08c429b8b3112fa171a29bc0af168a14c42a082b112ca28045038a0517be14dc5eb8231177625f42878ab1047514de0ab85c104622eec5a2897d0a1e2cb42318acd15be17cc2fb8529079e14dc59481c1006e2c2c26242b1968a14c45dd8bdb10d602bc01d86130b8224d43cc87fd0bfe) (q (ReplayFast.packedGroup 6 0x2af42e6477b8ef62f72110c22115da0e3c4bd8a60942f1a0c702838f112e37ac530481d8c022072297cf390a5d278679c89e0826b3ce409a48bf9e6e278230fc8bf0c3d271e45f8f2490eb21d430f49b190ea3c92136ce6f04d926a67378a94849b0934722497f849a391a005c24d001508ce1198e4492e308cc72344db8466002a13bc27709b5120613b8e4284d709ac240447384d611ca110c22109011ed608c87b488ef063c23b472b825625c21bac37517bd0db61b689c68d4f004c4d442518e561a9a114c25104511eee3dd8bde925f2f6c055892e91e323c45ef44b182ce12c224cc49917ad134617c84d08c4f03a4313486987ce23522e7ca070b9d194637d88690ca125de0758976901f25fc55842d59af61e9416a47b58e921ed440742ab977618c415542c3898a0b0a40ec605103925d64be87e8852318c4148423d92ea39e44d88e47047a2c043ef89c4903b207411e4857968210ea246cacd157e12323ddc36b083d00ce01981a306da1eea341c22108e512ee5dd8abf09750b465dd88fd10ae1a0c3f688810e4e0b4424a49ef97b6393c1de85ee93cf05ac4b749c597b6393427b85ee9363002c723860482a716b40a949ab8bca2f7a044c3df011112ce5eb84b301c512fe25f85da93472f7c26284a49323264404a435d89460d7245ecbdb01560bbc03a88bc932303042924863804200641f8808b0a0d027e177809e858b0f94162433b89be0de4192833a820b16545dd82da8103090404040678156133c082806710c518f615483a28c372b4c30d89170c791c2e5eb80850e15173e43785ce931b2a64444498585ea0b8a4bac24d0f8a37f24b8c9ef03d924c641e8c811261259e262810085a31f0416848c5918a0a845ed49539ede29f47b8494b940218fa2fcca990bf124fe085803701cd247e10387bc92030cc44d241a585ea069247cc1ed0406021411d8a650e2923c626283e3062523465ee84330ae20cc453142eb83160baa456cb9515110a2e084828a9157066416d48979bfa148435f481d93662c021cbc81d072e396c43dc5451c9921965ef84ab0dd516de2ad855d0552131409388b9127d0ba617482e28b5f16bc2db8be890b7137c1ea47f1866226aa3e9ca6d09b50fd634589a687e70fd41f9825e8f672604598857f085112c60b684b110551d8606385528c4710fc0f7433f867e156c533461f8c3e188c48b8f2288fb09ac23e47598662010239ec97d12e11c6608480a1020d1056011801d082a2f72365cbdf0c9e122a35fce0515d901d603a8bda829313940a4468392421a0a2b9cbdd07522a6c2b943758e8e0dd2337c199150625cc5ed465795c62f7a1d7c4a9075d193610b8ac28c9713144e8464591f22402305c82f112e20c2304ca1707e1181e5dd87ac8bf31a644a945ef9cb639c22f5c5b51551079e78b84cd03cd113602d8069089917a67088e13109621445f5458f97762c7a2c6c6e70ec115a630c842a8847108c24c456390d62dda29bcbdb0c1e266228cc21510ed13f63f889ce89e30f4c1f283e917ba2eec309449991fe126226acacd0afa28f2256c15710a50a6e0aa829a8943055c51c44998dc20ab20a4c1491155121e598859d163511c650686be811f28dc2fd8157011e214c094446f97b621ac2f444198b3a03542cb4413934627140e14323864a0c8a202c5ff06a110060a7887a84e309c42b1856911590fee0f787d315610fbe20c871903890f7630b887680ef2f5c00c801d006e01dc322408d87ae04a4010808c865f0cbc5ee43bf879e07c21afc92505f624841248bda858b182416241658b62059425e435d88e22f7a199c16706050bb61768486863b28041f08bdc855721ac48f4261832e0b6a0adc14d09ca14a20a0cbdd09460d72089c2ef151d03c617d892105b9001e15580f10e522f7c5eb84a302820c740cc854517b62e6c078872917ae2f7c2518007063a23b447a8113194a2dd44b2828e8283167c26f83d708de0232089cbdf17ae128c46484d50856104a078c007063a23b447388f111ea25cc5ed8b9b17be03c452385370282259418d864d048a08143e088c9150a12f45688ad715b602b437c8a55147e13f432782c70e0e0d7c2c78bd70956216a078c31d12e62f6c5cd82ab11da23d42cf84df07ae03c40ad88df12e62f6c18e8bdf0eba03c439288e711da23c45a089b1000e2e6c47a820704c225f44b882c709a617e43a286b701fe0be417483330b3e128424c840118a6297c0a681128667251c440899084c3081c46f8973063a2f7c3ae80f10e4a239c47688f1168226c426f859f04c2128424c8c5312fa25c416384d30bf21d1435b80ff05f20ba43a88a5f0a5a0534202811284c3081c07888e711be23b418e88f112e62f7c3ae8b4113622f6c00388f504c225941af8947130225c2130c8810ff9056e50788811319044e4c2864e81e32f7c26f859f07ae0aac5eb84a3011a0cb42ad8a30800f001c305851917bd001e0cc800703321ca45ef8bd711a203c2003c0070e4e2f7c5eb88d101e1001e5ed8261063a0aac46f88ed11ce23c4003811302b61f0454287b3050e05642f78263056e1aac5a0882a8227001c5ed8261063a23b44788bd7022607bc4a587d30c95044e54287b302b2259a003c33309e217ac155859f0252081c5ed8261063a237c47688e711e21c941df8bdf07ba) (ReplayFast.packedGroup 6 0x2f745c480a10a3a2f7c02a82f5009a0442050cbdd17121fb447e8bdb177602841558bdf00a60b0c260848a81432f5c5ee8b890696170c3f688611776015426782f501fa02b4050822f07fe2cbc2208acd15960f34181861906a22a3440688e712fa19da026cbbb0a3a015401784c10696170c44080530a5e273c1c183bb0f2e25bc0b0804c810f021c47f8bdb177625d444081538fee22ea043cbd7031600cc5dd8055099e0bd45ef870d0e3207940c8897d14121fdc3388b41159a2b2c55f8631162e2cc41a2841502a6021c41b419183ca2f5c0198055099e0bd438c8bdf17ba06445668acb0c62054a0f2cbd70066015426782f50e322f7c01785790e1a170c2db867506061c440b386870e8e0c8c0f64191805e1c345c4834b0b8621845dd89cf12de2b1c4a2816102ce1d1c31c86750eb61e6c28b819080672f6c019897d06f900ce5ed8bbb0066079447e87ed055619620f2c1e517ba2f5c5dd818b0a7e25f45ef87f7082a02440a041e580662f6c5dd81e511fa1fb4155865883cb2f6c01981e517be2f5c0938bbb031625f416887f70ce22d0457383d105562b3431882f31646145401f89970d02017c4e689d703be074c254849d069a2aac55185490c220872168c12717b600cc4be8bd7031614fc0f28b89124621845dd83ff05a22b345658ac90c6208ec11886a1082a1a1c42f80050c320d4437789650b6216940b680ad06062d14057892d13ae02fc53942d192fa2eec33842c387ca0fa444941e5940e14e20a9cbdf098a25f40c5853f17122f6c491886117760ffc3fb84150d0e217c00283410c320d444b2880d0d421bbc2d885a502da02b4181844f017e02ba019c03317be2f5c5ee83d30cba17441ec86730e7100ce0c58b89006625f45eb8bdb024e21845dd8bdf098a1abc17a822f0b6e054c3f68b2f0cb2171c5668acb0e220c0c1df816d0c320d4440686770d22239c522415397ae2f7c17a85b7045e1314357897d1776055c3fb86711682105456682f303e207241a081df03a6153a019cbd717be00cc0a9819f0f91054e5eb832f17be2f5c26286af03ca0bd42db822f10c22eec5c4803302a616b40f88341065628c40ad8acd0cea09044a141e58976198a0a9c03d02a506261e984c513e9049e3598126825f0d042ad854a824f049c3fb8bdf098a1adc4308bbb05860bd407e80ad12fa20a45898b631049021e0438140824f1adc097812717be196c1688bda824f04bc3f686b710c22eec5eb8bdf098a0bd409381890d6e2f5c17a88610fda2eec0938b8906a223ec1e782a90e222d142eb418997ba0f4c25181e50552124c4c08b2f09fe171c5668710825f21845dd8189104e23fc09787f711ee1c9c4be83d08313062c4308bd703122f745ef83d303ca131435b8bbb0fee0c144c084150552244a20ac8d7166213542e3871083cb2f741968457080a10520c4cbd70d6e21845dd8b8911f60d445ef84c5031223ac3fb89bd10bd078673288c51cc506264308b8911f60d441e7877903121c4c2db81e503c21d523bcc4c5014e15e43bc81e50e2126f646b8711168a0bca331c66317ad26c6266891c84fb22dc13e4993893204fa097c12f025a23da412c8250b7524de36f8a031029244e17a81268c37186c7a9490d9c0a28e2211c11f08451b9656989e087372f74500839a878b27641e244999e16126235ecabd1379198630b89e68cb7131405586b48b1b1d1c3b64499938e14ca088c69915321af4088858c885b0dac24f865a83d7243424c417797ba05dc3724191806e10b401b801d003600640f58661031e06445988440885b25d43fb8925085a290a179cb3105e506760f6819d0f6d24161ff80fe87eb37f42a1822707e914be4d5842a878b24741e2852e912f0ef44fe483b898a2f7a310cbd702121882229c4ef1ebe3d8a1cdc39b17b90b2e16583d308a51fc64e28e3913651e1678589b08b1b23fc2c645858d6e264a0afc58502be16a23bcc4c512251c5e32787908cbb19745ee430f89560c3a211c42317ad09e678682788e1f09dc559811712d51b1e2cf88528d3b282c3fe466b8a7a13c409a45c98aba1722304c26b112e37aa2e4c1630a95150e6fe8a168a67247429784f1922e3c7a274c4c90d8d0926028824888bb2f7450389f0886b1d745ef41bf837e2412216c59f08590fd655e87b909010f4611d87e8853b0a741ff8608845f042c27440ff89be28c2029c98109fd00be1f183e7005e20ec17a82dc805f170c1a583e900aa133c01782f500a603fc01783e900a60f4c5ee83e907ce0f8c566822f0a8610d45ed870f162a07d42e881ec81ff2b345eb87110a9e25bc2ad84350e2d014e5dd869d12dd00be1f381670e8e01540b3824103461de40b38241126e00bc17a81f507d20f940b58bdb09e221ac0b08bbb06960f4c5ee8055099e014c44983510cd62b3411d83bf17ae2b1407f405397ba17fc49b85c300aa17244be866b17ae2a6402987f107621e141e88a29143e14cc46843d19532014c3c281570a450e3e16383f508b909ae1358aed071e25ec23e407987a201e252fcab31151295644381ec948f18ec4598ab2947f26f44fe89a9147b0ef450e465d8946197251cc42715d91cb62fd872c9327015441547f58fea264a50ece4d156516ee5ed892109790e9e5f48299074d07de2dd81f68a4f14ac61e85268b9b))))) (q (q (q (ReplayFast.packedGroup 6 0x1fdc55f8b410a5e18641f840898a5e186449282fb11922dc44b284c50156230c05d8163005628944b3405981462eec3fb8b4117ae10b45ef8297101e25d44be823b159a220458b8a070dba2c8c59583f90fee2eec5a082f317b62f7c4928bd702ae2a6446d88470826065c02c808913d60ca4395405980b2123c46843f997b6185c1f8cbdb098a02ac1f8899880eb2f6c30b846500ea0fe21f8c16d07331c7c415429d90e221cc51683fa852b16745ed84df053a0a5214bcbdb12e50a365a087e51261028e13380a3157e2d0421d87fb05b5094e0d682dc80b30bbc30b84c513a21194055824100b202ec1f8829702c60a32051c2671cf238e46b186091c8237f4051825307322f5c5a0842d144e110c5ed43999bd611f43168a2684a7094c7a68d6308e638e41198609136639e4580881d0af20e2c5eb842d04ce028c1cc44439252173c3e1840b044d0e665a08fe7144e2f6c49485cf0f86102c1138399070f055c2d688990509089e5a087e5148604764038356814739e471c8d630c1239046fe8bd71af6289c5ed8e4d1cae089c5ef8a271af6055c7c082671fce3efc6b184731c7208cc3048e79103a26cc580857904a63d341c5842d0712047405185ad11320a12113c2270c590a161c387c881473c3478b8f1f01463d4c02a8f0308860a121c3c19305b50a161a98643099e0a242f2828509de1952142cf5f045e190428683870509089e11389fd0bd707942f5446585de00aa1cccfcd00aa3c5c4ec8f8117be3efc78182e50c4e3d4c277862b1442143414485e5054d08de198869b02ae167c5a08a9912fa0e644d284cb11122bfc57e8af71072299448f81f2843708dc10d42bf855e0afa129c46504a62afc331440d85b21e62129c5fb12fa2d0421685e705b628dc32c87fb106a103427182528c4f3e045ef83531f7e17943134465830e2f5c216863708ca066454c859f02ae25f40e1869b12a118de216859f13d6103451b421b9f7e0d4c10d446592aa2ccc37e442d8cb60e1431b42779ac62f5c13b8ab2865f1544401867284530f4c21641199c72358c3048e411cae2f5c1148119023e1e3c19742299c7218247208e571bfa11f44b5870f04510cbe232832e845308a42f588a88ce71544136875f12d62aca13bc73f04ee1c3c08f84648b7b2e642de42c19c7237f445482c1045119b61aa82428cc70b6c3fd88568cb718dc32d8b41164e25f41ab87fb05b5021e5ef83d3010d196e0cc82da82ff05fc2d44639912e18b22ecc4c50bb118de31c863712e519662fd89c105f9191e4078b4117761c6c39386b88c7318dc5ee8bd70c8e2eec0038bdb127618e2323c6370c8d195631588950a1a0a12323c19905b518e626f859f0332023a31bc97d16822f742fd838902ae270403086390fee2eec2c082f308c60ca419686368c7325f45a08bdd05b60bf43fd8835065227aa31bc12b012918d61cf84f08c5b393472b8bdb13fa0fac51f460988e618222e1cb9b1385147646087fe86c337ac110826b1af635941b0872304750d967af839f0b850d6e5cd831b13b50a3e14787c4854f3f347df83530a390a8e553835a84eb3c5c7818a2305ca189a10dcfc11fbe0a9c10d82a306ca09d226acfe709a901fe0f6824100fd189e785822f043a15022e1c6290b8513967818f5f05ca3c2c302866b043a12ec272423986ca08e2269c4d3094908fe11f81f288eb3f9c23a460d95361c7223cc97d08f1125e25387ff092d181626688be8c03133429e45c38a1a170a2ebcb93129501e62d6807889c32b3427087fc8a2f0e7c3158a2109cb09ec27244f18c5628842a044d58c6e145a142cfc1050a1354399844109e1170e09f84e48b6b0d9413a45799e2e133431241e79e06079a2a7c4bb1ec6143424984e58c660a24220867904723f7c27245418a1a0a2428ec6330cf2145e2208fdf09e309d4272c47506c90a16142863489b71b8c31a44d58dc63f4a267cf691ef512ee7b3862c89273d9c7bd448389b61832005c00b0c191206300860c88af136c302444f80161812220d00f0905086e807821a86cb403c1b2442f89561242090c1210f69021e0438bde884724dc5ee427d84fa2f6a179c59f05e510563f288c68803003c35343e589ca10021e6c9890c4d0f161e28054877709ac240407d87be01f2147c28f03161512147cbdf005e0eec5ed893517ba128c1e9828e877f25f40f982c70da90eee2f28bde87070cb44594379871618aa172cf0305c90dd60de8ac086b71d0c3844309954e0c22199cb9b1295079e78581e71ea50cbe13b88a883ef2f7c1bc88f0809301240fb402f805e237a191cf031e2e13342a0414181220502182c1f106821d82172cf0b03cd0b465eb87250232108a10ecf5f0c8e08747b3422f9ebe18b43148f67073e3d3424c421d917e13c44f040998042007c00c809917ad02862178953014107966c7879f1b1906463fb8b4115d5049e3fb835a8223363c6c685b50f3e1cda050c8431091021e262849080ab3c5c4ec89b080a711644f2404d87ca0fa4329403385ca2f7a017c655010e00cc5ed804d00a6021c3f68bdb10c22eec0178b2f08822204490866c805f00cc02682f5099e01542e18bd701fa029c5ef802f0b6e02841ba40538fda23f44308bbb124626fc1558bd717be014c260830481431394199404d810e00cc5ed812710c2) (ReplayFast.packedGroup 6 0x2f72088ce390446119c0b18a4681fb38e43048e411bfa37ac23e862c80cf2a9452f402b806a2f5c07e803517ae00ac5ed80670b9e24a439a8227006a00ac5ed806712522f5c2e7873516821f0c71c8d630c1239047268e5708e608cc4d984571bfa37ac23e832f0506044440783d0822339e431c861f02ae1acc5ef85e506a63e045a08f5f1fce3efc1c3813d1e162a643918125138e19ac0f789b7045e25244d68fcd11121a7c59885410ff604ec0c08f4d07da264a07ecbdd0712055c4be8bdf07a617ec2608b4101fa1fdc5dd880f08c60bcc2c083d106520cb4101845b0256025207ec5fb17be270451a837305f9019e1c4802b17be17941a98fe700ce358c2398e39046618244d9845700562f6c7268d7b01fa0a0c01a8157027a21d408c8f0b138e19ac5ef85e506a62d047f38dfd0fee2eec1798fcd02763d340ab813d1f023d7c7df8d6317ae12641178541027e058c0888deb1af63e047af8fbf09760d942a785411e9a3d4c09f822308ce22cc23d8f0d026d019e73c8fcd1bfa358c6f5847d02ae11cc71c82330c1226cc22b8bdb1c9a35ec07e82831c82395c7c080351f7e18e456c861f1e1a271c335813700cd04c60168284823338e46bd8e4d1bfa358c6f5847d026218247208e5717b62f5c45481190ebe0794160416383c2257c466413d97be3c0c210821116060a941ce413b8146021a09cc72b00261e22092c7230ea607ba033c60500b100ae30b8bdf0bca00d45eb88b105de02ac4b283e70056289c5a087f71776249455a83f11142173c09287ac8057185c1a584c10056019c12483b707fe0f7433a81690aa904de5ef855f06c6108410888f1156e0e7208cce391bd637f46b1847d04ee18247208e571152200c08c413195661ee413b40fd9c72358c3048e411cae11cc11989b317ae154413685eb0fa502ee2a88a3d04d9028e20189ea81131b7421f8a4f11a101667af821d0976150201acbd7014601641e6842d006a1fdc5a086ab124220ac3e0880d051a20bc4278bbb070a055c17981c9033225d40b18b151af500d65eb80a300b20f3401a8881085a08ec36e87f7168202ec5eb80a300b20f3401a8881085a08ec36e8bdb0fee2d0404440bb953204c2044c6ab17ae185c461816d106204ec09b8a99083900d65eb80a300b20f34001842d17be00d45c280bb10e621c419a840b101a19244a68425069a022205dc42d01462eec29786190fee2d045ef83f10146236c0518059085a2eec29786190fee1aac5a088c302da20c409d813711ce1712044cbdb0c2e02ac2628293089227dc1e5862e806b2f6c5eb80a300b20f343558bbb0fee2d042168bdf01561314044887310e20cd424a840b00022c7c598803500062f5c17d88d911c602ec0da8295131900d641e882f0d9a1fbc427834d0f0206d4285898d07ca071401a8788811310b40518bdf00b22eec3fb8b41011102ee09e81390da502265ed8089098a1aac1f88bdb01562f5c49288e711b623cc3cf85c5026e20c40b688c30a6e15a2044c6190c1e10aa02cc0a3070a2f5c21680a300b2022405d85cf024902ee5eb842d0146016404480bb1fce2f7c2f284c51bfa358c5dd8881127637ac23e87f716820bcc0ab835310d63f345668fbf1e2e38e43048e4108e608cc4d984571af6058c35b86b1047611ac21f8f5f015a1ad407e81031c9a0b340e38e5704ee0cbc0478aa90e6e22a414185791e9a276430080550c5204fc7c0854082c7028c3fb8b4117ae2204216886b124220ac092846b087e227405187f7168224844158fe717ae10b45ef85e51bfa358c5dd8881127637ac23e82f306a621ac7e68fbf1e2e38e43048e4108e608cc4d98457024a080c503843f16ea227c44585ff1c9a399472b8277065e3e0445482830af22764272844502562292092cacb15920fea05dc7f717762d04440893b05e6055c435892115962f7c5848af7033220e41bf823b101a1b742ef81f3016e08a41b588a514ea0772044cbd700b2028c435892117761fdc5a0842d01121a3c2e787c3092a055c17981990386058c11b4089814625d402c80a3177610b44358bd717be17942158b9b1ebe38e46b186091c8202247268e571af624843fb8b411e2e11cc11989b308ae37f40bd88e1120637ac0ab82f3033211f441c86c7038609dc19783ed15521a6c141857911522764300862902c6049435b86b1052e2d041798f5f1f9a1794215861906a63efc10781891e9a015409f827b0c663f342f28fbf16823e0414480bb0cf20b9410d429790661f0444e8622824b21ac49087f7168220ac3e0889d087e04920bdcbd701460164490886b0fee10b45ef808917762d0447b8729052e1adc05d8a9912fa191c58f8b3102ae066441c86c703861a6c26581f3040e05ec3de87c1101a299214bcbd701461fdc02c892110d62eec47b87270e52137c2168bdf0bca2d04415882f0f82102c448880d163e29944498b31100e055c531875703321b1c37883ff0872256454e42378d3609fa0b1c1c30d8e137c5028a65046e149205dc4df098a0dbc24387bb0bba0844532867f0832165c1ca85670482232a044cbdf10d624845dd87f71682131405585e50e3e29ac215405997b6028c5dd87f7085a016455f80bb014623940518059085a2f7c5dd8abf170a2f6c4d58088817702ec439887112e6125205dcbdf1776)) (q (ReplayFast.packedGroup 6 0x4a400e801882432f5c39288ff0dce055c2094117870a012a07bcca516e9012e133804b0056020655f88571329018e5ef84c11455016649e872a8097289c5eb89ab17b621744be8081173624d41378bdd0096243c34c87e5165e04841638277134d012e02584cd1e2e39e47818e4d1ac611cc5ed84f709060d2431289ab010224d47a7838b17ba2f5c03180591af60d4c7e68abf1f7e329c7c08deb06c225c44e28b0106460bac6fe847d022e21141728f530a2e3f9c1334081810237ac133838881032f5c4d58063009601646bd84cd1e2e39e47818e4d1ac611cc5ed84f709060d2431283531f9a2afc7df8f8104d625c44e28b0114460bac29e8dfd08fa045c422827504ce3f9a02ccbdb10ba25f45a08ca7111a1c8c2de89290476051426c86fb0f7e2d8c2d28225139a24545518437164625a40db86ef0d2a21340b8404b944e26ac02c8bdb126a018c5ef8bdd068a21745cd826f15962d044be83d901020b8417d88b500960b1c44189330636295c52989de80b3016407b414597b62174391823b09b21bec5b184bc81030d141ec812a80b3051402c8deb17b621741a5808105b505165ef8bdd068a0a02040cbd715321b9c48787e50d322cbc0908bdf032e064c1208a3512fa1d1c0af8619158d01665ed8bdf019a39e403189ab028a0bac6bd875d1fce21741a583531f9a2afc7df8f8105b6065c0c98241146a0dcc3a3828101022b1c5ee8f4d0c321b1402c414597be018c5ed885d09822b245658bd70e4624a421e823b04061b6c2e784d90df62f745b185a9097a0d140b6812b028a1d1c0f6830710fa01442c540a38776395a031ca2700c625f40518b4113560a4c7df8f811cf22f6c42e8b9b126a033445a826f17ba3d3c1a982df05460bd46bd8fcd04ce358c239860912e227145808323099a3c5c7818e4d17b613dc24183490c4a0e2c6fe8fe7071218d46f58f5308fa09ec17240a384ce028a0bdcb4117ba1b9c5c4826c8147018c2668f1705263efc7c08e7913563c0c6b184731fce0e246f5826b12e2115c1a48625014635ec51389c505be2c0417a8a231bfa14f423e8117108a3c2c172822f043a143414482a68147289c1a98063099a3c5c73c8f031ac611cc4d583891bd609ac4b88457069218947f38f5f16820a4c7df8f81138a03345808a230a7a05ec1cf86291f9a150409f83231e9e265404387cf1662028a0bdcbdb10ba1acc5eb872316822f743738b890b9e09b43bd818b0fe61f0442c818504fa05640bd41dd89920d2c30b8465015617241654063944e2f6c4d5885d00c6170c5ee8bdf068a0a02031c06301ef2b941a58bdf09820b6c0cb878906e613b2031cbdf17b603344d5885d052a13041498fbf1f0239e41a9875d06963f9c16d8197032609040318bd717b60b6c0c981dd17be1c8c0cb82410ff60d2c066885d09820b7c18984910e8e03dc34488d508c2186404983f717ba2e243bd87c10aca1f542d888790ed21d8c15640639af625f43758a3510ca1d1c46a80a7158e024c230861907ee018c3628bdd1e9a057c6f58fcd00b1057e5eb890f0d3204f42fc815f045101667818d6308e618244b8845706922714580887507162f6c27b8e4d1bfa3d7c5eb847d022e2114785822f0932271c2a08059027e157c23383ed0c7622cc0f285f4852b062c16d429384ce265442b428788ee1e42142c3450e5507765ef82030b9e07745ee428187b20bf213dc117108909de54f808684df2f6c37c88b70b5109b65ee8a990b9e208a11bc8ff000e054a08bcd630c122f5c1fa8abd1b1e363408b879d12d5057e5ed8bd70dc222dc0af42298eee07ca113c39f1441086e454878f0581083e46283a080930afc5ee401980320122100c14f0ad907865c98b7483bb13043a3838c805700ac0c589848393062c33384ad11a627aa0dac86b1242191a0bdca9912fa02dc16389830d3e08044a7899b03e605c63c186a90add058e5ed81ef10ce1f04143413d8d321b4209bc59d120904c67b184cd155904960ab880a82371d24417408f8ff61fdc06b402b805610d401a4089924e2464263402b805617945ef404b959a04ac5cd82870b4a05b437f813302e208ea015c389006a2f7c2648089026e00ac5cd8157009600d40b1802b09de3f346b184731c7208cc30489b308ae390409b8e4d1cae02246fe8deb08fa0cbc1418bdf17ae3f9c01a8f4d011e00ac500808917ae2e6c303846b15922b2c1fd408f9cf203f430f838b0262049456c404b97ba17ec1c689c1068a04f41bb8747025621ac49086750266052417182e912c20184047816d05020be442a85a70b560a1c237804b057a040c08d8be882c7055c5ef84c90bf60e344e08747136a0fcc20486ea824b058c39185cf0e022a64500837305be0bf4169886903de04940498949149215d20b1cbdf146a13b41f382fc82633e041a98fbf1e1a271c29984f11ea604c42af413d97be17ec4e0834505f904ee17d8584826f2f7c09b85ed058904de5ef8089006a04dc5ee83450bf627042f3812b04de0b8a09bcbd700562f7c0448035099228045cd8a27177621ac303846b090a08ec2f389770e4609cc35b86b4811302245ed8a26811300d45ef8bdb098204dc5ee802b17ae0a7454c8a0117761fdc5a082f3145a25f44ba880f0b022c444408088826f2f7c2fd89c1145e0e3208cc39f02c6) (q (ReplayFast.packedGroup 6 0x129c28e831e82eb2f7c0ba83e307ce04ac16d417586a625f41478b410bc60d5c5938fbf1f0201b44d18bdd126a3d7c2668f1704fe08f43128f4d1cf22f7c3ef8dfd12fe271458084c509360c8c78180b91bd605ec5958b231c9a13dc0ba8bb700ae3f340af4175822e143478b82291f9a0a240af84931ede3dc41118f63150e25ac0db8aac80af015c640817482f737f423e817b14c109fe304854302f735940bd8d7a84fb2d0411d8979060505d602b80a10f7e20bc35583ec82d70f5c22d89f9080a283a041cb4101060602082cb41157e215c0828a7080db2f6c5ef806d04fa05ac14786bb17b62d0455a816d02e909f62a284c50326065c1208617117909ee191815e82eb0bbc244416b97b6289a036cbdf051e1aec5ed816b0fbe15141778bbb033201b41ae8bde80db2f745c48a010bae29bc0ba82770d6e01b213bc97d1682060452c417597ba2e245dd897d024e2cac5918975159226ec5a08919091e0c442118793162105ae14786bb17b62d043598aa702d6060439e897d06121d144ae8a2710c22eec2a2819912ea049c5658631132e05d4238827e84eb0e1413a87fb05b509d655f8b41070a22ac21d415f8dda057a137c4c1094909b61488bbb09fd09ae1f288e883d73f347df83530cf2135204bc097115221ec0f5426792ca1c1a12bc865073508fe3b9823e848b27540f842398dda08de24c850d027e08be14482299f9a0d4c0a24225866205e210ec6f90b41085636b8d650c1104c67af8f4d0262124a0f5cd7b0f4a17d20f2c6b70d66043c08141e182da1dd20eec59f02ae26443ab40a39af6150c6fe87c701461ee422841c78fa61e920e2c8ef0bc506de2e68692836b0f1c26e413b91d604ec45c41a392360d620cfca2108a6133a0cac24d089d063e4bf844e82c7058c4bf41878d7a05c644b8a1d13510446144813f092604440b8418585de09220afc50d030901e603c84d70269051633c84db028a057c11c4185827e18cc14481450cf2057c2da417184f2186c7b1416b85f6249416f401997be179400c41678aa20fac05d409d87ce0272099c1930265058e2a186831219057e7ef847482a73c344e341459fce110209ac1350975045e1c584ba80f304d4315405180f2014206bcbbb0f0d033649080cc812f0b546bd87a5077501d61418578806b20742bc402d91fe22040a9401981ae2eec00c402b9c22384c4ff843080332f7c016801917ba280404b802b0ca62e1406b867d17b62afc43988710fee25cc24a401981ae00643fb809700562afc42b4019805a045c06b8097006a0064015814500ea2ae20a2c18f0b25045e4e58018812f035c0168097003217645ef40d78032035c0a2811700690516513802d17be00645ed893517ba127c04340d780322f7c0a2407592ca0912016cbdf17ae00b401580d707b6057c0ab816317b600642d682ef0bba112c246807481af00b40b1802b01ad058e00c802d02be00ac5eb816317761fdc47f88bb0e4e1ca448385dc82c70064222821107ce04ac16d404d9082182a016cbdf02be00b40b18abf0fd226245dd8987066a013400c821082c70064262849b07c60f9c09582da81af2f6c17780ab0c2e131406b8197125e146412b8868828b0d8c16d81970326018a06ac34b09821e22016cbdf02c6057c00c8bd706d6091c53a802d02ce2f6c05582ef028a085438280d50b3a137c2cb81ad0f91059e00c836b048e059c00c836b17ae29d412384c50e0a126c33f84df0831059e01580350c262eec3c5402d80320dac52e83e70b4600b427985b882c700640c3415f80322f745ef849f010d05165ed803505d9048627a81670329045e3c3819f15e2068c3c341019776054a07bc0ab07b9020e358816e80af0284263891b1065014609483ff16622404296404b9ebe0e7c09f402f81ee2dba00ccbd70096020c47f801917762f7c028802f02a622044ba402f97ae00bc1ed84c517761fdc5ed80ab0c2e25d440783891682220411d82f315ca0bbc325892f13321ad438f820310ee015c032816d1062065c0128469038901464d5801917ae020c446804b10c223fc5dd805112fa1fdc1ed897506fa203c5a08127137622045658bdb04760c6c59188f70db61b2448c82ad015a04045bf81e082030c441e487450d6e0e8a028c9ab00960064041809717be2f5c43088ff17761fdc1ed80511242054c393872911020d6c464869d0a1e216443f8b4503ba058a028cbdf17ae012c04189ab07b6132404b8bbb068a23fc43087f717b6040444088f715ca01440fa897703da1adc05286b480a32b2c264823b0636080c364805105090406025801913562eec0418bd70fee143c5a28bdb07b6025c0ee8bde80a301443b7409790c22eec5eb8bdd17121b9c04b894b1402232440a823b1102292c364408380560e14025401980962eec00c405785a207ac08040198032012c5eb89ab022e00ac5ef859f010625cc5ed819900ae012c08b802b12e62f5c11b8bda80af2f740ab8b4102422f743738b89101e248447f84c50fee06d40a9872711021dec48384fd058608143e082470c9e2a2c4158587158e029c02b86b70682040c0e383c30ee9020e08b89ab009600ac5eb897317b60ccc11b8bdc8033045c015804b17ae203c4d58bdf050e137c2cf82f5005e2184101823b119217fc5c48bdd046e0f7c5ed808302d6) (ReplayFast.packedGroup 6 0x1d1c05385da805b001c5ef802d06961e840058bdb126a2e2442e835100fa1faa016cbdf000e13042528bdc80172f7c00384c106962b9400587a11315002e5ef800704de2f74001800b17762b944308b89063a252c4648a4d1592108c0b781f5048201b2005cbdf000e098416d81930482002c3b6837301a9002e5ef8007063a098416d8193048209bc5ee8b8900d9000e4be800717be0a3c6fe800317b6393427b885d001601647af84c10106259404f87f7177624847c083e10de61dc437588650eda2f747a68f0300de12a424e837706e62e245038a051f9a3efc1a980771af61e940b189c50c3a00b40418965014e176a016c7470cea04ac102880d010e184430184fd005600b404c8d650146154443a815f0932025c6f58b410171021e1a58bbb12ca111c04380ad02da16ec5b18b41161d01de04f8bbb01062594003877117be0f845ee8a05140e1db41b9826d01522f7c0038083013e0a3c4b2877104da1fdc5dd83e117ba28145038b890dd61274254834b0c2213f45668acb04760944356803f16821fd41ab833902da2cc403b8213014902a6054805917be001c041896506962b1a054c747025608140a68251007e070c5988b4115cd02960ab81c0813f027c0c982da813f020c5ef800712ca1db43a380a70bb501de3a6807717d102667b883ed14261b0c3458af301f60ec2041cbdf000e0164260828f00062f6c42e84a517ba2e24397861901521fdc5dd892112820b3c566875d0106064c0a6809915922f6c5dd8bdd04da14e4128803f03862cc45a08ae68133027c0c987f7010e05b40ae8b4101720d5c09d88331662275404c409f8a76027c0b681e916820d5c09d80a51065020e003834b0c322f7c04140a98fd6001c02c800317b62f7c26084a517ba2e241a5885d0e5e186404140a588d2260a04fc19314b502661d9875a810f064c52d40838f4201f61208063158e1d1a03bc5b30aae0c0a02cc00317b624d45ee8bdf000e128c1e986ea8007001c5ef800300b2206c1bb837315ca035202cc05917ba2e245ef800715ca01b412087a0800701645ee800717be0c7403e8bbb128218fc167861915ca000c3d082408007001c566890915ca2f745ef8257000601dc04f82ef146a1d6c3a380a5075901f65ef82db04c2064c1208bdf000e01645ee8b89063a01b203bcac90fee18c435181a880db13043b68a2f015206fc2ea4059800e09bc5ef405386a6057a003c9ab051e2d0478b8bdf1bfa01b427b817512421fdc5dd84cd12fa0e1417980071ebe01dc5ee8f4d04fe25fc0c784c500a60cf44ba85811bd62b24565817b1f0206dc781807d048e2594503880d0922032404181f50d6212a4415816d01320a3c0ba87f7168201b4490807717ba014c4ba8acb00fa2034358882b02da2f7c5dd897d1592001c2628965092212a40fa8a07010603241238385067a06dc7818f811bd605ec2c08dfd04fe063c4bf8f4d1ebe0bcc26684f71e2e064c043828f168220ac5ef84c512fa02ac4c58059113e223c230856b069a033c4e987a90c961d9427c4087938a187431280870256029c2ed4099872e18743128545010e296c0f680a70bb5021e72683531f9a3efc05a80b30e9a0f5405788cd0eaa057c3088323005611442a8407d97be05d41478385000e01b403b8bdd16822eec029833d0fee25f44ba812716462cac0db8f031f0237ac0bd837d1aca13143d283531f9a37f413f818f12fe2e247a68f5f1f7e248442e84f70c7e22b44dc808d00ae39344e2807d0c3a15442c4827a80fb0a3c05184510c6217a4551897d1682205c322891480a7001c5ef84c502ea01b403b8bdd17120a3c3fb8b4117760bcc4be89210332137c3e6808707d20f9c161863f15922bdc04c817500da2eec1478bdf000e01dc5ee8b89010e0b0c0168af707d226e442e88ad07ce1f341c287f716820bcc490836700a612ac03e405397ba2e2442e835109be06645a0831f0b0e193c2688201161a05b413e80ff0486068c36f8331107e014a04cc09903322f745c4897d051e2d045ef85870c9e15140a689c90d8e20e401f86cf08aa0b1c103814306321dd204cc53b0b2e0234057833113ca078c36f8082811b02ac4508398810f2f7c3e68bdd051e137c0cc84c517121fdc5a08bbb05e625f4490885d0cae032418984a90956161c0468a07140a020c043841504fa1d441714087810e2bdc11d827d0d620e3c2ae855b105e081c12240878192195c26282f3124213f404386b70d661ac40f78205150a1b2c0ac8a3b01a62062046cbdf098a0c4c2c3865709561f345ee828f070a137c0cc8b890fee2d045dd82f312fa248442e844b115a26e41a88af700fa0234564828f16820374358808304fa20bc1c7855d13aa081c182408d8476080c36f86cb102a27940a689fb0eb1021e26884a909be0664262882b105e05b44ea83030eea1d4409183af089a0c5a03ecbdd12fa1fdc49088fd043e11e43b5871d02ee12dc4008809102a05f41d2407797be128c043400782ea1fdc5a08bbb070a0bcc4be806d17be24d45ee84a3011a2f7c036893517ba05d41478385000e040447f809903321fdc5a08bbb05e6248442e868500ee128c5cd897d09be04a41ff8c3f15c2056c4b28a0b141a099c3278947010601f4557408d86fa160450485fb011906de10883e7036d05d60ba86ba836f)))) (q (q (ReplayFast.packedGroup 6 0x4cc17d876680171f945658b41081608ec005812d0d19011e385853100be04ac3ec8841008e182c0f886b106da0524035404b8032055c01185ad17be111425088c10f2a04ac120808513b900b6440893a80472f7c00f802d177602047818019000638e46fe8195049a007c1c48deb004635ec11089b30c3a00b45dd8e79160221d45cd89a31e9a2f747c08bb312fa2d040518f5f1f9a2e6430c8fbf06a60b6c3fd8193032e0d5c591805702be0c8c1a5807c805b0064026897d003e01bc7df8f030032000c71c8dfd032a09341c48deb004635ec11089b30c3a298426680a317363d7c5cc8b95005a1fdc0478e791c9a2c0436b88751f0201442558a9115322a5c06785e9049e05c40a98279011a1b9409a8f4d0a1a012a028c019000638e41c4808f1c9a1b5c3fb8e790ff625f403781571f7e3c0c5a08f5f00ce38e40478e4d0dae1fdc73c87f30ff220343fd806f1f7e3c0c7af80190c322b345aa8af500b2055c262809109460f4c2fd89a104ba24fc0c4805100f6072a02ccf4d0e420162033c9110386014c01f8f4d09960166046818713fa1e3c352402d9f023c0c00c80031c7237f40ca824d003e0e246f580231af608844d9861d14c22e6c5a084c5005a393436b816710ea3d7c5cc897d06ae2cac591805700de0bcc0298f4d0dda143c5aa8b630b023efc0518c8d00b22a642868229051204fc24c80970662253c518855b14d2019a02ccf031c7237f40ca824d071237ac11089b30c3a21d436b897d00de3efc00c87a516823d7c6b28059038e3d34038409787fa11743a7873b14ee08ea029c01900a501c6376821b046d01ae00188f880a7000c398404d80062f74398402380462a8c02686bb003e0e2400c897d02ae24a43598b41191a143c179858106ae182c4158b630f2a2c8c595816d064204cc0d38241055601aa026c6bb003201341a58b61177624a4359897d1682323430c882b02da01c404f806b076625b2026cf030032000c71c8dfd032a2eec73c8349049a007c1c48deb046a2e640118aa3172a2ecc2f486bf13662c0443a8b9b09a63d345ee8f811682028c7af8fcd064601345938b2315f63efc02b8052809b007c4be8b4106ae1aea011c097004625f45a089150d66007c00c87e917761fdc5b18b55024e06e419b898f134605e2011c02307ce0f8c09582da804725f44948019191a008c5668b6300d5008e4be801f1736008c5a0861901423e0426680971e2e00640018e391bfa06547818e79069218944be8b41122a278c3a1801f071201341a98fbf173624a43598deb046a09340518f5f1f9a2e645ca8bb30bd21afc4d98b010136268a050cb130ff60b74344409b97ba3d34191815f07da02844164097809a2e6c4be80230c32130404b801f071200640ab897d12521acc5a080710fd22eec3fb8acd05e620ac3ca816d0266090204bc05d088e02b404b897d004624a43598019003e2d045cc8b950c321fa45dd87f7159a2d8c5aa86310556049c17989af10561dfc5918b2b115e1d2c11f83ff0592253c07b409785be1a22038c3e707c604ac16d404d803e2d0455f843b0d75008e1a6834b0ef9007e5ef8023003e006407f401f8032000c1b381570b3e137c0cc8597003e0214171825f04ca17cc04d84110b5d007e00f859f003206640ab8b9b0046186404b8019004601c43c8859f0332137c2cb8b451776028c6468a9316aa013418984c4812f0674429834707c60cec0f8805d098901c60cc82da809b055c2cf819907d20f8c1208503033a00c43d581cd0d6e0132011c0190332000c09084f5026605b4038814b1682008c01b81250be617dc00f861901e21aec49c882b0d6e0ba441d88eb07fe07c41a085530b5e161c208407196822afc593897d0fd61aec2c740238332167c12d81cd0fca21040538832803f04142cf885b066201c43f28019003e006c3de85ff01722f74011820903322e645ca861917be1f34078897d165e025c5b181e307022a4454b831f06aa161c05a409780e200643e68b2f12fa04140cc80f10b3e216c19887e51682007c00d87bd0bfe137c05c8bdd0412323458f809717762d843ba81e300d6161c3e8410581722f74038801904122c9c4aa897d17be2e1455f87e5082a04145b08381063d025e0b6816116821f940788415034620cc5d98805012d02e600f801b017206641c282da820315f42bd830280e3051c2f1838500322f7c00f801b03321ef43db846d06ce17cc120807104160ac42d7877481ff0dec3278241010a235207dc5610fc219b2046c785011a045c28681110451012e7df8a09009602e4117409792fa2cbc04b40f7821600dc44280e109561f7206aca7914f61a92067c08b0212038a064c59f0f6102e62fd87bc816b137c3ba841b0ecd016626283d31412016202ac9a31e9a015424c80a98de63c0a053c2fb12420b7a051c5e517bd027e2628312812f0e44367408d878a245c48e408792c63592041c693026101de5988a0715cd01b62628ae501ed01662c082f302d5002e1ab800b100e3204418402d91360232005c7e5023a20ba003cb31165e1e52001c9ab12fa002c147802d17b6001c001834b0b06217449086c50c322f7c12c80ad0982111c3d08241029a1d741a183e702561fdc5a087af13060d5a016c00717be00b42c8837300b2004c1dc405997be001c01689650b22) (q (ReplayFast.packedGroup 6 0x25f45a083410ba6299c30b8ae50a9a00ec4be815700060c9409581ed000e1e54093809f0a3d00ee5188077007500c65ed8e4d001617bc018897d16820d04566815712ca281c5738b31016202f429485f30bee02fc2e58611005612d424e84dc806302d4598848d00a63c0c7a6861d17b6055c7df8b31016201942ff8a990102359473c80fd006102d65ed897d16822b9c17f886f1022204c0b240418096055c020800712fa10a2020c08301462f7c05a804115ca2f6c005842b1505010612080b50a42012c053806117be22cc0ab83c115be384c5a0850f1022204c050867503da0c9433487b3008102d602587fb1682143a050c003010a255c2b5826517b602b415b800b0b41027e13482e081372b341ff8aba811f05cc0bf4065861614ac29485ff04490186001808b00c2019428340619c221cfc2908083009600240108aa5129e01840ab808b040e019c047809b040e0b1a04dc3b1007e070c0728b31016d023e5ef809d0116081c0ab87fb0326065c0d881b302560904072800109c60d1c4be8b41058e143c04f84c514362b2c059805d101a237450a4061811600f40308bdf094e039a030c00301160194283400980c2020c50083c10e7e0abc0018c91013601840418a9915360024045806501c500260308083152e384c70888511096028c548830d1402012c1e088b308d2001403580b9078222cc04780c11c26384423480610106214442580a3016a1cfc15780a704322a5c548830d192228040508acd152e2a441868a991536055c2ff8b7d16ba14ac22c890b037a16ac0048513053102862b98b7503620282047c06101062a5c7098e1110a2212c0518a91061a324454c8a9b14020f0439f82af014e012c2908adf019e022c50c8255116611a45be800508b201ac59f808f0a1e2b342f040cf9402055c00180e301be01940de81b1019e17fc38a40cf96f22b3402040b996f22df422c8b3f0a1e023a04dc507143217fc2f3408f9022204c047809a80c302d40418a0107821cfc15780a702ae012c030857107520cc44a7894903e62a9436c822b0172012c5a0850e8173156c566852916620bfa030c5ff014e055c00180b90b5a229c03088b2817317fc05381570172033c04185ff016a0f0439f82af00060cc421980930e29033e2928c5d0a4502e62ff80b50782020c39f82af000602e4198843301261c5205cc0830bfe02d450080a70096000c4be8b311c2206f40ab873f07822b7c2148acd0a5a0ffc2ad82070116228c55286c101ca1d3c0ea40b580061cc2053c04b168214d2051c5e517bd026e10e8bda80e71604058404b80e606640258bdf15062f6c0eb819900962f7c5418bdb05c627fc7098e110432104404d40a18a8a2a0c5ed404b97be148405180a10332000c4ff8e131c2208641e08adf05b60b8c17d804b0332000c2758a5b02da2b945ed800b010216c42ff82b70bcd012e0258bdb053e0bc42e9864f0121012e0ab819900a2020456685ff0095026e00182f10135028e0508653010502860cc800313fe384c708821912ca2f7c17182b10142002c5ed82f101350286290819901062f7c1718a0112ca0ac420b873f15ba2b7c2158acd0142020c55f842a8143096c1b3897d01420b1c10381dd0be600ac26180d901b60c12050c03f15ee1b3a04dc15706ce0e9a041c01901062f7a04bcbdf063e104404884a905ce130c2e0854681232f7c18f841115010236500896517ba02442fd87e70cba24ac1c1408395ba2b7c0a08bdc80fb002c03e408190d6002c5ba407d85b22dd203dc19b0fc20b6a039c5e517bd01c65a0897d163101be0018887025501ae150820f17b5019e54c84b280bf00fc07040598e9e0ec2028c00b0f59012e03081dc808f06ac1c282da808b002c2b140319602187c11c402794a2055c013867500e500b609584a080473d347af81171f9a3efc1a9850d02be07ac08c828913fa020a00fc233136617bc4f686be8017007c1c4800b03160064001861917be00b401080230062008c016800b0032000c30c8157079e1e542828887008d00c60e48157079e10e45ee8795008e174c4438501015e04bc0e782e2804700b400586190046062c00c80030ba20f3c34084e309f600c452a40238c32002c011802d1662062c1e78acd12fa1e9c09781cf05c500b65ef8c8d1736002c011818b0032000c30c804b001a003c018805900a20fa4022802d02ae1a0453289e880a32f7c01880030316014434040598032012c0188a51001501460fe865f0376022c132825f056a113406887d680972f7c5cd800b0c32062c00c80030ba214fc0ab8241009619d40f68713068e15741ff80c700c217f425a84c30bee1c0a025c01900061cc45ee818b013a174c443865f0d0e0fbc27d851b015e1c42022c019093a12a40c5800318aa0f8c120847f05ee1f8c02281570d0207e40ff81db03a217cc0978687056a1f2a023c675079d00b60058acd0c320f3c00c8157031631541e9824117ba07d4018879504761a040fc83750b9e2b3a011c18b01ad002e00f80191682008c1c484a100161fec287801900462f7c2538bbb063e0da417e808507ce2772005c01902ae008c2d6803d17be11142538b41191a2d7c5b1848d00961f940238b6316be2b340118bdf088a00645a0801f191a1f94016800b0406037409587d91082182c1b6806b05c2) (ReplayFast.packedGroup 6 0x28c01440bf8146057a05ec0a3045102e60518144805f028c01740b781461032037c0a300dd01460518050816b028c30940b181461cba057c0a3085502a60518b6e814f2dd4051c5e517bd0286144809f833e089c5ee409d9bd608d46fe86090d7e150c37b8d6480bf2cbc367813d00bd01d61c4802680b30a0c43a80a900e9008e02c8019013a2eec04f8bdb00162f7c26280030045027e03480188047006404581570e2a17fc242872f12ca008a04ec86110d612bc5ed4045809a2eec55f8b85008901e6372807881372f7c0cb8193048201fa04cc15700322cc4058864d07fd025e08b84d706f1009e5ef85e5009a055c00f8099031a2f6c5dd80810bfe0144566809b00b6062c2e8801902ae2cc4058802703f615642ab8096813702640c68bdb12fa17445dd804d02ae179400f80810bfe016c38b81268133062c12540918fee0bfa046cb0717bd022636b8088809b0064026408991520024559407380e62c5a036c0190ba6055c3ca806c810b0064085810d055204240878775010a180c2d740858042007404d408389ce2f7a03fc58d17bd01de001825e805700ac5ed4029977600a2037c00b0c0d01ae00185e680d3000c43140658e46173c0f740618b5a298a02ec82105b5000e0018018807b2f5c2538389088a00f4332802c80672f7c120803280b70064001888680b317945ef404b97b61efc0c140498006218c1ff403582ae1cb2015c86b001616ea014cabf00a1008e00c808b04ca01a402d8460803f00645ef8031005225945008019009225f45028a07005608ac5a083571e2e007c73c80031c7237f41268f8113560024011897d140a281c1158b41165e0d5a011cdeb046a1afc4d980351602012c7818b2700a63d3419180230dae39343ef404b97be28cc1b483b880932f7c2c880290056007c1b982fd00322f7c042886880630214434401f806200645ef86f30b22259443283e11e9a1bac254849d14022f7c1a58bbb140a281c11580c31f7e0ddc1b989811e06312c00c80031c7237f40ca8f811ebe26ac00483b507662d0433883d106020d7c2c086b1101e37ac0c0882b04fa359409c8235013205b42ab855b0c1211f47268549003e1af405d8ab30c22187443a8239056622a2020cdfd019500c65dd8a010032000c71c8dfd049a06545028a0704563e047af89ab001225f45a08671024e0f440c88fcd0d623efc1a985dd06022c8c595880f1bd63594029860908fa3d344d986bd017601d4191815f1ee202245088181013100ae0148a05140e00ac5dd801917be25f43388acb024e2cc41188b410b020c04528818b007e260c11681d903be074c2db8302805700a45038a0512fa08ac5a0838906ae2cc43a0818b03b210e2014c2470b2a00ac5b58b6317be006417182fb05b625945038a050cf609ac5ed8029101a1ac407f8401168212c2015cbdf00320b8c17d82db12ca26ac64f8a07140a19ec1358bdb001621ac02288f500522034207802b0a2900a610287c1005100ae01f80c8805312fc327400997be00a44b5802b013a055c004864f09d600c2004c02912d600645ef800912ca000c70886a502ae022c00289ff1c26086456f848b09860ae4048400982ae00a44b580190116000c00485ff04bd00265ef85e50032000c014896b0fb62f6c00580090056071439740318056066400c8009000600a44b587db17b603c400581c5011604cc132816d057616c2015c01900562f7c25284c4805700c4781897b0032000c71c819517be17940048bbb1cf20d246538bb7176600a44b5808b10061a941268e1117ba3d344a7804b032e064c0d881af0fb62f6c726800b0bde2c0443a802b17ba253c5db8bb31c26384442588510bfe2d645be88a30bd2116407289f300b21852015c02b01aa0102015c57316ce2594500807f068e01244b5808b04461a940028f8117be2b7c7df835305720194248805d09521274308802a8097002401d4049964e2e140258b72805300a40cc803b001100a603785fb17ba17fc7098e11109621440048bb3176e14440148955164e01842b981b1007500a67098e1110962f7c0048bb300de17ec5ee8851176e14445dd85ff040e22cc08f80190782000c16d87eb032e06c40148e1117be00245dd801905b606c416f8e1310962ecc03785fb17ba21445db85110bee17cc2ff89ff04321cfc1e08003011a012440a809301be12745f482f8805300a41208331064a15cc0f68b6116ce02142ed89570a0e02b403585a880532f7c0048bbb00320b6c0cb87eb05be01bc2fb815713fe384c70882190006090401482f115aa0e9a014cbdf0bca00245dd852100320b6c0cb87eb04820b7c17d8e1103663efc0188f0312f6000c71c81951cf20d241e0873f00de17ec5ee83ed1e9a17dc2f98adf040e15dc0ab88b315ba1e3c7c089ff1c2608641268e4d015e17bc5808875068201941898491093a2fa406c80c7146200a4050816d0a9501be56f820704ea055c0048bbb00ee00245dd820711660c940374077880e01be00c82db00dd01967af84c11f9a09ea030c009194e012e5028a07045601c2020ca7f0bd100c6018800900772eec16d4031832e00245dd87eb15e1002600c8adf00c2029c051804b00820ffc56684270a422f7c7c08e131c2211a43c788b300123d7c0ab897b000638e4126819507821cfc04183ed0062))) (q (ReplayFast.packedGroup 6 0x124009801b17760c02009c0470072194431e40079c9e37f412689ef000e005c008801b1776154400986d711da0cd430480870139001e26683531446000c7c0800f0002004400b801b1c9e120400e80751bfa09344f7861d0c4a00347a687f717762d047e68fbf000e1a4c177848902da2ad46bd85430112298419e8dea803b00044b940098012151200dc0010fbd005e1de80008023000c71c400f9e2e0004572801917be000400785d30e8e0984031400f886a008c00d83ff1776005c3fb800f124a0d2c3598b41002225f42c0401b80322eec00b87f7001e249400d80371682290c17982170149006e21a83888023000430b80110a99005e33080008027028c10a8550801f2f7c00c800100260bec00785d3049219d2007c001001e185c484400f80322f7c000802309d207c419f800100322f7c00989210b6616fc17d892f091202ac0078249053205a41d684a90065004e5ef80010032008c27483ff0fee2f7c0008019099219842e98617030a044c33a86b7022a00465a08a40801f2f7c00c84c9093a117c00b400d803200d2003c04d0dca01e4556850d013e001a004cbdf035606b40084001803200040468bdc80032f7c004800d0002003c0c98148801f25f45a0800f16620d5c3fd87f705b5003e00c80010012003c0a887950026138c1ea80b3119d004e00c8001001205443ca801c801f2d0400f8bdb00162e1455f80b10cde1aec21d400980122f6c146800f05b600241c48bdb051a003c00981ad0021003e000801b0412007c5ed886b00522eec037808112422b342ff81550aba149c295897d071215fc2bd878d00421832004c001003e2f6c00480b502aa003c0378081159a17fc2ae87f70a562cc44be85c70e21003e3c58bdb003e002405a8389004d00265dd80c4800f0a2405c4005803200b4193806080030064007803b17be2eec002800102ae001c16d81930039001600c800f000a268c7a680031c7200946fe824d001200bc6f582350d7e1fc40ca8bbb1cf22c0402c803b15f62be47c08bb3176e329c7e68b41018e007c5ed800b10ae2c8c7df805706a6055c003802b0032007c5ed85ff16b6016c06687eb010500ae058886d0056015405f8f5f00322f6c005801f01622a0c4d18bdf098a2bec57c8bbb168202dc066803105fa1ac404d83e30e8a09dc217898f02f100ee002800f194e01c435d402f800a0e2200ac0f901ea2b2424a400f800a0e2400c800517be25f40ab802f0f2a011400a88c1001d005600c80031c7200946fe8195049a00246f582350d7e1fc4781861d000a00bc5ed80c7003e02d40ab879500a63d345ef8e4d0dae3efc5a08043161e2c445658041017621d400a8019000a00945a08bdf00862c3c566822b018e00bc01d897d17b6007c05a81570bfe256c46e805b007d00560408e790fd600c401582411f023c0c24c80970a1a01fc00a80bc809703a40798b10808f25f45a08b0f162208ac5738acd0d620264417404581f203d40758ac907a2207c16d40438032031c002802517be00bc01d8bdb003e02d40ab879512fa2d04005820301ba21bc33a807d015217fc4ad88dd15ea00fe03980c1055200fc00c81570f2a064c09580b3119d00fe07888390032055c3d88095040e022c16380670be100ee17f86ba805f2d0417986ba805739340018e39001237f46f582350d7e1b5c5ed817101fa29846b280651af500960028bdb008a1f1200ac1e70141003e00c84c50482007400a8496800b00643e681a5000a2f7c00780470021003e5ef8005001e00440d5803a803b006401881ec801f00145ef8bdb001e21ac0098010801f00145ef800f0356004600c84c50482233c3658392801f07dc00c8bdb17be03c400580c7015e2b3400f80a716fa17fc0018005001a0eac16d82e305f2003c0088019006100460f68201029e05b4131802b0b6202b415e8599041a12e40f280fb16860c52007c019001a01ec1d58bdb01e2002c0578acd003e029c2ff83670ed6003c00c897d05c60be45ed800b0402053c0b6852b02ca09c41d782c700bd003e01881ec801b006400f8bdb001619bc00681990075003601780a7015e17fc56681570186022c03b4005800a00745ef80190022003c006837b0342034c3c6401d803200140d68bdf06f6007400280ed04a62eec00c800517be0dec077841f095206b407682530d6e2f6c078801f00a22d043db831502da021200ec56701a61e32002cbdf003206b43db80c717b60034008805d003e002c0028b850161001600c803f004a06b40218005094e007414581f0800b006401f804f17b606b407886b7018e0dec2628b41062a05b4006801100ba002c02580250f46010c00f830f165e00140d680430662253c0478207077d023e1ff81011209001637e834f01ca188434b809303e215d4002808f03e500fe0d68bdb01e200641b880c7098a0dec18781ad0ace00fc597834f12aa00345ed800b05ae253c1988043002201745a080c90a120efc10380210af62412064cbdb015a040c08386fb0dea1acc17a86e902350176435805c818f00640468bdc802f06d400c40138026005c02e401f809a055c00f4045808a01d2061c19903b9028e6fe85510dae00242a186bf1af608d42cd8dea80432f6c005820703c2059200ec021003a0cac09b404581460112040c0a3010101f6051807c8053) (q (ReplayFast.packedGroup 2 0xc5ef801b009a00345dd801d0fee00545a080071e0625f41c48091009600f42c0899d133e0fec22e82030009001e008801b003200040078069003a01d43fb8bbb002a001c02680030036000400c801d0fee2eec03a8b4105e600540ab80691402002c43584e11242121438a829b00d614ac04982730ab6) (ReplayFast.packedGroup 1 0x6c1c2801b00022f7c00287f716822eec179800300d9001600d8b4117760cf400080088007))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x808400400a0000000800000000000040000a0008000001824200084000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x808400400a0000000800000000000040000a0008000001824200084000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x808400400a0000000800000000000040000a0008000001824200084000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [26, 31, 45, 50, 53, 59, 60, 87, 101, 103, 122, 175, 205, 207, 218, 230, 235, 243] 0x808400400a0000000800000000000040000a0008000001824200084000000 hsat ?_ (by rfl)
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 25 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 24) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 24 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j17.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 30 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 29 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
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
    exact (j16.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
    exact (j5.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]

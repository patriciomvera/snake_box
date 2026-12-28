import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1a631c61883)) (.fork (leaf 0x1b21842c857) (leaf 0xd159b244))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1e23b4728ad)) (.fork (leaf 0x16625c49883) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1b235c6a899)) (.fork (leaf 0x1e61dc39833) (leaf 0x105603262))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x420740c815)) (.fork (leaf 0x1d22e454889) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1a233c64851)) (.fork (leaf 0xd619c31823) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x112a23)) (.fork (leaf 0x1be2fc4f897) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1be35c6789f)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x138840))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xb155b2b4)) (leaf 0x1f22e45a8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1ba1742a84d) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1f63cc71873)) (.fork (leaf 0x1422644a889) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1f636c6985b)) (.fork (leaf 0xee1cc2b837) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xba1342580d) (leaf 0xde1ac33863)) (leaf 0x1e22c456891)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1aa34c62895)) (.fork (leaf 0xe21b43584d) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x10ca17) (leaf 0x85)) (.fork (leaf 0x1141a1) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1de3a4738a7)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x12c651278))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x11e88c)) (leaf 0x1822f45d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(prev h 0 3 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 6] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(forced h 1 1 (by decide))⟩,⟨(bitC h 15 1 3 (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ae324638c3)) (.fork (leaf 0x1b617c2d81b) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x2023c4768b1)) (.fork (leaf 0x3283504e09812a24842014) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1be3746d8cb)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1622b41882d)) (.fork (leaf 0x1da2b45582d) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0x10b115) (leaf 0x1b635469893)) (.fork (leaf 0xf21a433849) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x10ea1b)) (.fork (leaf 0x1c22844f891) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1e639c718c3)) (.fork (leaf 0x15226444809) (leaf 0x124e42274))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xb956b236)) (leaf 0x1f62fc5d8ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x19e32c4784f)) (.fork (leaf 0xfe17c2b81f) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x108139) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1fa3746a89d)) (.fork (leaf 0xfe1ec3585b) (leaf 0x115623444))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x17a2ec5a8b3)) (leaf 0x1722d4598a5)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xfe1bc2782f) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x16a2b452825) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x11318f) (leaf 0x133e604be))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0x120890)) (leaf 0x17a2d44e83d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 45 [47, 13, 109] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 106, 10] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 5 (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 2 5 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(bitC h 27 0 3 (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 90 [89, 92, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ca35462845)) (.fork (leaf 0x1b21642a849) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1aa2d44a893) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1b235c4c859)) (.fork (leaf 0x1e61cc31833) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xd212423809) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1622b45588d) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x1101d1)) (.fork (leaf 0x1ce1a433863) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x14622c41803) (leaf 0x1398c2))) (.fork (.fork (leaf 0xe615429813) (leaf 0xb5563234)) (leaf 0x17e2f45d8ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1de3446788f)) (.fork (leaf 0xc217c2b81f) (leaf 0x12789e))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1ba2844e88d) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1021e434839) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x17a2d44e895)) (leaf 0x1762d459833)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xe21bc3582f) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x5b036)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1ce38c53867)) (.fork (leaf 0x19e2444788b) (leaf 0x13065927a))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0x11f88e)) (leaf 0x1fa2f45d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(bitC h 39 1 1 (by decide))⟩,⟨(up h 51 [52, 49, 115] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 1 4 (by decide))⟩,(up h 93 [94, 95, 85] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1ce33c63847)) (.fork (leaf 0xba16c2a81d) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x720dc19827) (leaf 0x1ea3cc69873)) (.fork (leaf 0x32c3585b09812e24843016) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1f63746d85b)) (.fork (leaf 0x10c175) (leaf 0x10de14426))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xda1ac2684b)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1e635c69893)) (.fork (leaf 0xf61ac3184b) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1c22844e891) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1962ac45883) (leaf 0x128649276))) (.fork (.fork (leaf 0xb215422815) (leaf 0x11d80a)) (leaf 0x3e85e0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x1021842f821) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1f23dc798e7)) (.fork (leaf 0x14227c4b81f) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1f61ec3583b) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1ea3cc6a8d3)) (leaf 0x3d05c0b51642904a034)))) (.fork (.fork (.fork (.fork (leaf 0x2342682d01e03806c0900a) (leaf 0x1ee35c69897)) (.fork (leaf 0xf61d439833) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xae12423843) (leaf 0x15222414809)) (.fork (leaf 0x1622a453889) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1d239c728c9)) (.fork (leaf 0x1a224446889) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xcd593242)) (leaf 0x1161bf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 19] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(low h 75 [76, 73, 67, 91, 107, 11] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(bitC h 57 0 5 (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 45, 77] (by decide)),(up h 107 [105, 123, 75] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 8 3 (by decide))⟩,(bitC h 30 1 4 (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1ca324628c3)) (.fork (leaf 0x1b21642b819) (leaf 0x123816))) (.fork (.fork (leaf 0x820c417811) (leaf 0x10e1ed)) (.fork (leaf 0x16a2644a893) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1f23646b8c9)) (.fork (leaf 0x1e61ec39853) (leaf 0x106e06262))) (.fork (.fork (leaf 0x109147) (leaf 0xbe15c0f817)) (.fork (leaf 0x3543a8570ac1562884502a) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1e234467851)) (.fork (leaf 0xe61ac31823) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x2023e47a8b9)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x248290320340580a012804) (leaf 0x116a2b)) (.fork (leaf 0x1021fc3783f) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xae15429813) (leaf 0xb355f2bc)) (leaf 0x1f22e45a839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1a233c658c7)) (.fork (leaf 0xc217c2d857) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1b22844c889) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x1ee1dc33857) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x2023f44087d)) (leaf 0x10e1b1)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ba35462855)) (.fork (leaf 0xda1ac2682d) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x4f01e)) (.fork (leaf 0x1662ac51883) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1ee3a473867)) (.fork (leaf 0x11318d) (leaf 0x13d84a))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xc3d802fe)) (leaf 0x17a2ec5a83d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(bitC h 53 1 0 (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(low h 85 [86, 87, 81, 69, 117, 21] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [20, 22, 26, 2, 50, 82] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(prev h 0 7 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 103 [104, 101, 99] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,(bitC h 23 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(bitC h 5 1 3 (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 5 5 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1ae33c638c3)) (.fork (leaf 0x1b61ec2d81b) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1ee3d4798d3)) (.fork (leaf 0x1ae2644b893) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1f63746d8d3)) (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x20230440841)) (.fork (leaf 0x1da2f45682d) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1b635c698c3)) (.fork (leaf 0xf61b43584b) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1822844e899) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x15623445883) (leaf 0x126645274))) (.fork (.fork (leaf 0xea1742c855) (leaf 0xbc5712e0)) (leaf 0x1762cc5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1de37c6784f)) (.fork (leaf 0x10815f) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x10f1dd)) (.fork (leaf 0xf61cc2d83b) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1de39c678c7)) (leaf 0x1722d452895)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1b235c4b857)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x1308b0))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x14620c11803)) (.fork (leaf 0x10d1a7) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x16224447889) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xcb58f240)) (leaf 0x17e2ec4f83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 45 [61, 13, 109] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(prev h 3 4 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(bitC h 46 0 3 (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(bitC h 45 1 1 (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(bitC h 18 1 0 (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 7 6 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1131c5)) (.fork (leaf 0x1b61ec2e85b) (leaf 0x124818))) (.fork (.fork (leaf 0x104131) (leaf 0x2023c4778d1)) (.fork (leaf 0x1aa2d44e895) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1f23646a899)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xb214424809) (leaf 0x14227c1081f)) (.fork (leaf 0x15a2ac5288d) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a03403005409004) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1ce19c31847) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x10213d) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1c22844f89d) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1ce39471863)) (.fork (leaf 0x18628c41803) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x11b806)) (leaf 0x1f62f45d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x19e32c6384f)) (.fork (leaf 0xfe17c2d84f) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1ba2744a88d) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1ba36c6a89d)) (.fork (leaf 0xfa1ec3983b) (leaf 0x114621440))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x17a2d4568a5)) (leaf 0x1e62ec59893)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xfe1bc3582f) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x2102202402803004)) (.fork (leaf 0x16a2b4548a5) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ee39c63867)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0xc758730c)) (leaf 0x1822f45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(bitC h 33 1 3 (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(bitC h 23 0 1 (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 2, 26, 42, 74] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(bitC h 29 0 0 (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(prev h 6 5 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1b232462889)) (.fork (leaf 0xc21742a84d) (leaf 0x12681c))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x13225c4a889) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1be36c6585b)) (.fork (leaf 0xfe1dc39857) (leaf 0x1348b8))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xb215c2a853)) (.fork (leaf 0x1e22c4568a9) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x10d1d3)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x2023fc60881)) (.fork (leaf 0x340380600a113826048020) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x15a2744688b) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xc05792f0)) (leaf 0x2f85e0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1021842c821) (leaf 0x129822))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x17e2844f81f) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1be36c6b89f)) (.fork (leaf 0x104a07) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xc214426811) (leaf 0x1d239c728e3)) (leaf 0x3d05e0b816a2c852094)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1e61d439833) (leaf 0x103e00260))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x13a2340e80d)) (.fork (leaf 0x1722a452889) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1f23a473869)) (.fork (leaf 0x340580a012223846010) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xcf597242)) (leaf 0x202304588a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(bitC h 40 1 0 (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(low h 80 [78, 76, 72, 96, 112, 16] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(prev h 4 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 8 7 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1c634c61883)) (.fork (leaf 0x1b21642b849) (leaf 0xd259d338))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x1da3945686d)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1c23646b899)) (.fork (leaf 0x1e61ec39863) (leaf 0x105e04406))) (.fork (.fork (leaf 0x101147) (leaf 0x13a2540e815)) (.fork (leaf 0x1762b4558a3) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1c234467851)) (.fork (leaf 0xe619c31823) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x2023e47b8e9)) (.fork (leaf 0x17e27c4781f) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1021fc3d85f) (leaf 0x11de34270))) (.fork (.fork (leaf 0xae15429843) (leaf 0xb255d2b8)) (leaf 0x1f22e45a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182301601c02003405004) (leaf 0x1b633c6588b)) (.fork (leaf 0xfa1742681d) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1e638c69873)) (.fork (leaf 0x1b22644a889) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0xfe1dc2b837) (leaf 0x11161b268))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x2023c440871)) (leaf 0x1e22c456831)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1aa34c4a855)) (.fork (leaf 0xfa1b43584d) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x87)) (.fork (leaf 0x15629451883) (leaf 0x14d8ea)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x10e18d) (leaf 0x12d653278))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xc357f23c)) (leaf 0x17a2ec5a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(prev h 0 5 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 22, 70] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 5 4 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1ce33c648c7)) (.fork (leaf 0x1b616c2981b) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x2023c4688b1)) (.fork (leaf 0x10f195) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1be3746d85b)) (.fork (leaf 0xfa1d439855) (leaf 0x10c611266))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xee1cc1b833)) (.fork (leaf 0x15a2944682d) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1e6354698c3)) (.fork (leaf 0xde1b435863) (leaf 0x12c828))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x2023f47d8dd)) (.fork (leaf 0x1822844f821) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x1922a444809) (leaf 0x125643484))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xba56d236)) (leaf 0x1f62fc5d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x19e31c4784f)) (.fork (leaf 0xfe17c2781f) (leaf 0x1288a0))) (.fork (.fork (leaf 0x7a0ec1981b) (leaf 0x1f23d4728d5)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x3b83f0700dd1a83304e05c)) (.fork (leaf 0xf61cc3585b) (leaf 0x1368bc))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1f63cc5d8b3)) (leaf 0x16a2cc52895)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1ee3646b897)) (.fork (leaf 0x1021c437851) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x11620c05803)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x12223c46889) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0xca58d240)) (leaf 0x1822fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(inc h 2 7 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 13] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(low h 110 [112, 106, 102, 126, 78, 46] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(inc h 7 4 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x10e1c5)) (.fork (leaf 0x1b617c2e85b) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1de39c6786f)) (.fork (leaf 0x1aa2744c895) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1c23646a859)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x10960b414))) (.fork (.fork (leaf 0xb212422809) (leaf 0xf616c1d81b)) (.fork (leaf 0x1622b45582d) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1ce1bc33863) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x2782f03e04007a0d01601c) (leaf 0x1fe3ec798db)) (.fork (leaf 0x14227c4e891) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x1ce394718c3)) (.fork (leaf 0x14624c41803) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xb6565234)) (leaf 0x1f62f45d8ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1a233c4784f)) (.fork (leaf 0xfe17c2d857) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1ba2f45089d) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1c23746d89d)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x1ea3545a895)) (leaf 0x1e62d459893)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xde1ac3382f) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xc611421803) (leaf 0x6a054)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ee3bc73867)) (.fork (leaf 0x19e27c4788b) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xc6d8623e)) (leaf 0x1822f45a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(bitC h 33 1 0 (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 86 [85, 88, 22] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(low h 30 [32, 26, 22, 14, 62, 94] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(inc h 1 6 (by decide))⟩,(up h 93 [94, 85, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(inc h 6 4 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1d232463889)) (.fork (leaf 0xba16c2681d) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xee0e41b833) (leaf 0x1f63dc79873)) (.fork (leaf 0x110197) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x7e0840f81b) (leaf 0x1be36c6985b)) (.fork (leaf 0xf21dc39837) (leaf 0x10e615428))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xf61ac2d84b)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1e636c69893)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x2023fc78881)) (.fork (leaf 0x1822844e821) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x13a2444688b) (leaf 0x12964b276))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xbf57723a)) (leaf 0x3e85f0bc1762c84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1021842e851) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x14227c4781f) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x102121) (leaf 0x1c237c6789f)) (.fork (leaf 0x102a03) (leaf 0x1378be))) (.fork (.fork (leaf 0xc214426849) (leaf 0x1ee3cc6b8d3)) (leaf 0x3d05e0b816a2c852034)))) (.fork (.fork (.fork (.fork (leaf 0x10311b) (leaf 0x1ae34c4b857)) (.fork (leaf 0xea1cc31833) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1d22a453889) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1d239c72869)) (.fork (leaf 0x1a228448889) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xce595242)) (leaf 0x2023045f8b9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 59] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 31] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(inc h 4 3 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 0 (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 1 (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(inc h 8 5 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1ca31461845)) (.fork (leaf 0x1b21842c855) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x1131ed)) (.fork (leaf 0x16a2744a893) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1f23646b899)) (.fork (leaf 0xe618c29833) (leaf 0x132834))) (.fork (.fork (leaf 0xa212423809) (leaf 0xee15c1b817)) (.fork (leaf 0x10f1ab) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x3a03c0700d119832048050)) (.fork (leaf 0x2c4388390660c818c21022) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x2482901a02c05009411004) (leaf 0x2023846e8a1)) (.fork (leaf 0x2022043e861) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xb4561234)) (leaf 0x1101b9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1a233c6388f)) (.fork (leaf 0xc217c2d81f) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x1021e43a859) (leaf 0x13583a))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x17a2b44e88d)) (leaf 0x1762d459893)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ba3544a855)) (.fork (leaf 0xfa1b42682d) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x5702e)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1de39c71867)) (.fork (leaf 0x11718d) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xc4d82302)) (leaf 0x1fa2f45d8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 98 [97, 114, 34] (by decide))⟩,⟨(up h 44 [42, 48, 108] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(bitC h 53 1 3 (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(bitC h 20 1 1 (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(low h 104 [102, 100, 112, 120, 72, 40] (by decide))⟩,⟨(low h 49 [50, 51, 57, 33, 17, 113] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 26, 2, 82] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 64 [62, 48, 128] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 1 2 (by decide))⟩,(bitC h 27 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(filled h 22 (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(bitC h 5 1 5 (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(prev h 5 7 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ce35c638c3)) (.fork (leaf 0xc21742d84d) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x108133) (leaf 0x1f63d4798e3)) (.fork (leaf 0x1ae27c4b893) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1f63746d8cb)) (.fork (leaf 0x103175) (leaf 0x10d613424))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xbe15c27847)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1b635c69893)) (.fork (leaf 0xde1ac3184b) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1422744c821) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x15623c45883) (leaf 0x13b846))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xbd5732e4)) (leaf 0x1f62ec5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1de33c4784f)) (.fork (leaf 0x1021842f859) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1181dd)) (.fork (leaf 0xf61ac2d83b) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1be36c678cb)) (leaf 0x3d05e0b816a2904a034)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1ae34c63897)) (.fork (leaf 0xee1d439863) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x10c145) (leaf 0x12222408809)) (.fork (leaf 0x1171a7) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1e23a4738e5)) (.fork (leaf 0x14224446889) (leaf 0x13666527e))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x121812)) (leaf 0x10d1bf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(bitC h 24 0 3 (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 109 [110, 101, 125] (by decide))⟩,⟨(bitC h 57 0 1 (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(prev h 3 6 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(bitC h 45 1 5 (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(bitC h 18 1 5 (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(pinD h 8 0 (by decide))⟩,(bitC h 30 1 0 (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1181c5)) (.fork (leaf 0x1b617c2d853) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x2023c4768e9)) (.fork (leaf 0x1aa2d44a815) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1b23544c859)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x7e0dc17827)) (.fork (leaf 0x1da2b45588d) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0x2282501a01c03005409004) (leaf 0x1b6354698c3)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x10813d) (leaf 0x1f63cc6d87b)) (.fork (leaf 0x14227c4c821) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1e6394718a3)) (.fork (leaf 0x15224444809) (leaf 0x13a844))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0xb8569236)) (leaf 0x1f62fc5d8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1de33c6588f)) (.fork (leaf 0xfe17c2b84f) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x102139) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1ba2744a81d) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1fa3746d89d)) (.fork (leaf 0xfa1ec3583b) (leaf 0x114e22442))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x1ea3945a8a5)) (leaf 0x10d1b3)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1de1bc3582f) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x2402803004003004)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ce31c53867)) (.fork (leaf 0x11018f) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0xc8589310)) (leaf 0x1fa2f45a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(bitC h 33 1 5 (by decide))⟩,⟨(up h 45 [47, 41, 109] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 86 [85, 70, 118] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 26, 74] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(bitC h 29 0 3 (by decide)),(up h 125 [121, 109, 61] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(inc h 2 3 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(bitC h 27 0 0 (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(bitC h 24 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 55 [53, 23, 119] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(prev h 6 7 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1b234464889)) (.fork (leaf 0xfa1742a84d) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1722644b889) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x1f636c698cb)) (.fork (leaf 0xee1cc33857) (leaf 0x110619268))) (.fork (.fork (leaf 0xba1442684b) (leaf 0xee1cc2b853)) (.fork (leaf 0x1822c456891) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ea3646a8d3)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x20238460881)) (.fork (leaf 0x10e1a1) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x15a2744680d) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xc157b2f4)) (leaf 0x1822f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1c2344678c9)) (.fork (leaf 0xe61ac33863) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x3ec3f87c0f71e43585b076)) (.fork (leaf 0x17e27c4b88f) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1be36c6789f)) (.fork (leaf 0x1021f43a83d) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xe214426811) (leaf 0x1ee3cc738e3)) (leaf 0x1822e45a899)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xee1cc31853) (leaf 0x131832))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1722c454889) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1d239c54869)) (.fork (leaf 0x16625449883) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x122894)) (leaf 0x19631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 46] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 106 [105, 108, 122] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(bitC h 15 1 0 (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(prev h 4 7 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(low h 123 [124, 121, 127, 107, 91, 59] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1a632c61883)) (.fork (leaf 0xf21642b849) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x820c417829) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1a625c49883) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1b235c6a859)) (.fork (leaf 0xf61cc31833) (leaf 0x105e04262))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0xba1540e815)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1c234467891)) (.fork (leaf 0xe619c31843) (leaf 0xeadce252))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1181f7)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1021fc3d86f) (leaf 0x1388c0))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xb1d5c2b6)) (leaf 0x1722d454839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1b633c658c3)) (.fork (leaf 0xfa1742a81d) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1f63cc59873)) (.fork (leaf 0x1722644a889) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1f636c6585b)) (.fork (leaf 0x1ee1dc39837) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xa21342280d) (leaf 0xf61cc35863)) (leaf 0x1622b448831)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1aa34c62855)) (.fork (leaf 0xe21b43582d) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x7)) (.fork (leaf 0x14e29451883) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1de3a473867)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xc2d7e23c)) (leaf 0x17a2ec5a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(bitC h 58 1 5 (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(prev h 0 4 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 5 3 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1ce324638c3)) (.fork (leaf 0x1b61ec2d853) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x2023c4748d1)) (.fork (leaf 0x10e195) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1f637c6e8db)) (.fork (leaf 0xf21d439855) (leaf 0x1338b6))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1da2c45682d) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1b635469853)) (.fork (leaf 0x1d21a433849) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x110a1f)) (.fork (leaf 0x14227c48821) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1e639c718a3)) (.fork (leaf 0x19226444809) (leaf 0x125643274))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xb9d6c236)) (leaf 0x17e2ec5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10410f) (leaf 0x1be33c6388f)) (.fork (leaf 0x1be17c2b81f) (leaf 0x128820))) (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1ba3544e85d)) (.fork (leaf 0xfe1ec3583b) (leaf 0x13683c))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x1ea3cc5a8b3)) (leaf 0x1722d459895)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1b235c63857)) (.fork (leaf 0x108a0f) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1ca2d452825) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x11518f) (leaf 0x13466127c))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0xc9d8c240)) (leaf 0x1fa2f45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 109 [110, 111, 125] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(inc h 2 6 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 1 (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 13] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 90 [89, 92, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(inc h 7 3 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x388350660c818a30842044)) (.fork (leaf 0x1b21e42c855) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x16a2744c895) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1c23646a899)) (.fork (leaf 0x1e61cc29833) (leaf 0x10960b264))) (.fork (.fork (leaf 0xa212422809) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1da2c4568ab) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1151d1)) (.fork (leaf 0xd219c23827) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x14227c4e899) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x1e639c728e3)) (.fork (leaf 0x18622c41803) (leaf 0x12163b272))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xb5d64234)) (leaf 0x17e2f45d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1de3446784f)) (.fork (leaf 0xbe16c2b84f) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1422744681d) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1021e42c839) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1ba3544e895)) (leaf 0x1e62d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xde1ac3384f) (leaf 0x12f82e))) (.fork (.fork (leaf 0x9611421803) (leaf 0x5d03a)) (.fork (leaf 0x16a2b4528a3) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x19e27c4888f) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0xc658523e)) (leaf 0x17a2ec4e83d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩,⟨(up h 44 [42, 60, 108] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 86 [85, 88, 118] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(bitC h 39 1 4 (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(inc h 1 5 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(inc h 6 3 (by decide))⟩,(up h 94 [93, 78, 30] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x19231c62889)) (.fork (leaf 0xfa1742d84d) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x720dc19817) (leaf 0x1ea3cc59873)) (.fork (leaf 0x10d197) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x1f637c6d8d3)) (.fork (leaf 0xf21dc39857) (leaf 0x10e615266))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xde1ac2784b)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1e636c698c3)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x12d82a))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x2023fc7e881)) (.fork (leaf 0x14227448821) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x11d88a)) (leaf 0x3e85f0bc1762a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1021842e859) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1f23dc738d7)) (.fork (leaf 0x17e2844f88f) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x240280300400420780c010) (leaf 0x1c237c6b89f)) (.fork (leaf 0x2f43e83f07c0f61c82d03a) (leaf 0x13783e))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1be36c6b8d3)) (leaf 0x3d05e0b816a2c84a034)))) (.fork (.fork (.fork (.fork (leaf 0x10111b) (leaf 0x1ee35c69857)) (.fork (leaf 0x1e61ec3a873) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xce12423843) (leaf 0x19222424809)) (.fork (leaf 0x1722a453889) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1d239c728a9)) (.fork (leaf 0x16228448889) (leaf 0x13766727e))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xcdd94242)) (leaf 0x118a2f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 11] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [15, 12, 8, 32, 48, 80] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(low h 61 [62, 63, 57, 45, 29, 125] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 0 (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 8 4 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1ca354628c3)) (.fork (leaf 0xc21642a849) (leaf 0x123896))) (.fork (.fork (leaf 0x1621041882f) (leaf 0x10f1ed)) (.fork (leaf 0x1aa2644a893) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1b235c64859)) (.fork (leaf 0x1e61ec39833) (leaf 0x107607262))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x13e25c0f817)) (.fork (leaf 0x10d1ab) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1a233c48851)) (.fork (leaf 0x1c61cc35863) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x2023e4748b9)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x2023846e8d1)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x11f637270))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x11a804)) (leaf 0x3703e0600b916c2a04c038))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1a233c6588f)) (.fork (leaf 0xc217c2d84f) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1b22e44c889) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x2023fc4087f)) (leaf 0x1762d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ea3746a855)) (.fork (leaf 0x1da1b43584d) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x5602c)) (.fork (leaf 0x1c62cc51883) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1d239c638a7)) (.fork (leaf 0x11518d) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xc4581300)) (leaf 0x17a2ec5689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 88] (by decide)),(bitC h 53 1 1 (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(bitC h 20 1 0 (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 49 [53, 57, 113] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(pinD h 1 0 (by decide))⟩,(low h 92 [91, 96, 84, 76, 124, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(bitC h 5 1 4 (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 5 6 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1ce33c638c3)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x2642c83903a0680cc11012) (leaf 0x1ee3d479873)) (.fork (leaf 0x1ae27c4c897) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1ba36c6985b)) (.fork (leaf 0x2e83d03e0780ea1c832034) (leaf 0x10d613266))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xba15426845)) (.fork (leaf 0x1da2b44682d) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xf61bc35863) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1c22844e899) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1d2394628a5)) (.fork (leaf 0x19623445883) (leaf 0x126e46274))) (.fork (.fork (leaf 0xba1642a815) (leaf 0xbcd722e2)) (leaf 0x1f62ec5983b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1be33c4784f)) (.fork (leaf 0x10aa13) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1141dd)) (.fork (leaf 0x1f61ec3983b) (leaf 0x11762744c))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1ee39c6b8c7)) (leaf 0x1ea2e45a895)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1be35c698c7)) (.fork (leaf 0xf61dc3a873) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x18620c21803)) (.fork (leaf 0x1101a7) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1a224447889) (leaf 0x13f84e))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xcbd9031e)) (leaf 0x37c3f8600bf16c2b84f03e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(low h 25 [26, 29, 17, 9, 57, 89] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(low h 58 [57, 60, 62, 50, 26, 122] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(prev h 3 5 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(conC h 4 (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(bitC h 45 1 3 (by decide))⟩,⟨(up h 61 [57, 29, 125] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(prev h 7 7 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1151c5)) (.fork (leaf 0x1b61742d81b) (leaf 0x124898))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x2023c4778b1)) (.fork (leaf 0x16a2744a815) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1f23646a859)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xd216424809) (leaf 0x15a29416825)) (.fork (leaf 0x15a2ac5282d) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x1ae35469893)) (.fork (leaf 0x1ce19c31827) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x10313d) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x14227c4e821) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1e6394718c3)) (.fork (leaf 0x13224444809) (leaf 0x12363f272))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xb7d68236)) (leaf 0x17e2ec598ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1be33c6588f)) (.fork (leaf 0xbe16c2781f) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x2702e03c0400720d014018) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x13a2544681d) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1ba36c6a85d)) (.fork (leaf 0xfa1ec3585b) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x1da394568a5)) (leaf 0x3642e85b0b416628849032)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xde1ac2782f) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x610a212422843084)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1ee39c53867)) (.fork (leaf 0x10d18f) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0xc7d8830e)) (leaf 0x17a2d45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(bitC h 33 1 4 (by decide))⟩,⟨(up h 45 [46, 13, 109] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(bitC h 29 0 1 (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 2 2 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(low h 28 [26, 32, 20, 12, 60, 92] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(low h 89 [90, 91, 93, 81, 73, 25] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(prev h 6 6 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1d232462889)) (.fork (leaf 0xc21742681d) (leaf 0x12689c))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1422644b889) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1f637c6d85b)) (.fork (leaf 0xfe1dc39837) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xa213425845) (leaf 0xea1cc2a853)) (.fork (leaf 0x1622b454831) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1b2354698c5)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x2023c460881)) (.fork (leaf 0x340380600a113c26048020) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x15a2744888d) (leaf 0x13c848))) (.fork (.fork (leaf 0xea15422815) (leaf 0xc0d7a2f2)) (leaf 0x3e85f0bc1762c85509a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x1298a2))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1be2844f81f) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1021f43a86d) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x1ea3cc728e3)) (leaf 0x1822e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1e61ec3b873) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xda1341680d)) (.fork (leaf 0x1d22a452889) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1d239c64869)) (.fork (leaf 0x12e25449883) (leaf 0x13866927e))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x122814)) (leaf 0x3045f0bc1702c050040))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(low h 80 [79, 76, 72, 96, 112, 16] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(prev h 4 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(pinD h 9 0 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1b21e42c857) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x1620c417829) (leaf 0x3d83f0780ed1d43305606c)) (.fork (leaf 0x13a2644a893) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1c23646b859)) (.fork (leaf 0xf61cc29833) (leaf 0x106605262))) (.fork (.fork (leaf 0x107147) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1762b45588b) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1e234467891)) (.fork (leaf 0xe61ac31843) (leaf 0x12a824))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1021fc3785f) (leaf 0x11e635270))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xb2d5e2ba)) (leaf 0x1722d44c839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x1b633c6584b)) (.fork (leaf 0x1ba1742681d) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1e634c59873)) (.fork (leaf 0x1722844c889) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0xee19c2b837) (leaf 0x11161b434))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x2023e440879)) (leaf 0x3603c0600b115c2a048030)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ba35462895)) (.fork (leaf 0xfa1b43582d) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x4e01c)) (.fork (leaf 0x15629c51883) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x10f18d) (leaf 0x12de54278))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xc357f2fc)) (leaf 0x1fa2f45d8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 88] (by decide)),(low h 118 [117, 120, 126, 102, 86, 54] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(prev h 0 6 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(up h 101 [103, 109, 37] (by decide))⟩,⟨(up h 46 [38, 14, 110] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,(low h 88 [87, 84, 96, 72, 120, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 5 4 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1b616c2581b) (leaf 0x12589a))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x13e2644b893) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1ba36c698cb)) (.fork (leaf 0x1ea1d439855) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xd613425843) (leaf 0xf61cc1d833)) (.fork (leaf 0x1da2b45282d) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1e635469893)) (.fork (leaf 0xf61bc3686b) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x2023f4768dd)) (.fork (leaf 0x1c22844f821) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1da3a4728c5)) (.fork (leaf 0x11e23445883) (leaf 0x125e44274))) (.fork (.fork (leaf 0xba1642a845) (leaf 0xbbd702de)) (leaf 0x1f62ec598ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1de37c6788f)) (.fork (leaf 0x2bc3783f0600be1682701e) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1f23d4728b5)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x10e1dd)) (.fork (leaf 0xf61cc3583b) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x1ea3946a8c5)) (leaf 0x1ea2d459895)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1ee3646b857)) (.fork (leaf 0x1021c436831) (leaf 0x130830))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x12620c09803)) (.fork (leaf 0x34c2d8570a814e28843026) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x14224447889) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xcad8e240)) (leaf 0x1fe2fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 109 [110, 105, 101] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(prev h 3 3 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(low h 47 [48, 45, 39, 63, 15, 111] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(bitC h 45 1 0 (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 90 [89, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 83 [84, 81, 87, 91, 67, 19] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 7 5 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x10f1c5)) (.fork (leaf 0x1b61742d853) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x2602c0380400620b014010) (leaf 0x114a27)) (.fork (leaf 0x1aa2d44c895) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1b235464859)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1422741081d)) (.fork (leaf 0x17a2b4558a5) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600a804) (leaf 0x1ae354698c3)) (.fork (leaf 0x1ce1dc33863) (leaf 0x12b826))) (.fork (.fork (leaf 0x2782f03e04007a0e81a01c) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1822844f89d) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x1ce394718a3)) (.fork (leaf 0x18624c41803) (leaf 0x12263d272))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xb6d66234)) (leaf 0x17a2ec5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x19e32c6388f)) (.fork (leaf 0xbe16c2b81f) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1ba2844e81d) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xfa1ec3986b) (leaf 0x11462126a))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x1be35c4f897)) (leaf 0x1e62ec598a3)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xfe1bc3584f) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x79072)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ee39c638a7)) (.fork (leaf 0x19e27c4780f) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xb215c23817) (leaf 0xc758723e)) (leaf 0x1822f45a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(up h 45 [46, 41, 109] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(low h 24 [22, 20, 32, 8, 56, 88] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 86 [85, 82, 94] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [12, 14, 2, 26, 42, 74] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(low h 30 [29, 32, 26, 14, 62, 94] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(inc h 1 7 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(inc h 6 5 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340680b) (leaf 0x1a232462889)) (.fork (leaf 0x1ba1742d81d) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x114197) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1f637c6d8cb)) (.fork (leaf 0xf21dc2b837) (leaf 0x134838))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1a233c2884f)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x3a43c86b0d41a630849052)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x2023fc70881)) (.fork (leaf 0x1c22844e821) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x15a2444688b) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xea1742a815) (leaf 0xbfd782ee)) (leaf 0x3e85f0bc1762c85503a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1021842c851) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1be2fc5089f) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x10317b) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1f63cc6d8d3)) (leaf 0x2f05c0b51642904a034)))) (.fork (.fork (.fork (.fork (leaf 0x10911b) (leaf 0x1ee35c4b857)) (.fork (leaf 0x1e61d439863) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xba1340e80d)) (.fork (leaf 0x1622a452889) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1e23a473869)) (.fork (leaf 0x1a22c448889) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xced96242)) (leaf 0x2023045f8b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 38, 70] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 109 [111, 101, 125] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(low h 105 [106, 107, 97, 121, 73, 41] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 10] (by decide)),(prev h 4 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(bitC h 60 0 1 (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 4 (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 8 6 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1ca354648c5)) (.fork (leaf 0xf21642a849) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x1161ed)) (.fork (leaf 0x1aa2744a893) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1f23646b859)) (.fork (leaf 0x1e61cc31853) (leaf 0x1328b4))) (.fork (.fork (leaf 0xb212423809) (leaf 0x4207c0e81b)) (.fork (leaf 0x1161ab) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x10e1d1)) (.fork (leaf 0x101163) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1fa3ec798db)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0x202384688a1)) (.fork (leaf 0x12622c41803) (leaf 0x139842))) (.fork (.fork (leaf 0xe615429843) (leaf 0xb4d62234)) (leaf 0x1161b9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1be3446788f)) (.fork (leaf 0xc217c2b84f) (leaf 0x12781e))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1ba2844e895) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x1021e43a839) (leaf 0x1358ba))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1be33c4f88f)) (leaf 0x1e62ec5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1aa3144a855)) (.fork (leaf 0x1da1b42682d) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x5a034)) (.fork (leaf 0x15a2a4528a3) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1ce38c63867)) (.fork (leaf 0x13e2444788b) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x11f80e)) (leaf 0x17a2ec5683d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(bitC h 53 1 4 (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(bitC h 20 1 4 (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(bitC h 39 1 0 (by decide))⟩,⟨(bitC h 48 0 0 (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 1 3 (by decide))⟩,(bitC h 27 1 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1ce35c678c7)) (.fork (leaf 0xba16c2a84d) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x7e0e41b833) (leaf 0x1f63d479873)) (.fork (leaf 0x32c3585b09e13025c43016) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1ba36c6585b)) (.fork (leaf 0x108175) (leaf 0x10de14266))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0xba16c2684b)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1e635c698c3)) (.fork (leaf 0xf61bc3584b) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x1822844e891) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x1da394628a5)) (.fork (leaf 0x19623c45883) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xbdd742e6)) (leaf 0x3e85f0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1021842f851) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1ea3945a875)) (.fork (leaf 0x14227c4b88f) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x1f61ec3585b) (leaf 0x11862926c))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1ba36c6a8d3)) (leaf 0x3d05e0b51642904a034)))) (.fork (.fork (.fork (.fork (leaf 0x2342682d03a03c0700d812) (leaf 0x1ae34c63857)) (.fork (leaf 0x1e61dc3a873) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1322240c809)) (.fork (leaf 0x15229c52889) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1f23a4738e5)) (.fork (leaf 0x16224446889) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x121892)) (leaf 0x1121bf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 31] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(low h 75 [76, 79, 67, 91, 107, 11] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(bitC h 57 0 3 (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(prev h 3 7 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 29, 45, 77] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(pinD h 8 1 (by decide))⟩,(bitC h 30 1 2 (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x19e324638c3)) (.fork (leaf 0x1b61ec2f85b) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x2023c4768d1)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1be3746d8d3)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xde19c17827)) (.fork (leaf 0x15a2ac4682d) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xe21a433849) (leaf 0xf15db256))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1f636c5d87b)) (.fork (leaf 0x1822844f891) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1e639471863)) (.fork (leaf 0x19224444809) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xb8d6a236)) (leaf 0x17e2ec5983b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x1de33c6584f)) (.fork (leaf 0xbe15c2781f) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x104139) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1ba2744681d) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1c23746a89d)) (.fork (leaf 0xfe1ec3986b) (leaf 0x11562326a))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x17a2ec568ab)) (leaf 0x10f1b3)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1b235c69857)) (.fork (leaf 0xde19c2782f) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x640a813024043084)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x11218f) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x1ae1dc2b853) (leaf 0x120810)) (leaf 0x17a2d45683d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 2 4 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(bitC h 27 0 1 (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(bitC h 24 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 107 [108, 105, 43] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 107] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1d234464889)) (.fork (leaf 0xba1542681d) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1f63cc718b3)) (.fork (leaf 0x1b22644b889) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1b634c6585b)) (.fork (leaf 0xee1cc33837) (leaf 0x110619430))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x20238440861)) (leaf 0x1822c456831)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ba354698c5)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x12e82c))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x5)) (.fork (leaf 0x1101a1) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x3183305609c1202344200c) (leaf 0x12be50278))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x11e80c)) (leaf 0x1822f45d8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1e2344678c9)) (.fork (leaf 0xd619c31843) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1111f7)) (.fork (leaf 0x13e25c4781f) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1021f43685d) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xb0d5a2b2)) (leaf 0x1822e45a839)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1e61dc39863) (leaf 0x1318b2))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xde13c1780f)) (.fork (leaf 0x1d22c454889) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1d239454869)) (.fork (leaf 0x1a625449883) (leaf 0x140850))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xd0d9a244)) (leaf 0x1a631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(forced h 1 0 (by decide))⟩,⟨(bitC h 15 1 1 (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(low h 70 [72, 66, 78, 86, 102, 6] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(bitC h 58 1 2 (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(prev h 0 2 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 9 3 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x4ec35486ab15c50a4e75a89f51d6d0a2e4b7897b15c5096669b82591a7109fe3a0873d15c509ee39f874515c509e6033813884ef3c0c2a58f0484e71f2c3d8426f9222242c09d426b959a076c26e81f1963a07c2134cced1a05099e4be895084cb2b340fa8b1f03b1098e4f18b6913cd0976327868a849f037c072868c82933b940a48ee683ef2b4c15481f6847b390c1fd8e4484730e1c28d42359c3a38ba119ce7d028e39fa115cf07045508b62718306842b0854788422b842a3c3a114c9ef13da2b8a113cac70f96199210dc64f0d19086656684db03b1085e4868ae2842b3c2c0a58f0c8427198c56341f795a6087c0ef41f583ea2b320f6c97d12910796414886e83c734dc1288d3883bf09dc56941a9959a06a426a817683930cb40e441dd87f20fd409c41db942a07660f78acc83af21cc5b4887683ab199c56341cf91fa073a0e9c95712a62b8a0e7c901027507363358ac683930c9c09a409181221dba0e2c48b14da07120e3cad10a8202cc11f41c5901e27c44da41c3912e226c09b41c18a4e1dba092c08f024906fe1c8838f0269060644a8180837b0dac1b8813883773cb479e417982f2366a0dcc1791b3106de0bc8d96836b05e46ca41b382f2364a0a8c151196106c60a88cae835f054465641ad82a232aa0d5c151195105660ac8ca2834f056465041a582b2327a0d0c159193906760ac8c9a82bb0574642419b82ba320a0ccc15d1901065e0ae8c7e832b057463e4193801631d20b5c16b184506460b58c20831f05ac60f418d82d630720adc15b180505860b08bf2831705845f8416382c62f920abc16317c5054e5ea815302ae2f1a0c4c1531785061e56085c2830b2b0c181409d957e0272022cabf0089060e4a38b6d129506064bb894482ff1a7c3508ae282fb04fc30888a10c0905ee6d688311b5d05e66c780011b2105de0f58acc82eb023c044402b869200ac1a841738e6a2d34399416597f62ff40afc61b159d02de05b8ad082bb31e40a08c7a82b3325c64c8155959a06ac5684151994a0514653414f98ca318c61c8b171875002e0058c5f189d002e0b9817502d630940b38c1702ca301c0b08bf902be05440aa815902ba053c0058f3b1e722e22005c00b172d053e0a78ba482bb05745d7415982b22ef20aac155179905460a88bdc82bf057c5f54175984e30da0b9c16b02ce056c6258c4d187230ec6138c33184630546018bfb160a2ff20a9c153176204f45d9415382a62ed20b5cc190286306a0b3c15b02ca30120adc16702d6056c0ab815317ae2f645e88bc5178e2f045da80bb176505ae0b18be682cf05845fa416582ca058c0af8be882cb05845fb416397be000c5f0416197da04fc5f7415f82a2056c5ed415182aa05445e5415582b205545dd415982ba05645d6415d82ba057c79c8f37170d057e0058b9482bb053c5d1415b82a2055c5e4415182aa05445dc415582b205545d5415982b2056c79b8f351709056e0058b9282b3053c5d0415782a2054c5db415182aa05445d4415582aa055c79a8f331705055e0058b9082ab053c5cf415382a22e9c0a981551e623cbc5bf415580162e320a9c14f173505460a881531e663cc45c0415380162e3a0a8cb9d029f2b0c5cc400b957e2e2a004c0091696002a0a6c0091692002a0a5c009168e002a0a4c009168a002a0a3c009167e002a003c0091652002a002c00515e6001a0a2c00515e2001a0a1c00515de001a001c00515da001a000c00115d6000a0a0c00115d2000a09fc00115ce000a09ec00115ca000a09dcac515822b7a09ccac3157e2b7209bcac1158a2b6a09acabf15862b62099caad001504c6543800a825f2894005412d9436002a094ca190015049e4c7800a82432634005411d9316002a08dc83f000d045e41d8006822b20dc0034113900a000a088c8010005043e3ff8002821b1ff4001410b8ff2002a084c7f70015041e3fa800a820b1c0400341038dfe001a07fc6fd000d03f6379800681f31bc400340f78d8e000a07ac64b000d03c6324800681d3191c00340e78c86001a072c641000d038e31e800681c318ec00340df8c72001a06ac5fd0005034e2fb800681a317d400340cf8be6001a065c5f1000d03262f78006818f17b400340c58bd6001a061c5e9000d03062f28006817f16b400140bd8b56000a05dc5a7000502e600385a5000902d600385a3000902c600385a1000902be003859f000902ae003859d000902a6003859b0009029e00185990001028e00185970001028600185930001026e001859100010266001858f0001025e2bf8008810f15f4004408589ce0022041c47900110206239800880ff11bc004407d88da002203cc319000901de18a800480eb0c4c002407385b60002038c2cb001101be163800880db0b14004406b85860022034c1bd0009019e0d9800480cb032c0024063818e0012030c0c50009017e061800480bb02f4002405b8176001202bc0b900090156043800080a30214000404f81060002024c07f0001010e03c8004807301dc002402b80e60012014c0710009009e0358004804b00ac0004023804e0002010c0250001007e0028023000d00760028021000d006e002801f000d0066002801d000d005e002801b000d00560028019000d004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x285c2e442df95461afa12fcaa31121011e2718046837715e412f409f8aea027a0a9c153073d05960a98c5502ca0b84635419d82a606740dd8c568293052416f42e385c60b7a1ccc14907310f8e171839887c33acc76143df9d663b021eeceb11d810f6e7498ea287b33a4c75043d79cc206da1e8ce411ca50f3e7208e50878338fc72843bf9c3a38c21dece1f1c5d0ee66fd8e0e876b37f470743ad9bfa38421d5c1af1bcd05e66af8178875335840bc43a79a6a352a1d2cd0b1a3d002e0058cfa8747002c67c439f98aa06720a9c39f02a630b21cfcc29188105ae78a816a83633c4c0b541a79e2a3c620cdcf131e3105860b08ce283130584670400b82c2002c6724163831233220b0c39f033606c40d3816302c2324a1cfc18919990e760c48cca82d73c5c0b542159e12085216fcef905bd0e6677b82de86073bd418143979de60c0a0a4cecf02910b8e766814885bb3b2416e41b99d8e06e20dbce6f036d06d673681b4846739ac11982e31ced08ce1198e8285fb37b4176c17b1bb106be6d581ae835b36a40d641a59b4e0692175cda3034105ee0d982eb05da36840bd8db085db0bb46df42eb85d637320bccd7102f1065e6b78196831b35b40c642ef9ad2062a0d9c39303660bbc6b382fd1aed0bbe1778d84872735441c8cd3b071f34941c2cd1106ff34041becceb05e3335c0d5c195198506766348164832b0b8417881ab033a322c633819485e332cc65a42e198a606ee6148c3c82af2f040ab4191977e055a0b5c1bb02d60644791416b82d63caa0ddc1bb05c2064479042e182d63ca20a4c1491dc60b8476c414982923bb216ec2dd1dc20b8476b42dd82923baa0dcc1b91dbe0b8476a41b982923ba20dbc1b705c639ea0dbc2331d0d06d60da82e31cf106d61198e84835f06bc0da817b1b7106d61768dc6835f0bac6ea41ad835a06bc0bd8db6835f0bb46e241ad85d6374a0d2c1a5035a05ec6da41ad85da370a0d2c2eb1ba106860d081a502f636ca0d2c2ed1b8106861758dce82f305e40d082fd1afd06861778d8c832f06e40cb82fd1af9065e1778d8a831b06dc0c682fd1af506361778d88831706d40c582fd1af1062e1778d86831306240d78163191e06920c4ccb3197105960b281ad0342065c6464165996632da0abc18d05ba05940c5815703120bc21bcc5bd00822b1a1bacedb142a3b721b9ce650882399a01bc033006e089a1b2c001108620ac40342c9827a0b220a0c1410d990a6609f80b301110a5e4f689ef05320a5a1b0c13f011e0e24044435f958e19945a981cc86bb2b3c3bb8b550ee903360a180cc86b31dcc56743578eee2b3a1a9c0070ff50d0e00088068297052c5464341800a21020a6c14d0b010cfe3318ac6867b199456343378f6a2b4a19ac7b115a50cc60aa8ac50dcd0cbe00185f88657051c4c8431f828a1c0a18ec13f0111048e0918ac6825704ac563402d827a00b218dc005063901ee001807a86330504366424384862b42122c24515a109061208ad0859f001c1674247848e2b4218bc14d155100260048ab0862b1dbc567427d84fa2b4a189c13f0c090c463dc8ad2861f1ecc56941998f5e2b4a0c7c0090b15058e0cc818f18da31bc0a78c4f18aa30fc6138162831f063c1878311031e309c0b18c411852063416e81650316055c1788189177e2be45e04311831e30ec61f8c2702c50c3e61c8c3f184e058a137ce4304de3912186c95903050c2e198833502690c2656681a302ed0c1e566819f03f207d2182c0090ac6162a178c2f117a50b7e16f8f0086070b7c77f418f831e316a0b2c16517fd0b7616e8c0c860337fc1b98e0080eb0d2403a834a85ff001409c42fd9aea064c6b942fb9a8e348c69542f986a22bdc1a642f783ba0bce1c1842f079907ce0f98acc855f23fc47d8ae283271fa456982af15a1059e09e85b282bb2b3c3bb415b9142227409b415987ee0fcc570415192922dbc4a2400b85e60bdc0a8815902c232540ae800b184e056c6178193029e310a005c193029e059c6238c5d001631da17bccb319790bce6688c8902c232440d381b1033732cc65d416183360bcc0c78c5d02c2059c62442f398e6063c62c8c4e831f05846228c2702c7054c615416182a6056c6184153831e0bcc17b816102c60bc40a942f782ca3002179c2dd181d0bc65e785d717a10bbe6c080071b050bb66dd80051b790bae6e488471b950b8e73889871ce50b867688a051da50b7e77e82b51df5064678e814d1e3d05ae79280091e4d059e0ad8c3502d60b740b38c1282b7064416f816502b50b7e16e8c1082cb2fec5fe8165012a2b1a11fc23f15a10b7660480b718150b6e6318c650d661ab409d42d99bf2382c7068dff1c0237cc59b8dea83df0e1417283cc83d716e43314067959a07ac03381ee85af04ec0a1813885ab21140f642d390fa0b32168c775159d0b36441813a8597046c08a89b4859316e42d942c782aa02dc11f42c5936e2d9c4dc42c38eda2b3a160c38106ee04e2129cad1048e08fc056813904a6093457042bf807a0e041a542bd815a04e215dcd371a721e24567424984922b4215bc51b15ad0ad65378ace85671a2c07082b18d2a04ea155c4c1098a2b82153c669158d0a8e06b80db02690a8624484870269038634580e10d110a7e0de834a85331abc3588ae2852f27cc4f789ed13e2)) (q (ReplayFast.packedGroup 6 0x27604a809c85fb0bac17e457b92b2252a2bcc2ab096d15de3c08ae28aeb39740da42138ad6084a2b9c059005904ae5638033025515be07681348ad70de41a44563882e26d22aec9f1104e278a2adcad70ad20ada091c12b1622048a1cec39d07b113f6724823389fa3964119455599ce09ec674424384862b422a9cac703aa2d341534103820604ea273c01d003605b456384ea898f0ba44db43e19d2a3a6475783e107c60854263822b072e139c16e4551881a20241a1454f9bfe2cdc700451b8a362b322a6c56b153e2b4a2a4c97d0d11151e4ac89508a87309c280453d80f204e2242cd2b1a81096627d848483c709640f18ae08a6f22a445681368a63003419680330a5914be01983488a5b04d4151802c8a5716e40b3452988821202293cd3709ee34e2290c34d16560d2a28fce4d1d7a397475681b50a3b13ec74e451b89b605da28ccb2b0791145e1f68b2d07d5145642183748a270f3458183c684e72b4c2168272828f051c5714415814202642898ad2812b025420a45138f8610b419a429f86460a7a288c82d0685143e21f84508a170ba440583c48a1337ac7048dd7071d08861108ad085631a4c158450785ce0d42282ca050e5d0d8605983608a07281419184b68a03053c6274481868e2cc41a743c387862ce41e2437592fa2512035c06f00d607621b9c145027506461ba8eaf07c2139c24040a586ea0dcc0c88e0d1c36381c05243d786ea1202171c37505c50e761b983d683730dd40dc423386e608ca175cc89073905ee24682ea82af3224246815702f637d20d2c48d034908766448157043a35620d6c48d03590eae24683aa831332240c441639912058a0cac157191206520b0cc8902c1062e644848d02ae062a0d0c157191212340d08e1685db055c64482ec85e332240ab82f089ff055c644821d1aa506ae64481570355067664481570339053e6448157029d0e9600583a487c70dd41f1414986ea05221ccc37507310b761ba82dc87b706441ed43d983220f620dac373036906de1b98e63036d13f60c88e8e89f7064474844f985f6343468b44f78f0e1e0c09d44f38276105c41289e480ef01dc09c44f19bfe0b5c70044ef86e200ec1a744eb98ca1a6c63141659c4608f40b244e995a609f6154827c89cf0a4c75e44e58b721f6c39744e382ae322466a81aa89bf0db41b78ae089bb173c2db816689ab08541cb822b098d134e131882f0452284c4ef44bf8f862b3a1d1c80b1365002e64483a309a6334c26784bf0015134e0c4800a899f080465f419193323a2a0abc15706f20642263cf1b02d512fe0b18160851b0a3418a404d809a00bc01644bd889210aa0afc15f0c320f2a25dcb51067912e634b869915c512d609d85d30565012e017804b005912ce01a802c891720ac09b40a59c3238b471d848a8117029404541df95a60aa40ef44b199ce083c67444af99aa06ca0b2ce2702a738dc724414f82a6053c0b244ab81260ff2254c00303b9129e6ef8df28947339c39d8ce889433ad44ff8eb68403339c1008ce88813390c2048e44893f1cec39a449d9d323aa224ccd370f0634e224bc98703ae174a245c3d107d20f5c72e83d9036a122a249c82b13c905b66328c6302d205b409c44919c56123e71d8e4c8117022c18e448d9b3a0ba46cf40c98e5e032439a448b87ba3a4424084859d3a120e7568ebc8823104409c448187c60b7410a8397033608ac0d8447f9a2e34aa23dc7430e5911e630b88dc88ef183418944758d222d5c34544738d2618ac34644718c5a0c4a237cac70c321f6c19f411b8276046c08a89b088db0344065833c81cf0c5407382d088d722244428ae288d32b1c349861303a9119e50289b888cb1504568446381b2037409a4461942a12da22fc95512ba08a2166c2cd0f061e1c22f42cd8efe1e1c3c48783059a2b8a22fc8870275116e50a84db10dd115e4068364819f26e420b80c7019e1cb2228c4c9007e0d22121c243163a09120b8ca15096d05be0b8816f15c111360cc8b5f066d111e05b8688888b2b8c1148a01136d10ee404881f068510de3f287e7045110ce070868b01a2105a216c7070e0a04da214c02b1409108e07180e90d19107e3828140883b2b1c30a869303a9106656389590c2a1a4c3e581d4822f26e408b89b2881b26544cb8136841326542064203840608240ee441793e227cc09d441582be2b1a209cad1048e2c3412441f1959a07c40ec411386520374089440d90160d92203c2a505722b82018c03101ba00b2202c335043e2b42201c225044604d2200c7e50f7a0cda1ffc1f903fa07721fec1f903fa04e2143c2a9050e0a021fbcad1033e09541214113806600b2088c1130222277a1f4ce4d04790e4e7128e388723380c70b438f9bb637ba177cddb1be90bae17782ea870b34f46a943819a7a35621bfcd131a4d0df66898d2c835706ac6814195832a337a17eccc519bd0bb60ca8cd88367331466c41a183160bf4702418b82f60bb46f8417b82f6062c0d081b31b4905ee0bd8ddc83170bc40c583931ad50bc610e83911aa9087610e838f1a7d087610e83851a51087610e837f1a2908760d5837d1a0906ae0ce82f119dd06760ca81ab19b505d609f8013037e05d20cac19d032a331a044c13f01ae023c10e808885af0e04440888b06ee0b5a1f3c7f30dd90e7e3f985cc85c3) (ReplayFast.packedGroup 6 0x2b1a11cc23915ad158e0588562852b162414a417b8d8e05ea361cc6518c61b0c0b6467f8b160dfc33f461d8c3a3ada366c9f30dca172230ac297065608a22cbc5c913d229ec16344ff89fe05ea1a0c23f00ba091a0e7c615039d08766918596839f073c20b83410275063610e818c8cd3105c4f44427884e19a231dc0bf026d188e158862305650e160bd8385057734dc69c82bb0c751b2e1e08e3b073a3934364c57509073a9474a8293090509a6134837c8d8f343427f4341904e203c1a044918c0612442ba415382a606d2362c0b70d19182e704860a8d3b3194631869d02d91ac6358817a8d8700142cd464b904a192a360cd37059a34e2313cd371a72095612a86268d7f27c441289e88d7b02e405780b509e51aee69b8d390a4e095c12a82fe835f06bc75646b786f20cfa35acdff110a3802358c38307091abe10f82388d5b37fc70085af0c29031e063833e8a13182c2a785088d5737cc34f46a99ab6065a29ec0430a791a8667886048a0f0dac283469f9c0e182a34ec1450b351a1e0bf84168d03182c6958e071a821a02342c05d00ca145a18dc36b06351a066f98d57031a377a33fc38104b10fc670583c10c060e7471583dd1c760fc233dc2691a3106164188184870709a41bf430387060af60ee82bc84570c0c11546799bc237ca33bce070c16389a33ac41713c90fc628f83d685b7001416d42bd87e20fb417a82bc8ce317146ef466b9aae0632334c41b0691199e1a88afb069d0bc6178817a89070f7428e848307ad198e7148e37047a3922330c1370baa059a32ac2b501cd193e3e18ace8c9b04dc0bac62d02e90e461c783908c97220430d4649886a0d22323c80f137919165678a6d0edd190e69b85f31a7119066ff846b1c010d7e2dd869506bd18fe2e9846d10e118f6412888110e118ee3bf8ae28c730ac41af463794e62b8a31ac221043e0cd2319c97d1299031e06381d48c631864536876e8c5f256419f46278be604e2004c9830011189605784b48c472d5c3484621828604ea2fec5fd03a9187e451894d12f918764fb89f915c5186e43a8b4f10f11856440813a8be322544bb894c872f0e5c11545a392b222542d0c979129909de44a89790af509662d0827704b10f8613b83e0832309dc0c840a58b4209dc05244e38be2309c27143d784ee0f5a1c8c5a10721055e2f88c270b46055a10ecc270be208721dfc5a1077d08d62d08234832b309c0ca42ed984e0bb2178cc270be20bc227fcc270be213fa0d5cc270be206aa0cecc270339053e613814e84d317c413443a58be20e92005c5f10016342c690421584ee0852115c2770455182e2d08e188c1317c468446058be2341a301c5a11c3518064c085ff8baa21ba2fec441069117ee08282c28bf3260423984b4820b03f408289e4834310d4228418b8be21684613818b07220bec0d044d584ee0e6426a45f78be2309c1768269099e06aa1c0c3810319117622e818e85f7153c6f5427784ee2b42102cd3105f5080e101820502b117d608282d08be7095c56845f199fa088467f44f99a4634bc27c43718d1619440b3403d807a0dc429045ef8a3a3ab22f6c843108a04da2f5c0b5015e105a297c43f0a5d17a61c2817a805f00bc290438981660e2404445e793e226d21f7c3ef161a0fc22f2cd3704aa34e22f1c4cb096d0d0e09b8537068516b66138c4f09d60672280cc270a01165e68c8d2b0b590886110859715a508e62a082388bc3162c6fb45df9a9e1eac6a645dd8e961d3409b45db8ace17322ecc7cb061d173e49b86888b9b132425b45cb806a0de439b45c993ca2dac4f345c79bfe0b0470045c5831a35046ab45c39bfe0dcc70045c1878a01841e6418d8b4606320bdc5a302f5065e2d181968753168c1d441798b4605e20c5c5a3031506862d181a08b7f04e40ee82e7079512ae1e683c905ce12aa1dec5230a4a16520a6c5250299077e569856703bd01460278051047d0b662178383085509666ef8df905b20eb470d83bd1c560f0471d839d1c9a0f742ba825907ad16f63e287ba89d313dc56741df95a613a458881de8b67339c3a18ce88b63126456745af9bfe222c70045ad9a8634341bf45ab899626c2081c0c902061cd22d4c9df16f227822d3c7bf0f9a2b8a2d2cacd055206a2106cac7041a2d3420e45a39aca16246b1416182c2335466e45a19c2a384c1c5459f936216765bc89b28b371a74351813a824b2b1c09a84630249166656b847c8b2f1d44567459583fe07ec57045938c1e0c4a2b6c56d0501164671d8ead1c9a15d428e458f8b76163a10bc905042d163e0618736841b2b1c30a8693054d0816102820d03b913ee533814a874f0e9c6918d2e891b0c3c2a68ad6886f0344062868e87b710dc21943d984522b8c53389b4836f06dc1ed41a5836e0f620c6c18d034906260c48cf482c3058467b43db89f60f6a0d7c4fb1d3d06b60d6848d035e37a22c6c1ad1bc9162e0d68de2836b397c0da456f81d615ba2c4c7df159d046e50280e70e6a0b4406980ff0235158e05585628aa3208c2a84587912a184423845058992141224bc453092d16163f286970d15115e4ca84568803100456941758e9a1844189400d801a05d22c1c8ad08e10dce44082c111160dca226c44d15a516063a58705063115fe3a686270c120c4a104c89d041115f62a682b5056d))) (q (q (ReplayFast.packedGroup 6 0x29f235bcac7087e2592022c3790089061e5638041030d181e3a586f4848b13d412244df8646137a029c053159913061908754831b06340d5c1ab0eb9110e3b18acc86df0c8c1b741d383a62b32212c6f315a50a462218290833306645694175913605d2208c4111c85106e00c80150961006e00f801b096109e60c9823e821b13dc12d40dd9c761a7c06340d58c0e1c5a03cc07901d603b456b82a0818f3a5436c407995ae2b4456980d512861094497841b108e1bf45af80dd0aa6031c19f83790e3e1c744cc87c7019e105c15a89b7058a0ba408686b70b820f141e6834f085a129402480790542008c0f8827909821d3456740dd81ba036415047c7890e12242318ac70d26154a37ecad31286210c42286fd159d1f0650084b88f7f1bf456947bd828a09ba3dcc023054103563de8acf0f722b4c06a874b0bd91ef63de87b915a62b3c3e18943066a1c1430685ec8f7b2b1c06e80d905422b5a36cce3307d2059436c47b981d603b41508ad68f6f2b4c21686fc834f03ac0d347b185621ec23dac0b50f5d18ee07b863a80af017c02b82408f670ba41e244119c8a102420847b191d623b434747af856204ec315868e85cb0b941e24797856a0b423cac2e913691e4e17485c0841707ec10581728f2304e41fe820f02e51e3e26485208ea72b3426d82a900a50c3e56987c50bba0cd2029c1f103e6014c3a9402783e6009c0bb4199861e2d840cc478d87f20f223c5c15502ed1dee2e0853d07991c0e29d8702848b2b3c15a84ed05861e1c122403b887e00ec2df4777953e2b4a3b9c8470c650b7671e83d1073a0f741f1816b072e0b743b8cebd1d5a14742ba8751847a3932399c751159d09fe2dd87330e5e1f8c13f476d920e243c5714769906220bc1f543ed930e25dc1f641e592ee07923b3c5ed06e91d960cf81f300d2104a25fc095097e0c52017c1c9005e04d213cc04304f11d7e02f875e8ec707e40cf81f28d6f0f141a480950d6d17d607385f502751a463488acc8a3314641e3475f80ca14643af470f85d62b3466a8cdd0e1d1d86563861912b207523afc06500be0f1a3aec50105d63374350821c8eb73af41ccc2dd07310c4e3a683128e87105c34385d30d15130e26884c3096d1c6669184fe8c3b187475a44d5930218ac47c4399873213541cb8a9f03351c5e31483128963339c6748acd09621c62384c3ed130e21ba342c82f130221ba081c323020518e60aa89e4865f1d0c1974459893e0762182c4590a760c122d5c1930e2d10660aa820f03e9074e0cf870882072b3c53687c309b62b5c4cc8b4302061c1c38285031366202c2ee8751026d040e56b8b430c72040c26d81d315ae2d0c26d8503113a225456b88a302062b3c3e18ad10a82101453681c5133216ac4d982c51182106432282c30bba04f415080b304860fdc34284e9037a032426482f883a7140c56787c315a2150420281c50912121c5a1899914da26cc162880b0832074c18787bb05461774143813d0e920324150861701660b0c274824283a727bc4f687e50fce074a31ccad7159e1f0c26d85651332121c24481c50eaa2b1c30c86450a0618e23a4c0c90e5118e653689b30e92202c31c85b90bb91d6640785e68eaf0ac42a94747846a0f02260c74708990dbe260836f05f11d5622983950c99002653c80088ea7067c09c46918b2a07ca081c32309b62a7c56b8acf0b9a07144cc8503159e29b43e182c51366202c0818acf0f861e9c3a8842c82071cbc08180e70c2e1e742ee82c30176038c34847518c2219123a7c7c30e691d264f982c48e8f064c0bb46a598ca1a94631469181d21a4239cc73501fe0d72398c6190c891ca620b89b88e4f139409b44df89be0aac1a84639958e1f2c31c45ab8b562b5a22ec54508b9169e34580e10d0d074e0e985a68e4b083c38cc207027116ae38c8b428b3b16742d5471b849a137a1b4c139037a014c1b44719959e0ba426d899914da140c4d9464d88c610d421541818bda06020e1c1c30c991c5e0aa81768497067c125470f895e1c3626786a08e173b1416e4709840e07d2381c53505551c064f989b68a7314e4570468793da27bc34346ff8a721172248c58b09211bf63e185dd06691bee68b8485890a19aa257c2fd095e181237cc6e50631169e4f689ef129625c44bf82290b4e1be220ccac70f9610641af84168df3280c18b46f788a610aa37aca6d0c321f143b746f38f8a0cd2378cd41032d1b562c586d4892337dc24846ef882e26d2376c4b90d19113e22785948dd7382c1df41a781da1b1a0b5c1a702d51ba6691818c8dcf39240da46e395a615bc0fb46e18b1a37da248ce0b09210a46148814c88f3240423c46d9834a1b6236fc53102751b261ce86c883430ca40d046dd89ee090a36dc13d054106c607580ed0541066e0cd81b08db306d4241459b98ca166c6314631959e1d2c3e286308daf053c0d946d59bee1b4e705860884fb09f4569416f98ca05bc63146d18d3e182c2d7838f0a4e17a2301ce3d1c99154627b82c2895710fc25545318142028c2a843a98022003c29841ad875206b20bcc17903590eae1d483aa842b05e41d541a7842a069a0cdc21503350efe30183be8d9f180c71646098c0638aa0c4c1890c1105860b08608832f35740cb460599e618122a5c54b15a11b1e1508ad6880b0884202435f86be) (ReplayFast.packedGroup 6 0x3a947788cd5159a3b141498e950b160964232833d197e13ac6278d0d0dd216cc1b544659bd637dc1d6823507820e7424185751c9a38ec3048e0b1bfe38042d788810a4e348c1054371879610a40ee436b9a46063219ec4db0646173218dc999142a12544f442bd9332055424d89e284932b442a0823f0d8908462328210807b00f415e424783ba0b9c18d42118d161a3c05b82788417343410e858282e71f2c56785dd0c1a0c52096c0d30e6d03162ea8370817b031443c409785d21c02042c6e50631020629d84e1031d01de105859515c208440b9407586d61f4a012c025159d017634c89730d1901564a48b73128d00960128ad70e9a1d2c3d4879f0f561224243856f05462b1c4bc80550bda251429b85d506e101562f6894880a3136c2814025804a2b1c06d80d705422b5a012c999049212bc0128051115210b2028c4af00a203dc20f40518f5a1d9a012cad7095e25e423e8249004a1f144cc827504da025c0aa8025133209d4138826d08fa0154220895912aa257405e8ad10dca2b34028848913322854042878b004606fa028c12d0fca1f9c03b8229094a20bc4f4854b14e608fc028824715c60a8402e8023004207d403a8a01010104b64bc85bd08e62a642d140bd80aa25744ac8441095e25e423e8155049200943e2827504e209b405e827104da1e945668077142a136c2f68375105e180429b40bd8b7a2a64494892d017a266450a84a5025a136c566412d95a225e42398685105e1d0c2ea89e90b2e186c09b8a730d1a115c25c888906a102f625b85050ca21a2c2eb8176812f0c6405e87a515262a642398097142a1d0c2e4409792f211cc25b84cb012e04dc2e685050b76105c2338735136e1724533812d101212e409d868b0bae116205ec319095e1f142de87e50fce1d9c29b8097142a172422f82d4812f12dc28285b8810301a43c8407782aa01dc3dc85aa80ab12bc4bc8155049200943e2899904ea09b402a8489090e0a8c3e2846912f211f40aa8025133209d4138826d15a21b940408387112a021404b846908fa26642eb8023054201442a586ed13d227c420b82b1067a16ea04bc51b03ea1e2c252882f0c7e105c09d89e9000a152c11f8051048e0a8402e806900421ec409c408188fa1b94244848715a20a8c3e2846912f20554124899904e209b44a587a515262a642d18a150f16008c0e382a080ab16d450a89c1096e05dc2eb802305422b4402a804900a213b429d853501021e944a58949017a14da040c4cb142a16f43458a9315320b142338a67136e12e4174812d078e0f140b9809701021a4205ec0bd0a0916d6244848705461f14234847d02aa266413687eb0bae008c15080510a9616d441789e88fd7122424382a30f8a11a44bc826d105e1fac20b851b0c7d1fae4bc847d133209b44f4854b00a20a8409e8537026e210c4a647e98a0a12da2dac97913e627c420b82b10c460cf43d285b50a6e252a3d8c0430a411bb641387b0810b2b340aa8999142a270425b878b03e6132c0428023041626e44db82a1056a0ba40248051078e0f1429d85350102025c57045a3959a20bc3a185f913d2165c002854b14e61a34344823f048e12e42eb805d03ea01a4500879089f7343437442af9372299c571424981da03ac1508ad6804b009423e8ad6804b12b40128847133209c413683290b462b5c4bc82a106461bb4012899915ae0a84423826d04e212b402a8323105e012402789790f4a2a4c54c84730e861fa40aa81770bae161434586850252014412489d3097213b43c482af09f51fa6239874304c617245398a11097223dc34646ed928a2524220895512ba01dc0aa87eb0ba6175429b83190f4611cc20b87e904c6172453988f114221bb23f5c82f0b0a1a1409484d3142618da03bc049009e01540f9802700a2092427680690ebe146403b83c48f171e2c18c430388a60c0a039c073004a04d233fc5e50d850bfe2f282ff0a4d17f60ee85188b07065c33f44e7800e1f2216dc4e709460b6c258434f80520d3a029c20300a50be61a8844105f10d3637a85fc85f30d341bc82f9067912be3068582831b138c686837f0a0212bc10e8acf070206343218527000a12c23f4c82f14f2284c4f445f799aa2b345638c3909d617da3f1cacf0f861cca3f0c09901361f7e2f6897710dd1e36049878c81fb03f416847dd816e1522070c0e10d16034409d47d785f61a7a3aacdf30d3e1d5470047d58c860c123adcead07be1d6a3e9c2e7069d04a6437812910ed079642181e489670cb4259459d92fa038226bca050b390c162938ad10006179409c42ad855a135c182457381b600cc2b9464f959a07cc57f81f480c72b4c110864f0669016e02d806304811886251862109611f4610f8ad08f9f04dc41483428f9b09bc00184108f93134426c8ae08f8f389c1e847719d8a11f4241476386c204d23a8c6b7073f0e7c4b645b78b6e17440b346c9803613c21e8ce951c7a0f443a886c88ebb389c1ebce3d07a20e741ee877107ad1d5634f86d1110237fa38bc73b0e6d1356119823d1c9103c626a862b01e21a3a157c2af0eda146234dc69b01991bf6216872e8ac30ca42e645398ac214e21f7c831105e0fba37ac379039914e622a818e8a6714cc29c430b8446089418546f3816a02c42cd41898312339c0b08163197e2c8467446d98a96)) (q (ReplayFast.packedGroup 6 0x1f641e182e903261c0400181dd060e2b423cbc3c90f2d1fb622f87eb852e19b23ecc2b50a8d1f5e0c981a915a11c0609d84170e021c8c18f47d386fe17a46eb83910d92062a214c2e9085119d623e86748fa30e442f286430b8d147e71d851f07311f3e695866a8a8738ec1e78e4d073a15d42a145118142028c1a482e9081a14423e5c82b01790f1e1e68513078e2b1c04a84410f8a0cfa346cddf0d191ec62a687b08f7b26544da44218f4e25120c7c5e905fe05ea011cde105dd008621080230042063c213820301ad1ee654f87b18aca25123ccc441085e25323c5cb43096d1e163758773077d1dd60a883828c131b4c304877385f637ca3b2c37f0bd10c9619281348eb7377c34886d28e731f0c56b82d10e62121c201460594d6280c2cf42fd85fa181466a81b28cd734343358d230705102e566817703e20ae420583fc8e630ad415b470f89ee1dfc3c4887d15c514fe2a5853f13d1191e39c80e70276105c323405380a62b3237fcc4f09d60bb237dc6a1099e053a029c3f907ea014a376c383099e0dfa2ffc0990bda17fa0f5c7cb03d51ba627d84f88297052c486890902751b4604a82c28d9f25dc45689448d8b211c1918977017912166eb86d30c1213c46f9801b0bca377c33d8484829f053c3028cd50dad12ee24a867b097632fa29dc3a50a7505e627184fb074e13e40bc428b932e1e2a07ac77d01d203d43c28ae305160caa0cac6210329182670686088d4f383436743bf9c1a0efa2c6ce0b0d9d0eb62c683ac8d2316346fc458b8b160eb2346c58b1bf1065e6a181968cd7350c33541898312346a280c1891a39002e0c4800a82c3058468d44fb82c23472271c16100150df6271837c86ff138c1bf449589c6346217ec50105f90bae28082ea829f053c17e425984b204da0d5c1ab09f5029e053849482e702640b946858bda1f3a2b9c1ab0dd113863988ace84fb09f45694063843e018a192c3250ae5048e0918ac687372b5c2a0822507361382153c2a7158d0bd62708ad6829b10f40a6424785ea091a042c9970109156605585588cff25e429b89508ccb375c312464992fa01ca317c2ff0d4114ee1d3853a82f31aa40bc453b8a7605e2312c62519aa0622312c00b1a1a346c1d383ab09f21c3c0a78c4e8c43053c17542ff8c86106c2d982fe8c3f1a7c1c784f1003605ea307cdeb1be6126a305cc650d4e318a2fbc4c9096d063e26c818e8b7b0b041a345b583260aa422643538fb20d4a2d8c847065225320d0c2e9034116be4bc894c8b4738cc0b245959d2a14740c882331caa159423e84828ab7010401f872e84e329b4138450988fa2b5a27fc5e909fe16c433f40bd817a21ba25dc2011599126e284869e881f2b5c1ca855a8027003c0098ad705410e3e34f860b05f60e3a1f0c2b90935064674a8e9907c22a7c0c8440b881e102c2ca44b5896a1bda153c4bb054d164e24481be8b07066c2b8816a8af7132c26487db0e59156605c84e88a8f2b3c3ed87748a1b143427a85188013284c3f38a990011150e28e875a80cb019402f83ca8a7713e4354451b85d21922270c2b71685133619e8b4289730ca43b944b580e625f224dc4e10dfd1046566876515a10ed63de8410851316e439b414d85121564266814c875b0eb41da82fb1bed12564be882b0bda21ba0d9c50103650fc62c583b91bee08d41f8446595a2348c10f8d0d1a9a1bea20ec8950a8d0e8e66e86a0871718d456843818d521f446a6436b95ae0e342ad4305865a14ba123c01f0032091a13ec21f04f90b563178ac684eb2b1c158866484e326541d1426d8f4a25120d3c2ef034d09664108809068508764ac85f0841734bc6a241a78fae1b420a8c5b30c41036e0a2837081af12940ec40c581520daa039c073158e036c06b8ad7054101ce6278cd50312002c2a1870f1a3a0e9c12c8ea51de22b5c5668073004a38cc74a827504e2209441580c500e6211442b882b104a09b413a827115a205442ee8ace82a32b5c2a082b7056a266442281730bda10b418c808502aa0b52062c1a71caa26642448487054617dc68c820502a2388c11e821d032e06b45688d230a8208e45678d0d056a1f141bf820b0f561e7c3d485dd018a2522105c20b104a3a542e9884d10ca149c7008deb07020ee42c682351bee0f04705839d0c1238ec72685751d8a120a105c58507161e943f3894908be11044ae8dd708ce082c69b8d390c860c1416681d70646141a105c1891a3a3464102819700160e9c0d6823d1c460a4c762820a87171a2c2238695048613a4168415192b205444a687ab0f5a1e943cc841d096a02140ad85d505910b56158821084db2b5c1c3425995ae11f2039cad70912121c2b782a3158e09644ac82d515ae122424382a3158e09644ac87a50f3210741b580730a822b42039c99915ae11f424484870ade0a8c136827104ea096456389590f3210743d28a9915261d0c3d587ad0c6201cc54c8a930f321eac563895904e209b4532857d0716187c2f6860f0b262b440ea82c7097228444f2407384122b442328999027e22842c98073058e279423084cb0e5111962f681370cc216e216ac57b05aa18c40ad436b8156189212ccad7004a09d47198489090e0a8c2b7847d159e39546eb8ac7189e053c175816100161c3c68e83a70bee3464102821d032e06b411e8e231872) (ReplayFast.packedGroup 6 0xdc2079ccbf029e03ca083cd0d1a2d03ce6868d1681df3bc46eb8e95047a388c5688d230dd21aa4686858b0bc2345c11a8d2b07820e7424185751c9a38ec2428609093219c202bc6190f8a1912015c02b0cfa17540be82090c6204da015c02b070e2b5a015c02b085e015a04fc3dd0da6147a04ecad707360a8202bc02b087e30e472a810700ae2a7c3d28d4d15ae11f46eb8cd5001608041758cdd0d4214041d38215067a37ac7788ec503fa388c5688d2309f21aa4686858b0bc2345c11a8d2b189e13ac2e982ed0d760e0c33585e91bbe183c30487c680af00ac5958439020e0ffc56b80570abe159c1de8425078e1c7a02bc02b0882041c21c843d0306175c0c9843f15ae121c42385cd03f607fc56b853315a207e40fe81e109b20ef42fe82390736015c04e821f0806027c25980f301dd068e0d1886103b338046f586d48307252434141078bae064c0838a9f04ca07d40aa81d9142a3354100802b05d63374350842f1bae110410c8deb1d8a2b5c77885671a9a33540058501074e08540c182931d4a395411e8e2303da212c42b8e010b520ee447982351c6613e41e086a90bc21b4c71d8e4d0aea06dc1ee83991d7a3ab474a851c8347212c4278948820f3354100802b05d633743508dd70326175c10c81f503b209946f58155142a13642688e9503461e946a68ad119aa002c28083a7042a3b1477882931d4a10bc72a843d0872388c2eb830703c6343427c8d170d52162c2f0823503b63804278884d13e6041a0edc6d307ae389c691868083730f3c726839d0aea1dc20d1ca1509b2134466a820100560bac66e86a1085e10f421c844115a2060c7788ad71d2a33540058501074e395411e8e2303c634340f684f91a2e212c42b83ab1c0216a41dc88f3046a348c71983c11a560e7437884910ee1033629b8e32805700ac06687c513320ad40d180950629068e1ff81f903fa0ad42df83cb02860ba42e984171369041e4cc89e4805700ac56b80cd153e1e840c987c50bae07d40ed81550fae2b441838111020e1752088c0950381041e2a0847d067a0704309860d081a04dc2f6882b13ca105c00187cb03ba16fc05683ec819b00ac54f8ad70992064c08381fd03f20ffc2fe83cd05ce0ff404680cc820f2b5c568839b0db600ac54f81930bae07640fa87a115ae11f40aa87d703b613245498a990f8a150411c839b133212b4150823b006a12cc1a48111012a04041d8815d0ed2041c4f2845f052e0752088c1930bae076425684c9054200d41a482e913320c1c0fa815503b617f41e48003057e0444309860d091619d2088c3fb02ba041c18a8a6702222554222411182221cac22289b712de1852088c66d0ce503365688039034607840e484b680b7016c066402f84563b140dc402b805e0ffc0c98ad702220b9c1fe802b03c2094415a87c515a21504056824104ae0b42015c02f02220b9c1fe83ff0326175c0bb802b056a0f240468ad115ae068c0e48b430bed00ae017811105ce0ff40a1802b01820ffc56b841705d202ec16783bb03de183420689b483df1f141ac85f303dd0b3e01783ff0f8a0f2404a831484a3064c01c83c883df2b442a080ad048614320a6c4611685044601783ff15ae0f340af87c5038100e6568854100ad00be56b802b0e3e00bc04a87c5084a159c18a82b50e022b42017c1930bae076450a826503ea00ac06080bb0e3e05543e284250fae00bc15a80390c26183420b8137081a124a01cc72b0b3e07043d9402f8ace1c04568402b95ae00ac01787c5007202540e04039805600bc1ff81f903fa16fc1e582e9056a00e44da89988073050c20b85d2805f0ffc3e283c9095602540e686728057064c3e285d703ea053405f802f012a070401581ef0072103409f80950bae2b440d18135096604040e6867280731f142eb819303ea02540e083c3005607bc0ec8a1504ca041c56885410f2e0bd2017c14d017e064c2eb81d9142a09940fa81550f8a00bc15a81c10c2618342068039142a055405f840d0d7a0ad43e285d7095220ac216403982be0ba42b184f30ba500be0a680bf0326175c0ec8a1504ca07d40aa83c3078a0f2417282e9005e184c306876b081a1af42b1813b000617f41838ad0805f02fc0c985d703b2134426c84c90f8a00bc2ab8159071600e4206813f04a22b4201cc5d70326099417486050f8a0e2c3d181d9142a07d40aa8107022204fc1288ad0805f1f1418a8a6b1332064c2eb81d909a2136426487c50fb21e8c0c985d703b228540fa815504ca132408387c50716044409f8ad103ea0c1c0d18239046207741678039005d1f660ac8291039a19ca3cbc09502aa100c11d84b30ed204042d489e5067e04cc22f402b8762064c2eb81d909922b4418381dd095a00aa128c1f5060e068c12881dd059e00e4017438b851e0734339411185d21c8413989b708ae044409987ec829b064c2eb81f502aa09942128567029a076426884d9142a1f143cb82b50382184c4cc87d902b20a0c0c987c50bae1af4254886300e60e2c14047d982be0ba42b184f30ba51e5e21285670f8a1e5a254c19313ca2b442fa830709511f5e4cb83188f2f2b44380c6350471107e4cb841e87871f140ae8095078607f40fc85fd056a151a1e1c5d70fae1f140ae809513321e5c0c985d703ea05540ec8a150d7a1f140ae8613012a)))) (q (q (q (ReplayFast.packedGroup 6 0x175c2ea886d10c2136c0bb867f08be18e20f7c02115ae0e1c1108ad10a820bd429285231bae1e7c6a68ef1189e33543108cdd0df6064c2eb8e5503de0c1c14580210e961d342f6879d12ee251429b85d4851700f46f582dd1c0221341678998807b0c8c18384c90a82136c10c803d0516113a16ece95047a18847118e331d8a027a167ce010b8e13c4428834113e618e20f7ce5500420a4c6868e95047a313c66a862119ba1bec3cf8d4d02f21ba43548dd70b16388c11a8ea51de2348c3ce8cbf0dae3b140778ddf01ea0b741e78e27073a085c1ee8deb07320b3c75e8e330b2103ee13180fa821328144aa895d03261f14282874f0ca2042422f81ee859f21ac43080210f3a1d2c4a285370ba904ce09986368517157c22e42658646141c03a83790a09098e695824084a326dc15a87b283b3214443681d88233380408c402b9a4634ac01581968483171417f866a81df348c0778ad0842f375c10b422b9bbe03d2113cd2315a2375c2f084850c12128c3358dde842f085c3aa84a30705085e6eb8df30eaa1a7c3648382813f33540058501074e08541dc823507820e7456886e903521aa475285e10526027a066c67b0f9d01ee03d876d042e105c4da82e90692057c06683ca83ff19ec13441fb883e04da03dc9ed00f5078e2168726820334ac08041e18f9214d429182b6834726643e281db03dd060e539827a8187151c07382cb020a04ea060c0c301821cb2080c383020104666f586aa8203388c3358ddf01ea1d5406b40fb9c46377c6f980f501ae126c30f84a302f503d6348860881df343423f80f4806f348c6958ad10de2065c17f802b9a1a0e0a010cad715a2150434186730fca1f9c01088470056064c3e285d701de1e8c03985a5043e0e1c17a8999056a163c18a80e70a8e138404a8417053226e44da82a1140628041748037012a11044aa865902be2b8c39b83f90262074c2df841904c503be0158cbf02c6313c0a786e91a9a1aa40bc8cd50dae348c568867d0ce63b1401081930bae21844258dd71bd638042c585e10dd603ec54f89431caa3a540d48ad11a463bc4752829301de388c3698d0d01ae345c34f8d2b1be603d46ef40fb90c237ac6eb88431a9a3bc456b87c5066a09cc30684af08ee05f4719893f124e388c0838e550cda08f40d18d2b0e220f046868e3b19d20e0c7268e950cd615d40d28ddf0b2a1d542d140f58cd60bfc2e240ef8f8a186432240d79c461d7201bc0370059033608c86f48043008456b407b940226e202bc3890649008602b823d1c4600ac65f816319aa064c3e285d71d8a1f9c3f28683189e2b4469186d7029e1ba40108a9f0aca159c3dc8e5512923bc46a68335082a06a44ae895502f21aa43828ea51bae18742c585371d2a041c11a8e33045234ac1e0839d07ba0e6475e8ead0a3a15d47268e3b03fe299c32085550cd61d6a010c0d708fa00ac0c187a100ae1e946a68cbf02c6313c0a786e919aa002c28083a71bae0eac36b8ec50326175c2ea8021064612e419484ad1bd6395414580cc8043035c3e2802b03061e845688057070e163c54987e50fce064c2eb80210bd6105c11489ed0bea050c3098469056a26941ab843f0ab602743a780f5005a074c442810101f601ec2df40218056015c568854103061f143d0858f08fa17544cc80d70f4a353465f8163189e053c3748cd5001614041d38dd707561b5c33e86830ce63b140c985d700422b4423e8ec5099601442f184611bd607844a08e5501de38cc41788f3063507862448999070e1f144a6879908ee078c1bc856b06960ba422b864b136a04dc15a86f9013a04ec089846880431cbc4dc89b706f20ad4174809d005a07841798427098a00820f0ce550c6607ec71980ef1bd621b443284db03c107fe18a860d04e6043c3de407b841e01ea0fdc82f11e614dc18d828a81af19f40c1892908ee24c472a87e508fa2b4402b83870fce117c4aa87c500561e842c787a51a9a2a4c2a08cbf189e053c66a86d70ce6064c2eb85d5081a122424380d7095a0cb40e4828b0e72100c0598137048614c427b40d7997e058c3748cd5001614041d38dd707563b143e280d700a2076c6f5882f1c6603ba0f7c99901af1f14397874f137226dc32c865f14ce0ba41a6827b01ad076e50081db07b1060e0158cbf02c6313c0a786e919aa002c28083a71bae0eac02b8ad10dae348c34186731d8a0e1c11e8e230f8a175c23e8183017e1e8c38281071a9a34ac354858b046a3bc468681ef0fca11f402b87e708be00ac0c187a30e0a02fc65f8163189e053c3748cd5001614041d38dd707561b5c33e86730bae07ec436886509b626640f041fb88fa2b4422f895512ba11041c38d4d0a823b143e28deb03f60ca4495847704e61034000845706ca20ac0ed89b9056a299c398850b15c6100c04a8a1102261bd430d88890a5107ee72a80cd06e907be4a4867f002638cc1e081e30e2233a41c1866b1bbe1a443048e3b018e121c4cc8dd70bae174c3aa8deb10da219426d84c10b5611a433a41e3890e089c3368463022602541508403053107862d589e483b728042f189ad15c60c6c09882d0819b0334077418395a2015c01585410d0619cc1c381930f8a175c21284050b1e01cc4cc873101ce0c54244841708ce02544dc89b505320ba40e482a105f200b41a285cb03a6) (ReplayFast.packedGroup 6 0x184c32c813b0cea03e439b40ff820a04ec21140f58a820e1c01087c506221eec154821f05ea15f407a897d00e503d63e2802d891226642928541070e175c2a381c100ba039c04a8417053226e44da81c905420ba425b802d0096136426885cb03a603fc1b884f3027610e40aa800504a5036e0148e33047a388c72a8dd700421f145098a1110ce217466a8945129a2a4c4aa8ef11a1a062415d80d50ba60e1c24488670a820c4410f807313320bd402240d599aa002c1d38e9510da37ac4288e011d8a177c691821504160ee4354823503b21b2a022c3870a821cc40e0805d012a118414c81c8805320bc01480d5008a22b447988a90c7616a2022c02912ee008402280c50052035405f802100f501163a5804481ab03542648029105e00840b884891332072409f80db11e622a431d855d13c627cc2fc40db870e15042648171064e0cb4201873110ba12240e480b3027e26644bb80210842031442e80bf04861c142a3825909ed035601480bf12ee00843828537008a03546eb80290e0a068c6a68cd5001634340c483a7042a1f140108977017e14dc022833715262a6465f8e231caa2144436885d1c0237ac4a683b9046a03144aa8487133212247788ec50e0a15041c387c501b63354686818905263a540b18cdd1bae3a9402e873114ce155435084f91a2e0e040d98d230201036e0b8832d0392100c39c813f0166096436e40d58ba601ee3828537105e25dc2a083870f8a266403884f500f610b42f686850a621e64285809506ae04142fc407b88ee035447b866880e31c143e282f50e6207042a380e70c1a041421685ed0dbd0176073807a805300843e280291152017403480da80bb00a445480210f8a163c02e8029115200843e28a1501ea0c442ee85d480bb01a4188805d01ea12b2034c5d50bb900a601484cd105e25dc01087c500e201a42e880bd1086177406d4069805225dc2a083870042175c0848847064e0cb44a28403095a0a842be899903e202cc1ff85d5027e01a2084c0710052133441789770a820e1c01087c50bae130c06d82210e961d3417a85ed0a4614943cc8879021213242a0838708ae1444333803506f60a8420380b3060e090c03282c0821317742ea40db8a820e1c2eb8311043e009417a84b3054202cc18e811080e325dc01080c512ee21744a28541070e00a4264848708c20cb4201857d09120724059813f0bae09ac1ff899900421754034c9770f321f140e5804706221d2c2ee825908ae057c36e82c2808f0aa40128280805320bc4bb8541070e1f142eb804712ee15041c380210f8a175c50a8a1310ba122407a8945129a0c44549895504421cc42c78069065a072413580b3048600a405d82890e2e09ec53989ef0f12052a034c85d070e26642a082210e6225dc4a28a9314260084239874308ce0532023c047108e0c9c19683230d8a251420184ad054221e44cc857d0166030c0f8824300521752023c9770a820e1c01087c50b1e0174110874b0e9a1cc42f689990f3225342ea874b0e9a17b4110882f12ee1f1412c8047048602dc2fc821b0bf5017641789770a820e1c3e283110f760aa410f899915322a4c398810901ce05541638417049201744dc869703b500a64cc874d0e961f1412c802909ee1b42023c74d0e961f142ee825908ae13dc16180950c26196409d80db0e5d01163a685ed084100a64cc874b0e9a17b411089770f8a177429b82590d0a115c3cc894d0a160f2c15a84ed0a46090c034807100ca13dc12d853d05860984240865d008e00a402241a38f5a1ea405f89770a6e25142f684ae8213159c08441838a96271c39889b8821316a42a587311332039c33a40f5855225dc3e285d703e20c24033817702aa26642c08109108e0cb40e481bf03061eac02a894512ba255429b82890e7e03d42694183908e1f142c781830baa04fc423882f12ee14dc1a182590b6226b407383150276196438b4183827e25dc3e284e50e5e127c0f1853704b20de422b87990276120432a877a8213159c0bb815513321604012882f12ee1f1425b85e30a0a1d3c27283790e7e14dc01682a1027e17b44a2894d0f562a6454989550ca2117c0d140f594f2060a03dc41708cd00ae33d802a807b1d3425740218bae064c56881a9004200f42ea82090bb900f60108c4f19aa188466e86fb0f3e35340bc86e90d52375c2c58ad71a462b443ce874d0e9608840c985d71c4608d42a08387047a0bd468685230a4a07bc4cc87e70fca1a0c2e985d50bba20ac03d8307059e00f426485650652118441581930baa1a0c4cc842f051620ac2f6867f0a6e21e44ae895508be115c4f48667111204ca01ece33007a0f046f585e10da638ec56b83870a46149401e8deb099215941948461085e33543108cdd0df6345c6958dd71de217b443c82bf0d7617146ef8df30d3e3b14063407b80422b5c0f78ad1090e13ac00985651a1a08f46278cd50c42337437d879f1a9a05e437486a91bae162c71182351de2348c65f86d701de377c07a83cf1d8a0be4010874b0e9a1e745688ad70442175c0f785d50bba20ac2e9867d0d0619cc4cc842f06520e1c2a082f5056a1e6c3f287e70f8a17b433f845f0a6e25744aa8109137201ec50082dc85f338cc71d80c7042e37ac17d84c10d3e0bce61c82ef06fe063a172c21701ad0b7609988f88517)) (q (ReplayFast.packedGroup 6 0x17b42eb802100522b5c56887c50aca174c09b840d0412115c12c838d142a01f41108086813b02741108086813b2b5c2b2807a811b05c425b835110f20dec04f8221011a027204fcad70aca01ea04ec9e913e617e2046cad70a9629e453982b708d6148c29284e6810f150439885f913e6119a021c043069d01f62178ad7071a0ca42b28337043e0094023842b00d601f415a805c80fb2b5c1e682f500fa1c0a034c42f071a0ca42b284db00a212dc0f8847300d101de07e80e7027501a620b8467136e0ad417488090b8204ec0a2873b037a15ec1bc8480805b1754014806915a2004c56b8541072a24ec4a089310b623b144a18a9f1de200843e2842f005a08843a5874d0bba177c2be882b0412115c29880c500ee33541048e231bae34341d28189074e0854691852704161aa42c58235047a313c3108cdd0df6345c69585c504560f3c6ef84eb000210bc3e28cbf0dae021c000840d085e2b442a083950f8a02342f687c50a6e09641f283d508ae090c0af8550811b17e4326814513e602342a08731137210a42b1408d83ba119c0af8212810f38cc71d80c7042e37ac17d826509821a7c0a88c3902ad01de26484cd08a2199c230834908d221e41bc803506e60a9c15080ad07f20194046869a805b2a7c0148ad7072a004c2a0893b00421f1418882a9043e01cc4cc836b0afa03142708045005901c6428886d023101a65688ad7005200843e287bb033218d42ee856905520e542a08329081e1cc4324856d010e10bc29182d9097a115401087c50f76174c5a7882b15a2175c0348a1504d6178c03b4069822208243e287bb0e961d344cc8ad1105617b4133843b0212016e07f81a280532b5c01087c50052016c54f8567091a0cdc05f874b02b60c3202dc97d0052016c05f86190f8a08242ee864480b7082402d85dd0ba9016e4ac8ad114da186401087c5062201cc154821f05020a3416a80bb00b618643e28a6d00420c44568821f05520a04146876100d205f433740698c0e17b202dc94d0c0e056a014cad11686174c2a0802904420e1c17a82b501aa02fc2ee882b133200843e2805b00e2043c03481110b3e26d4302861312f6247c38e87ea80e31d343a587a70ecd016e3a6874b0bda02fc2ee87a71426219c2108949021e25744aa859f136a08a4389814a805300a42e9403987ea077412a824a80531f1401080d5005238cc72a85d701b601c404e821f066e2a64549892912663bc4111822503921f144cc82a1007232fc264871f0e42016c309860d082e10b408789b680b70cfc336852f052e131a01cc4f51bae087c6a68cd5001634340c483a7042a3b1474a823d1c46016c27c83810b1608d41e0839d090615d47268e3b0456119469b85e50a4e08bc4128163047a388c6eb87c501c605540bb84db1bd600e42e3809f05f9027603880d50139016e0a78c4e807315041c380ad07f200e43af805a81c7266433a861306ae108a04ec541070e266407a407181b61f1401080d5005204c4038821f0446089419b81c915322a4c27a8999013a00d44be84c90f8a1c143908715020a038c3cc894d0692255417489b702961112038c0db01aa01c20a5c417052e1df41a9413181b61f1401080d5005208f47118dd7197e1c147628071043e0cdc54c8a93133204144be821f1a9a33540058d0d03120e9c10a8ef102c6337474a8e331caa038c4a689550aaa1a8427c83810b1608d41e0839d090615d47268e3b0456119469b86bb0a4e0aec118822f004e209443f84db0c350416533854701ce04c43c086bf0275038e4cc88570bda183423b835701c6041420b867513d20cc436c83e7150501c63e28541070e1cc418a89990c1a01c4415842c81b703540148e330a820e1c7118e551bae28544cc848701b6052c2e6832d080603d20a5ce9510da37ac4288e011d8a266466a800b0a8208f41c38dd7197e058c66e8ef11a1a06241d380f5043e35346918215077208d41e0839d090615d47268e3b03b21aa427c862f041503d63e282f50e620704073860d082e10b408789b481b73a544368deb10a23804762885d10ce28445098cd5001608f472a8945129a1eb454989551a9a3bc415d8d0d03120e9c10a83b9046a0f041ce84830aea393471d81d90d52348c10540d58ba625f406a80db01ea15041c3822105ea0ad4088882b0bba1752088c99900421f1403480b50c2603fc16140699332105c4da810f00d1035601480db01ea08846868ef11c6608f47118e551bae00842eb886719aa0624088826b03fa1aec06a8199055201cc0e58280822308846868cd5031215041c382f5056a26643a6874b0bda3bc4691823d1c4639546eb8cbf0222035429385e7021e17742ea4111874a33540c483a710da37ac4288e011d8a219c5088a131d2a08f472a8dd7129225744aa82bb04160eac1dc823507820e7424185751c9a38ec0ec86f11a56345c0a78c4e81eb15041c380210f8a0c443dd80f5043e24cc17a80730912266402240db8ba625f406d80f50e9a1d2c2f6838713320884088854105ea149415a8799129a052c0d4882b0bba17520a5c0f5044215041c382f5056a00843e281091056052a0d4c99900421f142eb80ff034726641c382c3012a184c20b813b0cea26e44da814502aa0ba41b8815f095a0fe4205414b8bba1752088c43b00d104264cc80ff0586) (ReplayFast.packedGroup 6 0x3bc71d8ddf042e031c2cc414b958e256430c8a6d041207ac0b987b682632b5c563810315a215042758d4d18720bac66a8cdd01ba1ba435481791a463a54762823d1c4638cc2668301197e06cc7788d0d01de0eb46eb82351bbe08ac1e08e3b1c9a06946278111031e0bbc24d8165036a147409881910836006c11983031ca904c676281311caa159423e8482828b1c6c0de41319d2a38cc2ba851d032208cc0b2869f05de05ec627410f9c66043a092c45306420b62087c3e9021e38ea08cce33078208f2088c19d0dd9043e2c687730d4d042663286b318c5041e1d68069046a150a00ac015003e189c2e241019a4637ac71980370706377c3aa8df30d4e38ec1f440ad815a0fe428b40ff8ed21c2207ecde11be6126a07ac0f5035503ee69c85591a6d007e00f801d0b8d02e605480ab0d59005e05a80b90d59005600a80170b8d03d62d9818c80d3375c115403195ae2b4401880690bae0a4c1858e95044a0a84778847d1d4a30ec1758d0d02c2087c6a68ec5158e375c332830102060cf408980331c4632fc72a8c4f087e0bf403a84f9070233542c581b31a4603bc11a8ddf0456035c34f82ef01b6006c17f816d0ec903ce74a8e33047a38ec0dc40698bae00c456885d30baa335423e80f31c460a4c7528d0d05d6337406e8161043e353429d84f9070237ac1128ec5158e375c2c58e95046a266477882a10226395407d8c4f18760bac0188ad11a1a058410f8d4d19aa337406e84f90702088c1128e95158e072423e82931d4a2d3c6f58ec50442143c17487c30c0a01a471182eb1a1a058429d8dd70b1608d466a867301ea004a034c311089a1c8454c89b70e86093c03440fb997e06cc00940f598ca0bb2009cdd71c46343400940f38442266410480e394da1f0c3f1875900ee07ea06ec70d05f903361c381dd0a2d00c62e980310baa266410485dd14da1f0c3ac80cd026e01dc2c040cd8c221dba04ec7590a4d00c62e9809d15a200c47198ec5197e2b1c6eb85d719aa06cc23e8487091203346278e5505d632fc17e84fb158e03cc1028e95047a388c3328ef101aa3534354858b046a0f041ce84830aea393471d80ef045502760188ad10a123a947788ec505d632fc17e84fb05262b1c71186651bae175c2ea8cd50366121c2448e95189e0e1c2a0823901e634342928523040a033472a80d51a9a1aa42c58235013a0c8c6f58012813b2b1c06a8d4d0e6226647118ac70cca375c61d82eb197e0bf427d8cd501e60814354858b046a033472a8e950a123a947788ec50526037456380cd1caa343474a8c3b19aa06cc2848ea51de23b1417e82931c46199426d850300ae26e408b8d4d13e6149c35480ef1a46166c2c58ddf04560dfc11a809c81bb37ac69180dd0186134426c816e81bb395474a8ef11d8a1f0c14984b70bc6119c02e811713e61d2c3a6859b0a6e1d9c2ef80c28027348c0778ddf0025036e61d81b3158e0e0c27f40d587120ea436340cd8226118c3b140c3997e06cc17e8dd7092a03ea04ec09d01ad00c65688ac7087e175c018832d070e1504256873103e2266415081f903fa0ffc04785bf0796050c1748417136900c65638ad11d2a3bc419e8c3b05d6080466a8cdd0d4213ec5a780bb1a9a11f475284c9052237ac762803f0526388c3328dd70bae12dc261878f090e122426c80311caa08e46868523189e13e468b816f0d520bb42c582351a460402018cac709920a4401f843f071a00c4092864d051e01fc0f040bf9a1a19ec08040bb80e60a1a04fc8950b5d00c619c8030813b17a40d3408d8f060b0a043c47d000101ee08a813a80e310c423183330ded01a6211815c80b70e3c71340478bae05540fa4043843e011a01bcd23019900d624a84cf0cf500b6627814f09d616b431086e90056080465f8495006d00a637481790d520fc2009c22b05c90006014832915ae00843e285d70002004c09f874d0c1a0a8401884b303620cdc4a0893108ee19bc0ea401395ae00040168029065215942e685d3169e285401085d715ae121c194856513321324217838d15a21f14390842d04e220ac0098221043e100c19b80351282115c1a4401395ae2b442a08731056e045c292805a801737cc06e400180522b5c1c6856515a200843e285d70a82000409f80a30e9a18340b987310542087c0898337128224c423b866f0aa500060168cd500162b5c56880431a1a06241d38029002608f42a08e330e0a32fc217838d0652159476280bf1a463bc46eb85d7026e17b42068001105608247118c4f09d62d3c2e986d7029e041c27c8d2b006e0eac2c58235078201a436b8241031a353461c82a9043e01cc1408361023e14b2034cddf045638ec063807100d2153c25a84c10d3e353417940699a1a1f146f58879042e35343d4821f0e62030a021c02d0e0a02fc29b80430e9a1834238404395ae00b401485650ba602fc568802100d21e9c03d802d00d21e9c01485d700422b5c56887c50e0a159419485d3017e04dc20682090a6e115c2f68259085e118413580430a82021c2fc84f5028a0bda043cad7071a01f62be805c80d3175c010802915ae2b4401689770e0a20bc2b283290ba602fc09b840d041201a429b84570bda0964217838d12a22574046802d017e1c142f68ad70052103412c85650ba60e345688021013a00b405f87050a6e))) (q (q (ReplayFast.packedGroup 6 0xec25f801d02561a8c108868b03ce1e8c2f180c880771d343cf85dd0b3a1a2c05380cf0996053200ec05d01ce0c1420b87948007002c0268ad71332002c5a1808715a2087c2a083870e6208e456387c50552000c4be803b003a04fc0e380b305320554121809507661604046824503820b0c3b485ed0f521dfc3c481d701fe04a416582d314262b8c09d8a0304fd007656b8ad10016087c5a18239158e26640438541070e1cc4001803b12fa1f1424482a10392012c2c2801d015602bc2dd80c506be1a5413a87a30fce08440e6844108be03240cf80950f2a0dc200ecad7158e2b44005821f168608e400182a90502149429183870a82021c243848913320114121823f00da067c14a81dd053a0a6c1f5822d0376061400e8005021901364be8072808b087c2a083870e621f1405b84470d1e1e7c3f38693008a033c0828a030f8100ee4be800b15a20aa410f8b430502021c2a083870a4a148c24484c90506074401d88470392075c0e380b30532067c121805f076e0eec2de403b89920e1c2ed84c308c21e3c26c87c902b20dec03f83ef0071000e5a1800b15a2087c2a083870e621f1415484870912266426d832300a202b44dc89f5048e000c56882a90821000e09c8003009a105c09a86130166091201cc87116da21d2018c417136d00a6064864680331c1c2954015857214e2008c0010061003e08885e880172b5c23e8015087e2b5c1c38ad10a82052c00582210e961d3439882b713321224292852300722b4456b800f1a1a00540a5838700160884627862102c2266469185410e6210fc11e8e2305263a543328ea51de2353471980b3011e0d8412180d91caa00441108ad70a82090c1c382b70a46149421f832307c2145c1f983af09de137c12680cc80233b1400c897d1bd62b5c1c3854104421cc411e82931d2a1f0c7788e33010e375c00887870586039406f868e80233b1462786211c46004401486fb19aa337200cc0190c421bec66a8cdc803313e468b86a91a56041c2e285e50c8600642df85e70852045a01cc2a1039204f401980870bba00e421f83870a820f84056805100ea167c174836f09de120409c836d028a067c20384128073029c4be85ed142a05340eb84d708ce10cc17489f30326120420882d68033179432187d5003216fa008cdff0b860cec032400b95a22b5c0078d0d070e08f4711854102960a4c74a80150cca3a943e18ef11a9a38cc66a8ec5031226642438489189e188466e86fb09f21aa4008808700160cb41c3854109b60f8402884cd00b212dc0f884c50406145c05b897d0a921a3c0c981310e62039c067400b9bd6002c15a8a6714d61cc401c8387087e1e346f58087065a08f471186651c66118c025803b0bca189c17382f6807711941d68069046a38ec1e080c7007616743f287e70c821a7c6f98dd71bbd00ee6f585c3007500e672a810708ca34dc69c80fb0f0e1ab46eb8028801737ac5688ad7001e343468b8d231a56005462786210912121c7628387047a388c2a0814b05263a543328ea50f863bc46a68e33097e0b440738039133210fc1c3823d1c4638cc27a850d0f1a0f141fa85c305d20ee42f382350faa0f046eb84651bbe08ac0054039856e148c052832d087e1934231811308aa11240258039054a07a42bc403981c60f4c01c40e387960ba4173859f04aa178c0f38412814b395408385c501f61ab46eb802880771a7c6eb84a6802300540078ad115ae313c3e18cd50c42337437d8489090e2664762843f070e08f4711854102960a4c74a8ea51de235347198403026a1cc4059809106c20b4407380d91caa090c1fb855904ae00ec2df86ad0006017414f8dd71bd600a2007cad1002a1f0c56b820912fa003c3a5874d0bba17b4216813d0b6e055c1c3400f95ae0e1c56b814b02a20cb4008800f027a375c0818deb1a9a313c31087c319aa337437d86e90d52178400a86650b163b141048d2315a20a4c74a8ea51de238cc4cc81c51a1a1ccc27080e30f6e30ec05580b90b662a64549859b0dd60bb401a86ed0202377c08c81a51be6085c24180a5036a3954331864d1286125c1c88883110e0e120abc22114da2b5c2a08999038a0a84059824309ee0b0c04a8617053204ec06c8563118e23044a64151820625f41048ad715a215040a587c3090e07141508403027e02cc121842d066a0c441ae84e115322a4c13c8031059a05540eb841f0bd9052e56b8b4282632b4426d805300b2145c11d8176821f30ec17640f38eea17a2043c087006103760438030806b0bac66e80dd05da00d4131401595ae35340988cd5021e2b1c2a680150c32388c69182eb19ba03746868d171a561ba435481791d8a3bc46f58e331bae055c2c5822701de08d471d8ddf0232085c063847c802b348c1758cdd01ba2b446868d171a561ba435481791de237ac6eb858b0bc2052c7118235002a08f471982eb19ba03740bc86e90d52375c2c58e23046a0f04762815702a1005672a80f300d20054369414b958e1f144ac820909c207ac2ee410f847a38cc6a68c3905d6138c66a8cdd01ba13ec1d38dd7042a1ba4354858b0262052c7118235078237ac2f08d23158e3b1474a8ef1189e343427582ed01de1bb46ef8755021e05940d281b50b29055e61c8ac70dfd05467118d230aca375c6f58e331de2343468b8d2b044e) (ReplayFast.packedGroup 6 0x18f444482e90c0a01342a480e10c5a1b342f64029808a00443e18003105e25dc56b802904421d2c3a685ed10ee04a403b813d010635343cf80250a9202dc00682a08107266400880290006011461d8ea51bae189465f82fd02c613ec27c86a90b1625dc417874d0e9617b466a88771a462b446278ec51de20a4c72a8e950112020c536809f12ae23241ed89b481073a546eb8625197e0bf40b184fb09f21aa42c586d71bd6388c11a801280ef1d343a585ed12ee10342ee853704b2082428a84210b5e2a4c3ce811d0d6e11d42ce896912d6034412f82df05c222340c383730e6e05a408586b880532b5c0148077091207241c48ad080f718141ec40778052000c56b8011108e12240e48cd5065a0c9c0228c3b0f86375c3128d4d00ee1c1c20a8311105e25dc0948dd7197e0bf40b184fb09f21aa42c58c4f15ae2b4420188771a463a947628ef105263a5404489990fca2a4c0c98ad700e605540e340779bae189465f82fd02c613ec001801109f23534354858b00522b5c4bb882f108e12240e4813f189e335436b88771a463a947628deb1de20a4c72a840d00ee1c1421685370ece096410487a101c2388c2518e95046a02fa03bc02900062b5c0088847091207246a68cd5065a2b441938403008a30ec3e18311066a2a4c3f28193027e10346eb8625197e0bf40b184fb09f21aa42c58c4f105e25dc09488771a462b447528ec51de22b5c1498e95011201cc0aa81c68053000c56b801115a2011461d8ea50f8620bc4bb8dd70c4a10fc014809b0132028409e8707108a18043308877008212240df8077043e010c23082850542046c04782b514da1cc4091851901061c0a03bc97719aa20bc422812910ee1c1c74a8cbf05fa058c27d84f91a462b440048c4f1d8a1f0c77882931bae353420a83110d522a4c3f2858b01122b8c1ed8a67011a2662014c00315ae004456880450f8620bc4bb80290552087c03b88ad0afe161c31685490d1e1e943d1894b0242029450a8871086e266420b87c3105e01944f28735136e03e403d40a5824212dc2f189990a0a0324067818714d61d4203bc029008a00443e18003105e25dc03b8209014e22a44218515142a118443b85af15261eb42f18505023a1adc064839f030d01de206800300222b4456b8029043e0aa44178977085a04dc18c86e5014a2854438805700ca0e1c56b8ad1043e1f0c4bb80c903061afc07080770f4a0ad438040a58f8612dc2f180c900ba0ad411c408d87b20ba42338348811337ac6eb85e11caa047435a860b0be21bac06140738266134a032cad1105e25dc5018a0107b601342cb854880af049c169862b0d1d01363f283db026627a2014c0031d2a32fc17e816309f613e46278ea51d8a37ac77882931bae189472a8d4d0d5233542c586d70052161c7118235002500a665f8c4f19aa1b5c17e816309f613e46a686a91d2a3a947628ef100be10346eb8625197e011461d82fd02c613ec001801109f23534354858b0f8633546918ad10012313c7528ec5085a1efc09b831115260c6437281930fca00a441789771bd6395450a8871009a28040978734809b375c2f08e95197e3a947788293009a166c01a8ddf1be61e1430f80c30d4e0f447148d0d06ba1f4c1668d3680530c640aa86e51bd6375c2f086250b16335474a8ec51de20a4c72a81f30bc61cd410384f10d861bac0618a6d00510116001801100e6021c6278ad1197e3a944bb8ad7008a211c196821d19aa122436b81bf0392015c04480b70d121a3c3d2865703d9015e74a8e23197e058c627814f09f613e47628deb1de20a4c6eb86251caa3534354858b046a004a022c01100e6000c0048ad10f8625dc56b84af00ae0aa410f8043023e0a1402280a71152210c28a84610b421eb432f8504808b103456b8003105e10b409b83190dca019450a84a510e21484445804480cb10b42068137063205542c287c3096e178c0f98735019201943a2805d0e06299c535814680af2b5c1c38011197e058c627814f09f613e46a686a91d2a3a947628ef100ae1d2c3a685ed0032177466a86d700bd015e0088cbf02c6313c0a784fb09f23534354800315ae3a547528ec512ee3bc42578cd50dae017c21680570bc6266427287c3000612bc21f8137085a1bf418c86e506221cd4064865b02aa064c3d781c103e600140e285eb040e1e443c989b6810f1d2c3a685dd0bda14dc28a85a10f3a195c23a4065885a04dc37e83190ca60192039c707108a0b22036c13305790196163868e80af000c2578011105e285402b87e10819015e00184af002225dc2c287c3105e285422d8871014e17b4216827306321b941888a93094a0194500804d00ae1eba032c55b01920114290405f9bae18942c58deb052639541048e23046a004a02bc5bb0259013643e81330d7d011644087ae8077034c3964003800611f456b400b88fa2b5a001c00b00062b5c56882a9043e2d0c243848905460a042c482870a82021c4cc838707121cc4150813d087e015c06a81c912fa00ec56b84890016121c56880031686021c15482a3043e0a042c483890392035402285bb0d2a031410887a303ce1fa2022cad70912002c2438ad1000626645a1808705520a8c10f8287050216241c482390a820e1c39881c901aa011411f81e7096e178c233805d022e27cc3cf82b28077)) (q (ReplayFast.packedGroup 6 0x19e03382fc80e72b4c10f81de8077032c01d40718e1e21fc27b4067899e0e8a005c14f099e002a02bce9900ad01966eb858a80c714741ef40578a3a3aba02ac4e3074d013677883e2808b3bc41cb400f858a003a020c9990ce900562a28014807f0ae4040403781de2b3a019c5d915a500c604d85fe803b028c053401186fa003617e8494801706543504007801a001c2b28ad6800f001c0818ad7133211f4003800d0016000c0088981065222540d0882f14da10d401f84c90ac20d2c230845b10e224bc44584790ddd002e3e1800308fa20bc0088981000e05d45368999112a082421680370006001c0ba847d041210b444a800d065210d43e18011090e1224231898114da266456884cb003a10b4417874b0bba1f7c2f684dd009a059c00589b4803b00c400e83a1044a024414c401d905e2664150813d0066118409b834b10e21be400e4037858a03243a4804d00621d2c3ef401d9116073a005c0410a35001e56b8487001a12241c68071000e0044005400795ae00dc3e18003105e0034218899915a2121c244847d071a118c2158009008a001c4228943127e24bc42185dd00c6007401c8055056a299c5358065142226044e0804d0b0205fc02b813680cb26dc17483d50a2501565088981097e167c4dc831705d227bc2d389c1009a0f2c3f2807302fe0152031c4870542100c1b04007808a000c006838d0912121c00480370862118c215882f13022664568845b10de075c031813d006612dc00e82210e96177429b8457090201fc445804d1372299c535873108d6001c3814063890e0a84201836080af18b434740558eda0caa026c82f130226fc0788416803b00cc3e1804d14d61814174848111160072026c7c3009a26e400789b714ce025404982e906ae12041b9877d08d501364c089f300ae0f6a022c00d006e11f4001882f1302266456884cb1402280c02288451286210c2ee85b508c221c402a80330a4222140268065043e113202ac84308fa121c4c089990542100c09f80650bda10b40428056808b000c417898108b6178a01bc329001900c630b862b0ef203a43474013930221da006c00d15ae11f2006c01315ae1334006400f84a226e2006cad716860034762800300122b444bc8ea500260c8c26d8ef115ae0a4c06e84b70912178c4cc8487010e003c383853706ea1d9c42f813f0afe18b415080450a921a3c02c8a6b0105003e2438cd515a2000c4bc8c4f020610fc3e18cbf06020c8c72a85050ab61cd40318075001e211442185ed00621efa007c387128a015429b865f027a0a840078025006d003e61d8e950dae053c0b184fb09f2348c5688e231bae18946a686a90b16343407782351bbe08ac00780d6806f022c3928752801f1a7c17780db0036128c17f86c3001d00c609f8324801b004c0818e231bae189465f8c4f029e058c27d84f900062b5c5688a9f01ba136c2448487001a3534354858b046a3a544cc83230bc62a4c76280091a4625e43e18ea506023bc41498e5519aa1b5c03b808700621c1c3d0853708ea16744a680cf0cae04845338555006e377c11580d70d3e0bbc68680da8063004c568800315ae2a7c06e84db09120c8c2f18999090e021c03b800d087e1f0c2ad87c309b60c8c54f85e31332000c56b80dd15a200c4110879d08ea167406782b5047100c619180750f86136c54f85e301921cd40018ad7090e266425b80dd152625e418881930fca00c403e813d00b214dc10c806708b225341078745027201cc0a1812102761a3c316825880fb2b443e18ad70b26100c56b854100f900360128325043e1e943ee800c810f10fc3e1832300062b5c382874b0282156c39a80c900ea00c42a48311016e0094192821f001900c60aa832309b6064c2d5864f06ce0d8c1ad820709020da41748143006101de00984db153e26640018ad701ba2a4c004897910be24f4043884510861774009885f153e26640018ad701ba2a4c004882f15a21f0c38281410112136c0c985ab00b201da044c9790b9e0c442d382a9043e165a043c5ed027e15fc31682a10b9e1a3c02c80838d0e16ac2e4407782aa2b4424382a10806071a009cad700262d0a02fc8a90f6d01163e18a0508ce033c20b80c10d1d004e56b847d002500a625187d28027000c4bb8ea5002200a410084c9008a088456880bb1a9a266474a882f12ee1d2c3a685ed10de3354509812910ee00fc7628deb1de20a4c6eb86251caa313c3108cdd0d4213ec27c86a90b16004c3a5874d0bda25dc44a82090302070c210879d02ce10cc39582c48027388c11a805f0e0e0b242db816718761cac00982ed0de61a94305841700ee29ac4dc405f887e313c31084fb09f21aa441789770e961d342f68cd510ee3b1477880870bba096429b8c3b08ae017c1a382ed06ee1a72022cad10052132401f820100223a943e18003105e25dc56b843f008a116c43b886f025212242e68a13064e0cb40e4899919aa100c0df813f011e3a5462780bb0c42353466e86a101061f0c3828319062205540c981c68107020c3838167082a0c443958a930fca01dc4428057012e0d1a041c62109f613e4354843f1d8a1f0c41789771de22b5c09b8259068614dc22b805f0a1625341a381c106ee197434e810e80ef0f6c1574045899200fc0088003105e25dc4238461133214842878871110a) (q (ReplayFast.packedGroup 6 0x25c7118087189e13ac0188a15142628442f18cd50076004401280011a4600b407a806500d21b8401380411caa10bc1c6801705e2029c00285eb022e12c44db800f056a018405d4017800625dc23e8ea5133237ac1498e95012e388c0408679011a031c0d283dd009a160c02280d70bde005c4f989b9056a1aba00bcdeb00062b1c13787af1bae1b9c00b807480232b3c5638031142a178c00e8acd0552284c508803b19aa30e46278cbf1a1a13ac00885ad05d6058417e84f908fa3a942448487000637ac1498e95012e388c6a786e3016e1aa41208e5500d21b8404787190836006c25183b509e2033406e86030cee375c2534041958e13ac6278ea51bd60a4c74a80971c4634340018c39011e0bc420d801b09460ed427880cd1bae03742538076804f34dc29386bb022e009c02582b5046e06fc15b403b958e1f6c0018977105e16ec06286950e5a0a9c01d873d12ba255422f806d03e500c600e8acd05522b1c567847d1332087c0018977105e3a540208047000216140048031007221bc2f686cd0f5e045443f887d00f5011e6f58ac7003a2b3461c8acf197e11f474a802d09d633546278d2301ea1b8404b8e2300d20bac686808702c20bf427c80651d4a122424382931a9e1b8c0488e55011d010665f8acf158e1f6c75282930b6633540514031800620bc56785410139007656682a90bb613242308ac7043e11f44cc800312ee20bc5678031017a0104021800103a2116c00e878f0bba18f425787af0bda10b40424041959e087c4cc847d0992118456682a9017a0bac686808702c2335403384f90402020c01580651d4a12242438deb05263a5404b8e231a9e1b8c13e80d11caa07440e580690dc2023c02080470d7a348c05f40419332000c4bb882f158e00e4049878f0082105c1b981550a7e0d0205fc5270d6102f656384c90fb6000c4bb882f0ba618fc34a803912ba2554220868f11160d2c2cb81d107b609f2047cdeb0179004e6f58c3905fa2b3c1758d0d02c213e40d9802b158e13ac62785730dc2025c7118069010e019423e8ea5000620bc05580af0172174c3e680cd1bae348c009839d094e11b41ee867712ba0234360857505e2023a05ec0810cf2029604680c701b9028e04b8e23017237ac61c82fd05d634340b084f9036600ac0018977105e02f46eb85e10da62b1c084808700ca313c31f8573125e129c72a80c70cee023406e409d80062b1c07282c70c52010204bc0970ace2b5a04bcad7158e000c44a895909722b3c30c87db0a12037c106841714da20bc4cc81c508ce038423085fa812330e462780738142063a031cac712b2029200fc0810cee007c00b80728053375c014400380062b5a01ac4c908c100be6f58d4f0dc617a472a80810aea375c0474003959e00bc566800315a6087c568402f958e00d465f8c390b5a2b34567800315a6159c6a782eb1a1a058417e84f90d5214ec11e838705263a543ed8e3315a2348c01b854103ee266405083ad0e6211f4752809d00a2025c08b89b91caa27d44f9824705621f543b085e91bae388c02d822b0e8e38dc0468091073a13f4031802e813b2b34567800315a6159c1c38ad10a821cc46a78c3905d634340b08035197e0bf427c86a9158e16b401b8d230142266404e80a3159e2b340018d4f18720bac6868161006a32fc17e853b09f21aa456385ad006e0eb46f586e101862b4c2b3847d1d4a2b441498e95090e12243718e5501b902766f586e1158e1f6c03480bf1c4617a41af809c806b2b3c566800315a6159c56881f70362395423e8ea51a1a30e46278ac709d6002c69180d31c46353c175816109f21aa411e82931d2a38cc05b874701ba123c0348cd50069034e5638acf0fb625641af820d14da034c4cc8728811f0e4404740e9958e16ec07440d988be0a9a02bc0670a0100be02b849d01ae3ae406c802f033503a634a81cc81a307fc33540c39c6608f4061830101a1027e1c9808d013d039e05487b481cb1834456831281c7348c5688034807700ec06085bb065d033e61c8cd500ce2b1c05982db03fd030e6f580cf1bae129a05fcdeb0cf202fa03ec2eb001613ec06184cf001900a603e82ff0051016e011805a81c31d5c56340d3958e2564395846e810337ac040408f811e06bc06b80d30b0600bc75c8e950939024e058809281bf2b1c3ed835e817f375c05f40c7847a031a06ec575036e0f74026858301b717bc06b804480cf0bac0338acc81b33af40a440d79d7a1c2a06acde10d210136762804c81a73b1417140d18dd60f02067c3bf0781033637583ce818f0efc1e7400d801a0812061c67b040902fe1c786a681770ba41e640b38016335417684bb01662b32032c1ad00c902de354853b00c902ce13484cf002102b629b89770bda2512052c0a5158d029e2d984a30f5d00a66f5802880fb37ac0bd87d100f900a6014807c814b16e4237400b80162b32051ce33047a123a050cc39158e313c275837e813f08f4373409b801a34aa04cc7db0edd025e07680eb0541024e05480b50f5d0246719823d02a5023e1c984d4811b08f4301408b92f211ca00ac4d9002902262b88776810f058402a407f98722b1c627807e810730e437f8ac680f301e4092408181fa389a03fc4eb031501f66eb818a80e71f540794007800e01cc56840778cee180a03ac3910725) (ReplayFast.packedGroup 6 0x159e001c56b800b0ace2b4c0018ac7007a0014001800b0ace2b4c0048acd002a003456387c501121324417800f108e210c42285ed029a11f4187840d0bba1b3400080f7080200e42e486bd09e6117c0658274801f002c2b38acd0025002e56b800b15a22b4c5638003001e0394316400f959a11f47528ad300222b346a68cd500ae019c68684f90d52001405b829315a600340018977105e2b1c00a8083002e335402b80671a1a13e43548005016e0a4c0018ac7142a00d42b088471caa08746eb8e23001d005e43787e103ca1f7c3db8dd70c62250c7118e55001d0036005800c802715940448ad3000625dc56387b10d9e004c454842d004200ca009c56501122b4c0018977158e1ec4367801900bd003e6f585e11a463a54686803708fe005c2538069011a031c00781a50aea0074356400d95a62b1c56b800d0c32018c53682090bba0262008cac708fa0002006cc3905d632fc17e84fb00aa313c56384eb001a00146a686a900ca2b4c56680151c4633546f58dd715a2348c071868d0456129c0638c39197e026c6eb82931d2a388c66a81b31a9a00146868017005202341c9801108fa3a92008c1a500360f74204804d0b86004c00880da800b00140058ad2800b00145668015816a02a40588ac70006022c0108003158e25e43d74005800a2b5c2668acc801f1b4c33b801e800b2b5c5a18ac7002a000c4bc800504ee01e420e4005959a33540078e551bae2b5c149847d1d4a3a5401180051a99008e56384eb197e30e417582fd09f6313c0068055005a06b42c58d2315a2388c18080e3004a3434048400f95ae11f44cc842f071a2b1c5668001004602540138051001d008e5638acd15ae2b4426d87c5064603a4011878a804f000c4bc8ac70b0a27cc4f884170c460ac42dd87e701b1008e56b8417133210bc1c684cb098a119c4db800f056a0ba41e68453159a136c217838d064610ac01f80490542016410181f0802b005456b84cd15990056566800b15a62b5c0018ac712f22b4423e80150002009a00acacd158e002c01584cb15ae2b4c3ed847d000200540018ac7015602bc06487a10c4500560058ad3159a040c71183011a9a30e465f8cd50366313c68680cf04822b1c275807d0d52000c56b847d1a46024406a86d305d60bf427d8055035a0eb40008ea50056132c74a8a9915261f6c20b80150f421e9c3828707133211d402e84af026e26dc34c8a671bae20242aa802300b6149c09d80c7011a01fc0d280110039005656b800b08fa3a940158ac70fb6375c5698acd0206388c56b82931d2a0c040128e55071a10bc00a899915ae150420b84c509962b3426d8467136e0ad42be82e904420f34188819300a500ae0448acd09b60c8c25b402780062b1c05880e6803b3a54250801c804b0354369802300b6007e063808d003d006e0d283dd0dce006a00fc39d0aea00761ee801b8bde013406b80450027066c044816a8023388c33b809e800f2b340038ad68017002c2b38ad6800b001456b400b95ae00166868d23003632fc5678ad108fa3a944cc800506020a4c74a8003158e313c050897900162b3466a8051003a2b34002832309b612dc00d805115a20aa40058ac7000625e456787db043e1224243847d133210bc1c682ad0dc615bc2b680010856004c22589b9136e004439882e900d601bc2a5805906aa193c1508481057a04fc1bc882d0df9007672a801d1a9e000400989b9056a1aba00ecc3905d634340b082fd09f2021c23f8197035a2b1c27580f5075a2b3c04b8e23031e03543698dd700b6008c052400b80362b1c56787db15a211f44cc8005000602ac05785bb0d2a09d44ae8955159a0aa4028800b01821cb432784750e7a1d040aa813309a5006e00284cd1599004e0018ac70bd627cc3d7400b8b7611ea002cad1158e00141948e55108e11f4752800312ee37ac1498e95012e388c61c82eb1a1a021c0b08acf189e13ac0058acd19aa13e400d8cbf003a000400481d71a4600b407a806500d21b84047801f158e13ac6278acf0fb6343461c85b300261794178401f808234dc69c852700e20454302401d9a9e37ac61c82eb1a1a05846278ac709d6002c27c86a9000a02cc5678cd50106090437080971c4601a405b801b197e0ca472a847d1d4a0a4c74a8d2300e6023a00dc005000625dc4178acd055212240e4813f158e12b41948847159e1f6c23e8999003621bc0948a13003a010c2c28019039607cc0aa85810a6e096405685b104da1eac549895504ba17e42bb815c803b0014423800312ee2b1c567847d095a20bc00d81d7159a0aa4244832d037e07244cc821f03ee09f4049804f039607cc0aa801d1bd630e46278ac709d6002c5678005000625dc4178cd501060bac686816109f202cc56682010056353c12086e1012e388c034884708fa12b400d886f142604a40eb808700ca0aa422183291caa1f6c7528489090e0a4c74a80ab0172220c23687cd019a348c4ae8dd7073a0e0c00b82bb07ba0234017401d882e0af42a58731048626e416584e90e460c7c3d7401b959a175c00081f1039609f200bcdeb0482129c00f4011843e1c0c155852306d5001600e8acd05522b1c61c82eb1a1a058465f82fd09f22b3c244847d1332087c00189771bd6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x404a00800900000406010840000000000081800a020000010040040000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x404a00800900000406010840000000000081800a020000010040040000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 j19 j20 j21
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x404a00800900000406010840000000000081800a020000010040040000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [30, 42, 52, 77, 85, 87, 99, 100, 107, 154, 159, 164, 173, 174, 182, 204, 207, 219, 229, 231, 234, 242] 0x404a00800900000406010840000000000081800a020000010040040000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j16.mp hpred)
  · change Q7.OrbitH7.ext p d 21 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 20) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 20 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j5.mp hpred)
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
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j17.mpr trivial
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
  · change Q7.OrbitH7.ext p d 49 ≠ false
    have hv : Q7.OrbitH7.ext p d 49 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 48) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j21.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 50 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 53 ≠ false
    have hv : Q7.OrbitH7.ext p d 53 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 77 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 12 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j19.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 82 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 17) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 17 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j20.mp hpred)
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j18.mpr trivial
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
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 91 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j14.mp hpred)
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
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
    exact (j15.mp hpred)

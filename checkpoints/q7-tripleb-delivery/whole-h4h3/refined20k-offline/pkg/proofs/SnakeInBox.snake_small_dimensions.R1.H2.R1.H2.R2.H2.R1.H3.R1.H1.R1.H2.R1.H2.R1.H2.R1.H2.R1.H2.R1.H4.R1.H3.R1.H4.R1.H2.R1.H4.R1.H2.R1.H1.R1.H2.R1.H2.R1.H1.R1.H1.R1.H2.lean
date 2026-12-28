import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x14e86c)) (leaf 0x1ee2fc5b897)) (.fork (leaf 0xe61ac31823) (leaf 0xf61ac1d82b))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x2023846f8d9)) (.fork (leaf 0x13225c4a889) (leaf 0xffdf83ee)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xf21dc39867) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1d22a452889) (leaf 0x133e604be))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x18e31461883)) (.fork (leaf 0xda1ac2682d) (leaf 0x1da3ac668cb))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1d239c64869)) (.fork (leaf 0x13e26c4b88f) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1b235c6a899)) (.fork (leaf 0x15626c45883) (leaf 0x128820))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x1f636c5d87b)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x149e8c288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x181efc2a8)) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xe21a433865) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1da39462865)) (.fork (leaf 0x1422744d88d) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1aa34c62895)) (.fork (leaf 0x1f61ec3583b) (leaf 0x12581a))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x1f23dc738d7)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x13ee76282))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1a232462889)) (.fork (leaf 0x1e61ec3a873) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1e23b4758ad)) (.fork (leaf 0x14227448821) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x1a22c448889) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x11620c05803)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x15aeae292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(pinD h 53 0 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(inc h 59 7 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1518f2)) (leaf 0x1722d454839)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xb215c2a853))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x1d639c71863)) (.fork (leaf 0x1762744d893) (leaf 0x105e04262)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1b635469893)) (.fork (leaf 0x1021e43a869) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xe615429843) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1762bc5588b) (leaf 0x1408d0))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ca354668c5)) (.fork (leaf 0xde19c2782f) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1f63ac718cb)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x15e27c4888f) (leaf 0xeadce252))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x85)) (.fork (leaf 0x1e22c457831) (leaf 0x14785e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x2b5)) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x1d61bc35863) (leaf 0x1de39c578a7))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x14622c41803) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1de2fc588af) (leaf 0x144e82286))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x19a32c6288d)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1de3ac7386f)) (.fork (leaf 0x16a2b452825) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1c23746689d)) (.fork (leaf 0x1aa2d44e895) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x1021842e821) (leaf 0xbe15c0f817)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x1626bd296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(pinD h 56 1 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(start h 2 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x16fed829e)) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0xda1a432845) (leaf 0xba15426845))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1ce394718c3)) (.fork (leaf 0x1b22844c889) (leaf 0x102dfe3fa)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1e234466851)) (.fork (leaf 0xee1cc33837) (leaf 0xcf597242))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x1f63cc69873)) (.fork (leaf 0x1d62bc568ab) (leaf 0x136e664ca))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xe21bc3584f) (leaf 0x1de3ac738e3))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1da3ac7186b)) (.fork (leaf 0x17e27c4b81f) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1f23646a8c9)) (.fork (leaf 0x19a2744888d) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x1622bc56831) (leaf 0x14d69328a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1887092ac)) (leaf 0x17a2d44e83d)) (.fork (leaf 0xf21a432829) (leaf 0x14227c4e89b))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x17a2844e895) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x17e2c4578ab) (leaf 0x141e7c284))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1d6334658c3)) (.fork (leaf 0x1e61dc39833) (leaf 0xc05792f0))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1c62cc51883) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x16a2644a893) (leaf 0x12d82a))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1722d452895) (leaf 0x15eeb6294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(inc h 54 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(inc h 61 6 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 87 [88, 85, 95] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x17aeee2a4)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0x1ce1dc34867) (leaf 0xee1cc33863))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1da3a4728c5)) (.fork (leaf 0x1b627c4d893) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1e635c698c3)) (.fork (leaf 0xfe1ec3583b) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1622b45288d) (leaf 0x13be70280))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x38c358670c818e30843046)) (.fork (leaf 0x1021c437831) (leaf 0x11b806))) (.fork (.fork (leaf 0xb212422809) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x14227c4e821) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1f636c6985b)) (.fork (leaf 0x14224447889) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x6a054)) (.fork (leaf 0x1762d4598a3) (leaf 0x1566a5290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1fe2fc5789f)) (.fork (leaf 0x1d61ac2582b) (leaf 0x17a2ec5a8b3))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1d239c728a9)) (.fork (leaf 0x14227c4d897) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1be35c63857)) (.fork (leaf 0x15226444809) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x1fe3ec758db)) (.fork (leaf 0x1de2bc5388f) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x19a3144684d)) (.fork (leaf 0xf21d439855) (leaf 0xc758730c))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x2023c4768b1)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1ae27c4b893) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xd619431843) (leaf 0xf616c1d81b)) (.fork (leaf 0x1ee2e45b897) (leaf 0x165ec4298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(inc h 57 7 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(low h 99 [100, 97, 103, 107, 67, 35] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(up h 87 [83, 71, 119] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 91 [92, 75, 123] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x16ced229c)) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0x1ca1b432863) (leaf 0xf61cc1d833))) (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x202384688a1)) (.fork (leaf 0x1422644a889) (leaf 0x101dfc260)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1a233464851)) (.fork (leaf 0xf21dc2b837) (leaf 0xcd593242))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1ee3cc71873)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x134e624c2))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1a631c61883)) (.fork (leaf 0xfa1b43284d) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x10e1e9)) (.fork (leaf 0x17e27c4d81f) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1f23646b899)) (.fork (leaf 0x15a2744688b) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x2023f4768dd)) (.fork (leaf 0x1622bc568a9) (leaf 0x14c69128a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1857032aa)) (leaf 0x1822f45689d)) (.fork (leaf 0x1d21a433865) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0x2782f03e04007a0d01601c) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x1ba2744d895) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1ea35462855)) (.fork (leaf 0x1021fc3d86f) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x1428d4))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1d234464889)) (.fork (leaf 0xf61dc39863) (leaf 0x11d80a))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x15629451883) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1a625c49883) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x12222408809)) (.fork (leaf 0x1ea2f45a8b3) (leaf 0x15deb4294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(inc h 53 7 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 25] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(bitC h 51 1 0 (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(inc h 60 7 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(low h 30 [32, 26, 22, 14, 62, 94] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 90 [89, 94, 122] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1776e75cc)) (leaf 0x1762cc5583b)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x20238440861))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1b635c698c3)) (.fork (leaf 0xfa1ec3985b) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1d62bc5582b) (leaf 0x13ae6e280))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ae324638c3)) (.fork (leaf 0x10c16f) (leaf 0xb5563234))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1d638c5586b)) (.fork (leaf 0x14227c4e899) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1be36c4d85b)) (.fork (leaf 0x10d18f) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x5602c)) (.fork (leaf 0x16e2d4598a3) (leaf 0x153ea028e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x2bd)) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0x1d61ec35863) (leaf 0x17e2ec578ab))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1b235c4b857)) (.fork (leaf 0x18628c41803) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x17e2bc5582f) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1a23344684d)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x11f88e))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x114a27)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1ba3344e85d)) (.fork (leaf 0x16e27c4c897) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x164ec2298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(prev h 56 7 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(start h 6 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 87 [85, 95, 23] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x172ede2a0)) (leaf 0x1f22e45b8b5)) (.fork (leaf 0x1ca1d436865) (leaf 0xde19c27847))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1d6394718a3)) (.fork (leaf 0x13e2744d88b) (leaf 0x103e003fe)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1ee1dc33857) (leaf 0xd159b244))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1762b45582b) (leaf 0x137e684ce))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1ca334628c3)) (.fork (leaf 0xfe1bc3584f) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1da3ac5586b)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1b23544c859)) (.fork (leaf 0x19a2744680d) (leaf 0x1298a2))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x2023e470881)) (.fork (leaf 0x1822c457891) (leaf 0x14f69728c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x18bf102ae)) (leaf 0x1822fc5b89f)) (.fork (leaf 0x2d03a03c0700d219824028) (leaf 0x1f636c5d89b))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1ce38c53867)) (.fork (leaf 0x1422744681d) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x1be3646b8c7)) (.fork (leaf 0x2022043f841) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xee1642b847) (leaf 0x112a23)) (.fork (leaf 0x17e2c4578a7) (leaf 0x142e7e284))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1d636c658c3)) (.fork (leaf 0x1e61ec39853) (leaf 0x11e88c))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x1e23bc758af)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1ba36c6685d)) (.fork (leaf 0x1aa2d44a893) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xde13c1780f)) (.fork (leaf 0x1ea2d452895) (leaf 0x1616bb296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(inc h 55 5 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(prev h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(inc h 62 6 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩,⟨(low h 52 [51, 56, 60, 36, 20, 116] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 90 [82, 74, 122] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x17e6f52a6)) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0x1ce1dc37867) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1d2394628a5)) (.fork (leaf 0x1b627c4d81b) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1b2354698c5)) (.fork (leaf 0xf61cc2d83b) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1da2c45682d) (leaf 0x13d673282))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x19231c62889)) (.fork (leaf 0xee1d439833) (leaf 0xb956b236))) (.fork (.fork (leaf 0xd216424809) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1c22844e899) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1f636c4d85b)) (.fork (leaf 0x16224446889) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x2402803004003004)) (.fork (leaf 0x16a2cc51833) (leaf 0x149862)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x2023045e8a1)) (.fork (leaf 0xfa1b435865) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1e23a473869)) (.fork (leaf 0x1be2844f88f) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x13623445883) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1de2bc4782f) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1ea1d439865) (leaf 0x120890))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1722a453889) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x15a29416825)) (.fork (leaf 0x16e2cc53897) (leaf 0x168eca29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(inc h 58 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 57 [58, 59, 25] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 89 [90, 81, 25] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 96 [94, 80, 128] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 91 [89, 83, 75] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x16bed029c)) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0xd219431825) (leaf 0x1622bc1882f))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x2023846c8d1)) (.fork (leaf 0x1722644b889) (leaf 0x130830)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1c2344668c9)) (.fork (leaf 0xf21dc39837) (leaf 0x121812))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1f63dc79873)) (.fork (leaf 0x1d22c454889) (leaf 0x1346614c0))))) (.fork (.fork (.fork (.fork (leaf 0x103115) (leaf 0x1a631461883)) (.fork (leaf 0xe21b43282d) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1e23a4728a9)) (.fork (leaf 0x13e26c4b81f) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1c23646b899)) (.fork (leaf 0x13a2444688b) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x2023f47d8ed)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x14585a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1558fa)) (leaf 0x1822f45a8ad)) (.fork (leaf 0xd219c32849) (leaf 0x17a2d44e895))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1ca31452865)) (.fork (leaf 0x1422744d81d) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1ea35469855)) (.fork (leaf 0x104a07) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x13f6774ec))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0d813) (leaf 0x1d232462889)) (.fork (leaf 0xea1cc29833) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1c22844e821) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x16625449883) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0x14620c11803)) (.fork (leaf 0x1e62dc59893) (leaf 0x14a8e4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(inc h 53 5 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 1 (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(pinD h 60 1 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 77] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x176ee65ca)) (leaf 0x1722d44c839)) (.fork (leaf 0x390360680ca18822024) (leaf 0xee1cc2b853))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1e639c718a3)) (.fork (leaf 0x1762744d88b) (leaf 0x106605262)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1e6354698c3)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x123896))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1762bc5582b) (leaf 0x13a66d280))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x3883906a0c818a30842044)) (.fork (leaf 0xfe1bc2782f) (leaf 0xb4561234))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1f63ac7186b)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1be36c6585b)) (.fork (leaf 0x15e27c4780f) (leaf 0x12a824))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x87)) (.fork (leaf 0x10e1b1) (leaf 0x152e9e28e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x2b9)) (leaf 0x17e2ec5783f)) (.fork (leaf 0x1d61bc3584b) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1b235c63857)) (.fork (leaf 0x14624c41803) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xee15c23817) (leaf 0x2023e4748d9)) (.fork (leaf 0x15e2ac5382f) (leaf 0x145683286))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1a23346288d)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xc4d82302))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x1de3ac5786f)) (.fork (leaf 0x16e2bc548a7) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1ba3546689d)) (.fork (leaf 0x13e2644b893) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xee15c1b817)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x14c868)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(prev h 56 6 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(low h 98 [97, 100, 106, 114, 66, 34] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(forced h 2 1 (by decide))⟩,⟨(bitC h 23 1 0 (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(start h 4 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 11] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(up h 119 [117, 87, 55] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x150870)) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xd219422825) (leaf 0xea1942a845))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x1e63ac728e3)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x1035ff3fc)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xfe1dc2b837) (leaf 0x122894))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x1e634c59873)) (.fork (leaf 0x1d62b4558a3) (leaf 0x1376674cc))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1aa324628c3)) (.fork (leaf 0xe21bc2782f) (leaf 0x1f63cc758e3))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1f63b47586b)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1f23646a899)) (.fork (leaf 0x19a2b44e88d) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x2023fc70881)) (.fork (leaf 0x1e22c4578a9) (leaf 0x14685c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x15787e)) (leaf 0x17a2b44e83d)) (.fork (leaf 0x1d21a432849) (leaf 0x1ba36c4e89b))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1ee39c71867)) (.fork (leaf 0x1422744a81d) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x2022043f879) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xb215c29817) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1de2c4578ab) (leaf 0x14267d284))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1b63346588b)) (.fork (leaf 0xf61cc31833) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x16a2a4528a3) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x16a2744a893) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x1be17c2b84f) (leaf 0xda1341680d)) (.fork (leaf 0x1ea2e45a895) (leaf 0x14b866)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(pinD h 55 0 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 87 [88, 85, 119] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 111] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 90 [92, 74, 122] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1538f6)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0x1ce1bc33863) (leaf 0x2023c440871))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1da3a472865)) (.fork (leaf 0x1b627c4d88b) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1e636c698c3)) (.fork (leaf 0xf61cc3583b) (leaf 0x124898))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1da2c45688d) (leaf 0x141852))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1131c7)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xb8569236))) (.fork (.fork (leaf 0xb214424809) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1c22844f899) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1f636c6585b)) (.fork (leaf 0x1a224447889) (leaf 0x12b826))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x2102202402803004)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x1576a7290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x2023045f8b1)) (.fork (leaf 0xe21b435865) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1be2844f897) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1be35c4b857)) (.fork (leaf 0x1922a444809) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x1f63cc758bb)) (.fork (leaf 0x1de2fc5788f) (leaf 0x148689288))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1da3344684d)) (.fork (leaf 0xfa1d439855) (leaf 0xc8589310))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x2023c4748b1)) (.fork (leaf 0x15229c52889) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1ae2dc4f897) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xe619431843) (leaf 0x14227c1081f)) (.fork (leaf 0x1ee2fc5b8b3) (leaf 0x14d86a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(pinD h 58 1 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(bitC h 34 1 3 (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 87 [95, 71, 119] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 91 [89, 95, 123] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x14f8ee)) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0x1ca19431825) (leaf 0x17e2ec1f83b))) (.fork (.fork (leaf 0x7a0ec1981b) (leaf 0x1d639c728e3)) (.fork (leaf 0x1b22644a889) (leaf 0x1025fd3f8)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1c234466851)) (.fork (leaf 0xfe1dc39837) (leaf 0xce595242))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1762bc568ab) (leaf 0x13666527e))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1a632c61883)) (.fork (leaf 0xda1942682d) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1f63b4758e3)) (.fork (leaf 0x13e25c4781f) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1c23646a899)) (.fork (leaf 0x19a2b44688b) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x1622bc56891) (leaf 0x14ce9228a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x15687c)) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x1d21c434865) (leaf 0x1be35c4f897))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1d239c71867)) (.fork (leaf 0x13a26c4681d) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1021fc3b83f) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x14167b284))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xee1cc31833) (leaf 0xbf57723a))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1c629451883) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1c23746d89d)) (.fork (leaf 0x1a62cc49883) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x15222414809)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x15e6b5294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(pinD h 54 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 13] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1528f4)) (leaf 0x1762ac4d83b)) (.fork (leaf 0xde1a433827) (leaf 0xea1cc32863))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1ca38c62865)) (.fork (leaf 0x1b62744d81b) (leaf 0x132834)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1b635c69893)) (.fork (leaf 0xfa1ec3583b) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1d62ec5588b) (leaf 0x13b66f280))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1021c437869) (leaf 0xb6565234))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1f63ac5586b)) (.fork (leaf 0x1822844f89d) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1b634c6585b)) (.fork (leaf 0x11318f) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x5d03a)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x148860)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x63e)) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0x1d61ac3182b) (leaf 0x1f63ac5d8ab))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1f23a4738e5)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x13583a)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1ae34c4b857)) (.fork (leaf 0x15224444809) (leaf 0x12789e))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x1fa3ec758db)) (.fork (leaf 0x1de2bc5582f) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1da3346288d)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0xde13c25847) (leaf 0x2023c4768e9)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1ae2dc4c897) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xce19431823) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x1656c3298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(pinD h 57 1 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(pinD h 25 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(finish h)⟩,(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x173ee02a0)) (leaf 0x1822e45b899)) (.fork (leaf 0x1ca1d432825) (leaf 0xbe16c2784b))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x1d639c718c3)) (.fork (leaf 0x1b627c4e89b) (leaf 0x1318b2)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1b6354698c3)) (.fork (leaf 0x106a0b) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1762bc558a3) (leaf 0x1386694d0))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1aa334648c5)) (.fork (leaf 0x1de1bc3584f) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1f63bc7586b)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1ba36c698cb)) (.fork (leaf 0x13e2444788b) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x20238460881)) (.fork (leaf 0x1e22c457891) (leaf 0x15069928c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x18ff1862e)) (leaf 0x17e2ec5b8af)) (.fork (leaf 0x1d61bc3686b) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1ba2844e81d) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1be3646b897)) (.fork (leaf 0x2022043c841) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1de2c4578a7) (leaf 0x1438d6))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1d636c6584b)) (.fork (leaf 0x1e61cc31833) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1aa2744c895) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0x13a2540e815)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x161ebc296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(inc h 55 7 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 109 [110, 105, 101] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(prev h 63 7 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1548f8)) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1ce1bc33827) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1d239452865)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0x104121) (leaf 0x1ba35469895)) (.fork (leaf 0x1f61ec3983b) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x1f23dc798e7)) (.fork (leaf 0x15a2944682d) (leaf 0x13de744e6))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1b232463889)) (.fork (leaf 0xf61d439863) (leaf 0xba56d236))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1822844e891) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x16228448889) (leaf 0xf15db256))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1762dc598a3) (leaf 0x159eac292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x202304588a1)) (.fork (leaf 0xda1ac3282d) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1be2fc5089f) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x13623c45883) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x1f63ac6d87b)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xfa1d432855) (leaf 0xca58d240))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x1f63d479873)) (.fork (leaf 0x1622a452889) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1141df)) (.fork (leaf 0x114197) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1ee2dc59897) (leaf 0x1696cb29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(pinD h 59 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 1 (by decide)),(up h 106 [105, 110, 74] (by decide))⟩,⟨(up h 61 [57, 29, 125] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(up h 125 [117, 109, 61] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 11] (by decide)),(bitC h 46 1 3 (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 91 [89, 75, 123] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x14e8ec)) (leaf 0x17e2dc4b837)) (.fork (leaf 0xda1a432863) (leaf 0x1622b41882d))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x2023846f8a1)) (.fork (leaf 0x1422644b889) (leaf 0x1005f93f0)))) (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xf21dc39857) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1722c454889) (leaf 0x13466127c))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600a804) (leaf 0x19631461883)) (.fork (leaf 0xe21b43284d) (leaf 0x1f63ac6d8cb))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1d239c54869)) (.fork (leaf 0x1be27c4d897) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1b235c6a859)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x1288a0))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x10ea1b)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x149e8c516)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x15587a)) (leaf 0x17a2ec5689d)) (.fork (leaf 0xf21a433865) (leaf 0x17e2bc4f88f))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1ea39462865)) (.fork (leaf 0x17a2844e89b) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1aa34c62855)) (.fork (leaf 0x1f61ec2d83b) (leaf 0x12589a))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0x1f23dc738b7)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x13f677282))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1b232462889)) (.fork (leaf 0xea1cc31833) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1822844e821) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x340580a012223846010) (leaf 0x12c828))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x12620c09803)) (.fork (leaf 0x1e62dc598a3) (leaf 0x15b6af292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(pinD h 53 1 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩,⟨(up h 50 [49, 52, 54] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 22 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [12, 14, 2, 26, 42, 74] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(conC h 6 (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 78 [77, 80, 94] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x176ee62a2)) (leaf 0x1f22e45a899)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xea1cc2a853))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1e639c718c3)) (.fork (leaf 0x1b62744d893) (leaf 0x105e04406)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1b635469853)) (.fork (leaf 0x1021e434859) (leaf 0x123816))) (.fork (.fork (leaf 0xe615429813) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1d62ec578ab) (leaf 0x139e6c280))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1aa33462845)) (.fork (leaf 0x1de1bc3384f) (leaf 0x11a804))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1f63ac718ab)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x1be36c6985b)) (.fork (leaf 0x15e27c4788b) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x7)) (.fork (leaf 0x3603c0600b11582a048030) (leaf 0x1478de)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x2b7)) (leaf 0x17e2ec5789f)) (.fork (leaf 0x1d61ec3786b) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1b235c63897)) (.fork (leaf 0x18622c41803) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0x2023e47a8d9)) (.fork (leaf 0x15e2ac5388f) (leaf 0x144e82502))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1da344668c5)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xc4581300))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x1fe3bc758af)) (.fork (leaf 0x15e2a4538a3) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x16a2744a815) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1021842c821) (leaf 0x13e25c0f817)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x1626bd578)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(inc h 56 6 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(forced h 2 0 (by decide))⟩,⟨(low h 88 [86, 84, 96, 72, 120, 24] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(start h 3 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1706d929e)) (leaf 0x1822e45b8b5)) (.fork (leaf 0xea1a432825) (leaf 0xda19426845))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0x1ce394718a3)) (.fork (leaf 0x1b22e44c889) (leaf 0x1035ff260)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1a233448851)) (.fork (leaf 0xee1cc2b837) (leaf 0x122814))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x1e638c69873)) (.fork (leaf 0x15e2b45582b) (leaf 0x13766727e))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x19a324628c3)) (.fork (leaf 0xe21bc3384f) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1f63b4758ab)) (.fork (leaf 0x1be27c4b81f) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1b235464859)) (.fork (leaf 0x19a2b44888d) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1822c4578a9) (leaf 0x14d693524)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x188f0a2ac)) (leaf 0x1fa2f45689d)) (.fork (leaf 0x1d21e434865) (leaf 0x17a2ec4e89b))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1d239c638a7)) (.fork (leaf 0x1ba2844e895) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x2022043f87d) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1622bc5588f) (leaf 0x141e7c4f6))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1d636c668cb)) (.fork (leaf 0xf61cc31853) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1da394668ad)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1aa2644a893) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x13a2340e80d)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x15eeb656a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(inc h 54 7 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 117 [118, 125, 85] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(inc h 61 7 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 87 [88, 85, 71] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x153876)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0x1ce1a433827) (leaf 0xf61cc35863))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1da3a4728a5)) (.fork (leaf 0x17627c4d88b) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1e635c69893)) (.fork (leaf 0xf61cc3585b) (leaf 0x124818))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1da2c4568a5) (leaf 0x13be704de))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x10d1c7)) (.fork (leaf 0x1021c434831) (leaf 0xb7d68236))) (.fork (.fork (leaf 0xd212422809) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1822844f899) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1b634c4d85b)) (.fork (leaf 0x16224447889) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x79072)) (.fork (leaf 0x1762d459893) (leaf 0x156ea6290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x118a2f)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x1d239c72869)) (.fork (leaf 0x14227c4b88f) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ee37c6b857)) (.fork (leaf 0x19226444809) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x1f63cc758db)) (.fork (leaf 0x15e29c4782f) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1da3746684d)) (.fork (leaf 0xfa1d439865) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x2023c4748d1)) (.fork (leaf 0x1ce2bc53827) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x12f82e))) (.fork (.fork (leaf 0xd619431823) (leaf 0x1422741081d)) (.fork (leaf 0x17e2dc598a7) (leaf 0x165ec4586)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(pinD h 58 0 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(bitC h 34 1 0 (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(conC h 11 (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 91 [89, 95, 83] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x14f86e)) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0xca18c22825) (leaf 0x1722dc1c837))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1722644a889) (leaf 0x1025fd260)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1c234466891)) (.fork (leaf 0xfe1dc39857) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1ee3cc69873)) (.fork (leaf 0x15e2b4558a3) (leaf 0x13f8ce))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1c631c61883)) (.fork (leaf 0xfa1b43282d) (leaf 0x1f63cc6d8d3))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1f63bc768eb)) (.fork (leaf 0x1be27c4b88f) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1c23646a8c9)) (.fork (leaf 0x19a2744688b) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1822c4578ad) (leaf 0x14c691520)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x185703604)) (leaf 0x17a2d45689d)) (.fork (leaf 0xe21a432829) (leaf 0x17e2dc4f897))) (.fork (.fork (leaf 0x10613d) (leaf 0x1d239c718c7)) (.fork (leaf 0x17a2744d88d) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1021fc3b86f) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x140e7a284))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1d236464889)) (.fork (leaf 0x1e61ec3b873) (leaf 0x11d88a))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x16629451883) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1c23746d8cd)) (.fork (leaf 0x16626c49883) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0x1322240c809)) (.fork (leaf 0x1ea2d4598a5) (leaf 0x15deb4566)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(pinD h 54 0 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(prev h 60 7 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩⟩,⟨⟨(bitC h 29 0 2 (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 78 [77, 70, 94] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 90 [89, 82, 122] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x152874)) (leaf 0x1762cc4d83b)) (.fork (leaf 0xee1bc34867) (leaf 0xd219c32863))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1da39471865)) (.fork (leaf 0x1762744d81b) (leaf 0x10760740c)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xfa1ec3983b) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1d62ec558a3) (leaf 0x13ae6e4da))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ce324638c3)) (.fork (leaf 0x1021c43786d) (leaf 0xb5d64234))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1f63ac6586b)) (.fork (leaf 0x14227c4e891) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1b634c6589b)) (.fork (leaf 0x11218f) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x5a034)) (.fork (leaf 0x16e2d459893) (leaf 0x1546a128e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x2bf)) (leaf 0x17e2dc5783f)) (.fork (leaf 0x1d61ac3184b) (leaf 0x1de3ac578ab))) (.fork (.fork (leaf 0x10b13f) (leaf 0x1e23a4738e5)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ae34c63857)) (.fork (leaf 0x13224444809) (leaf 0x12781e))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x1fa3ec798db)) (.fork (leaf 0x15e2ac4782f) (leaf 0x145e84506))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1da374668c5)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xc658523e))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x2023c4778d1)) (.fork (leaf 0x16e2bc538a3) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1ae27c4c897) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xce19431843) (leaf 0x13a26c0e81b)) (.fork (leaf 0x17e2e45b897) (leaf 0x164ec2582)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(pinD h 57 0 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(prev h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(start h 7 (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 102 [98, 110, 118] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1736df2a0)) (leaf 0x1722dc5a839)) (.fork (leaf 0xea19422825) (leaf 0xee19c2b847))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x1e63ac738e3)) (.fork (leaf 0x17627c4e89b) (leaf 0x131832)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1ae35469893)) (.fork (leaf 0x1ee1dc2b837) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xae15429813) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1d62b45588b) (leaf 0x13866927e))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1ca354628c3)) (.fork (leaf 0xde1ac2782f) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1f63bc758e3)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1be3746d8cb)) (.fork (leaf 0x19a2b44680d) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x2023c470881)) (.fork (leaf 0x1822c457831) (leaf 0x14fe9828c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x18c7112ae)) (leaf 0x1822fc5789f)) (.fork (leaf 0x10c169) (leaf 0x17a2d4568a5))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1ee39c63867)) (.fork (leaf 0x17a2844e81d) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x2022043c861) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xee1642b817) (leaf 0x2023e47b8f5)) (.fork (leaf 0x1622bc5388f) (leaf 0x142e7e4fa))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1d636c6588b)) (.fork (leaf 0xe618c29833) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x1e23bc738af)) (.fork (leaf 0x16a2b4548a5) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1fa3746d89d)) (.fork (leaf 0x16a2744c895) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0xba1540e815)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x1616bb574)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(inc h 55 6 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 50 [58, 34, 18] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(inc h 62 7 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩,⟨(bitC h 51 0 5 (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x154878)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0x1ce1bc33847) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1d239462865)) (.fork (leaf 0x1b62ec4d893) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0x240280300400420700c010) (leaf 0x1ea3646a8d3)) (.fork (leaf 0x1f61ec3985b) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xb215422815) (leaf 0x1ea3545a875)) (.fork (leaf 0x1da2b45288d) (leaf 0x13de74282))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1a232463889)) (.fork (leaf 0x1e61dc3a873) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1422744c821) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1a224446889) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x640a813024043084)) (.fork (leaf 0x1e62d459893) (leaf 0x1498e2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x2023045c8b1)) (.fork (leaf 0xda1ac3284d) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1f23a4738c9)) (.fork (leaf 0x14227c4781f) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1c23646b8d5)) (.fork (leaf 0x15623445883) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x148e8a512))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xf21d432855) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x1ee3d479873)) (.fork (leaf 0x1d22a453889) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x3bc3f8700df1ac3384f05e)) (.fork (leaf 0x111197) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x620bc1682b)) (.fork (leaf 0x16e2cc53837) (leaf 0x168eca592)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(pinD h 59 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [14, 12, 8, 32, 48, 80] (by decide)),(up h 106 [105, 108, 122] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 96 [92, 88, 128] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 19] (by decide)),(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩,⟨(bitC h 10 1 2 (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 91 [89, 83, 27] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x16c6d129c)) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0xda19431845) (leaf 0x7e0ec1b833))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x2023846c8a1)) (.fork (leaf 0x1b22644b889) (leaf 0x1308b0)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1e2344668c9)) (.fork (leaf 0xf21dc33857) (leaf 0x121892))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x1d22e454889) (leaf 0x134e6227c))))) (.fork (.fork (.fork (.fork (leaf 0x105115) (leaf 0x1c631461883)) (.fork (leaf 0xe21b42682d) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x18a19422843) (leaf 0x3d03e0780e91c832054068)) (.fork (leaf 0x13e26c4781f) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1f23646b8c9)) (.fork (leaf 0x19a2444688b) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x2023f47d8bd)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x14be9028a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x184f022aa)) (leaf 0x1822f45a89d)) (.fork (leaf 0xd219c32829) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x17a2744d895) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1ea3646a855)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x142854))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1b234464889)) (.fork (leaf 0x1e61d439833) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1da3ac728ad)) (.fork (leaf 0x14e29451883) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1a625449883) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x18620c21803)) (.fork (leaf 0x17a2d4598a5) (leaf 0x15d6b3294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(inc h 53 6 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 2 (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 34 [33, 50, 98] (by decide)),(low h 116 [114, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(inc h 60 6 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 90 [89, 94, 82] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1776e72a2)) (leaf 0x17a2ec5983b)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x1b23542c855))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1b62744d88b) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1e635469893)) (.fork (leaf 0xfa1ec3986b) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1d62bc5588b) (leaf 0x13a66d4d8))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x10e1c5)) (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x1d638c6586b)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1f637c6d85b)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x4f01e)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x15369f28e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x2bb)) (leaf 0x17e2dc5789f)) (.fork (leaf 0x1d61bc3582b) (leaf 0x1da3ac568ab))) (.fork (.fork (leaf 0x17e0fc1b81f) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ee3646b857)) (.fork (leaf 0x18624c41803) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x17e2bc5588f) (leaf 0x145683504))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1da3446688d)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x11f80e))) (.fork (.fork (leaf 0xde14427847) (leaf 0x1de39c5786f)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1fa3746689d)) (.fork (leaf 0x16e2644b893) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x4207c0e81b)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x14c8e8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(inc h 56 7 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(bitC h 33 1 0 (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(start h 5 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 95] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1508f0)) (leaf 0x1722dc5a899)) (.fork (leaf 0xea1b432845) (leaf 0xbe15c27847))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x1d6394718c3)) (.fork (leaf 0x13e2744d893) (leaf 0x103e00260)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1ae354698c3)) (.fork (leaf 0xee19c2b837) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xae15429843) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1d62ec568ab) (leaf 0x137e6827e))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1aa334628c3)) (.fork (leaf 0xde1ac3384f) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1da3ac6586b)) (.fork (leaf 0x1be27c4781f) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1f23646a859)) (.fork (leaf 0x15a2744680d) (leaf 0x129822))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x2023e478881)) (.fork (leaf 0x1622bc54831) (leaf 0x1468dc)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1578fe)) (leaf 0x1822fc5b8af)) (.fork (leaf 0x1d21a432829) (leaf 0x1be36c4f89b))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1ce38c63867)) (.fork (leaf 0x17a2844e88d) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0x2482901a02c05009411004) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x2022043f861) (leaf 0x12681c))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1622bc5582f) (leaf 0x14267d4f8))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1d63346588b)) (.fork (leaf 0x1e61ec39863) (leaf 0x11e80c))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x1e23bc758e7)) (.fork (leaf 0x16a2b4528a3) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1aa2744a893) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1ea2f45a8a5) (leaf 0x160eba296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(pinD h 55 1 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 50 [54, 58, 34] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 26, 2, 82] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 87 [88, 85, 23] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 90 [94, 82, 122] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x17def42a6)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0x1ce19c31827) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1ea3a472865)) (.fork (leaf 0x17627c4d81b) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1e636c69893)) (.fork (leaf 0x1f61ec3986b) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1622b44682d) (leaf 0x1418d2))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1181c7)) (.fork (leaf 0xf61dc3a873) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0xd214424809) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1822844e899) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1b632c4d85b)) (.fork (leaf 0x14224446889) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x610a212422843084)) (.fork (leaf 0x1e62d4598a3) (leaf 0x157ea8290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x2023045f8a1)) (.fork (leaf 0xe21b43582d) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1e23a4738a9)) (.fork (leaf 0x14227c4b81f) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1ae31c4b857)) (.fork (leaf 0x11e23445883) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x1f63cc7587b)) (.fork (leaf 0x17e2bc4782f) (leaf 0x148689510))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xea1cc32855) (leaf 0x120810))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x2023c4688b1)) (.fork (leaf 0x1622a453889) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1be36c4f85f)) (.fork (leaf 0x16e27c4b817) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xe619431823) (leaf 0xda19416825)) (.fork (leaf 0x17e2dc59837) (leaf 0x1686c929a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(inc h 58 6 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 61 [57, 53, 125] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(bitC h 34 1 5 (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(up h 125 [121, 117, 61] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 111 [109, 79, 47] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 91 [89, 95, 27] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x16f6d729e)) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0xea1b434865) (leaf 0x20230440841))) (.fork (.fork (leaf 0xf60f41d833) (leaf 0x1e639c728e3)) (.fork (leaf 0x1722844c889) (leaf 0x102dfe260)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1e234466891)) (.fork (leaf 0xee1cc33857) (leaf 0xced96242))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x1f63cc71873)) (.fork (leaf 0x15e2b45588b) (leaf 0x136e6627e))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1c634c61883)) (.fork (leaf 0xfa1b42682d) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1da3ac718ab)) (.fork (leaf 0x1be2fc4f897) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1c23646a859)) (.fork (leaf 0x15a2744888d) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1e22c4578ad) (leaf 0x14ce92522)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1568fc)) (leaf 0x1fa2f45a89d)) (.fork (leaf 0xf21a432849) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1de3a4738c7)) (.fork (leaf 0x17a2744d81d) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1021fc3783f) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1622bc558a7) (leaf 0x14167b4f4))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1b6334658c3)) (.fork (leaf 0x1e61dc39863) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1662ac51883) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x3485909a12c25049812) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x19222424809)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x15e6b5568)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(inc h 54 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 61] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x17a6ed2a4)) (leaf 0x1f62ec4d83b)) (.fork (leaf 0x1ce1bc34867) (leaf 0xde1ac33863))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x17627c4d893) (leaf 0x1328b4)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1b635c69853)) (.fork (leaf 0xfe1ec3983b) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1d62ec5582b) (leaf 0x13b66f4dc))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1021c437851) (leaf 0xb6d66234))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1d632c5586b)) (.fork (leaf 0x1c22844f89d) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1f636c6989b)) (.fork (leaf 0x12223c46889) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x6704e)) (.fork (leaf 0x16e2d459833) (leaf 0x1488e0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x17e2dc4f83f)) (.fork (leaf 0x1d61ec3584b) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1d239c728c9)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1be35c63897)) (.fork (leaf 0x19224444809) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x1fe3ec798db)) (.fork (leaf 0x17e2bc5382f) (leaf 0x146685508))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1da3346284d)) (.fork (leaf 0xf21d439865) (leaf 0xc758723e))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x2023c4768d1)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1c237c6b89f)) (.fork (leaf 0x16e27c4b893) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x13e26c0f81b)) (.fork (leaf 0x17e2e45b837) (leaf 0x1656c3584)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(inc h 57 6 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 91 [92, 95, 27] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x151872)) (leaf 0x1822e45a8a9)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xde1ac2784b))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1d639c718a3)) (.fork (leaf 0x13e2744d81b) (leaf 0x105603262)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1021e43b869) (leaf 0xd259d338))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1d62bc558a3) (leaf 0x140850))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ca354648c5)) (.fork (leaf 0xfe1bc3384f) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1de3ac5586b)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1f63746d85b)) (.fork (leaf 0x15e2444788b) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x5)) (.fork (leaf 0x1622bc48831) (leaf 0x150e9a28c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x2b3)) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x1d61b43582b) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x17a2744681d) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1be3646b857)) (.fork (leaf 0x12622c41803) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xae14c23817) (leaf 0x2023e47b8d9)) (.fork (leaf 0x17e2c45788f) (leaf 0x144681286))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1a2334658c5)) (.fork (leaf 0x1e61cc29833) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x1de3ac738af)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1c23746a89d)) (.fork (leaf 0x1aa2d44c895) (leaf 0x12e82c))) (.fork (.fork (leaf 0x1021842e859) (leaf 0x7e0dc0f817)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x161ebc576)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(pinD h 56 0 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(start h 1 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 102 [101, 104, 98] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1816fb2a8)) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1ea3b472865)) (.fork (leaf 0x1422744d895) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1ea354698c5)) (.fork (leaf 0xf61ac2d83b) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1da2b45282d) (leaf 0x13e675282))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1d232463889)) (.fork (leaf 0xf61d439853) (leaf 0xbbd702de))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1c22844e891) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x1a228448889) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1762dc59893) (leaf 0x15a6ad292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xfa1b43582d) (leaf 0x1ba36c668cb))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1f23a473869)) (.fork (leaf 0x1be2844f81f) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1f23646b8d5)) (.fork (leaf 0x15623c45883) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x1f63ac5d87b)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1ea1d432855) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1722a452889) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1181df)) (.fork (leaf 0x117197) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1ee2dc59837) (leaf 0x1696cb594)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(inc h 59 6 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 106 [105, 98, 122] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(up h 125 [117, 93, 61] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(bitC h 46 1 5 (by decide))⟩,⟨(bitC h 10 1 5 (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 91 [89, 123, 27] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2ea42ca8acd0e850d9616182bd03e10ca6165832886c7081436b87150da50d7e10281f90dde1b4a1a3c37f06f607f21a1c9eb13e22efa197c97d065d0d06198833303e10cfe5a088ad14f6297a19dc1b112a20cbe4c081fe86530b1c0f84323823a047c0fe431b865a0cac0f841b1976225340d8895086130c8c19081f0860f0c0c18481fc860b4174836426584ca3aea180c2651d710bf61328eb685df099475a42eb84ca3aca10ec21d1b9d0ba610e8dcc85bb08746e542db843a372216cc21d1b8d08961128dc0857708946df42b9844a36f215bc2251b750ad61128db8844f089c6d142b3844e3682158c2271b3d0abe1138d9c855b089c6cd42ab8016364a154c2491a790a9e1248d3a8533092469c4295849234da145c22f1a3508d611a8d0a851308d46844239847233f2125c23919f508a6676824b0452337a143c24b19b509ee5d285a682af2e7c0ab427987a6043a13bc6e70f0509d63c486db0e9101ce03981f084e7080c2ec89210b9d09c60898ba684df3b347678267854e2eba132ceaf00023ac212ecda50dc2369a12cc813102a205c40c81ff04ab242c4878bbe84a72e9c5d7805705fe018c0894031974e043c01881148487289c51481fa84670c5c1bd829506e508c66898d150457178c5d542279b2e08146cc42259b6a1bcc6db42219b4a2fe46d341879ba2374c0c38713175108766e1820b1b8904066c18d8117e6355a005c00b1afa35b2005c2530202092469f82471a62090c69082351a2208941108227045608c410e800b20d641a4650400b801632ba10ec21d197908c61188cc6845708ac66a4227844e3392110c22119e908961198d0282030924123822f046a08e46a98d551a82350c69e8d2d1a5e348c68e8d0b19fa0404114822519ba337c66c8ccd01ea332a080cced19ce04045d342538492091c1178d671ad2355c1268d4f1a7a34bc68d8d1317ba3452126cd571a822fac6a1424b849633241008cca8497089466642499a66081c69a4247845e090c68f422f848e09241178229044a33bc6788ce919ba337c66c8ccd01e6332a124c23919fd091e11a8d0c8487090c11c82331a01090e11a8d0e847333dc0018cf8846b34141018d06846708841178cf28443089c1108ce2844f08ac1138cd2845708c41158cc4846308c4119906920ce327a119c00b195908c610e8cba845f08841148ce08443089c1108cd0844f08ac1138cc2845708ac117906720ca3272117c00b195508ae10e8cb8845308841128cce8443089c1108cc0844f089c114906520c6326a114c00b1951089e10e8cb6844b088465f8225044e418482f8c96844f002c6524225843a32ca110c221044a418c8308c98844b002c6534221996a08765d18cb080172e7c6514009801230ec005421b801230e40054217801230dc0054213801230d4005420f801230a400540078012303c0054005800a2f3c003420b800a2f340034207800a2f2c0034003800a2f24003400180022f1c001420580022f14001420380022f0c001420180022f0400141ff974a2e845dd41fd97462e7c5dc41fb97422e945db41f1973e2e8c5da41ef80162e5c00441eb9722002a0f4cb8d0015079e5c3800a83c72d6c00541df95ee002a0eccaf500150756579800a83a3282400541c7940e002a0e2ca050015070e501800a837b280400541b99196001a0dbc8c9000d06d646380068367231400341b19186001a0c0c8c1000d05f645f800682f322f400341759176001a0b9c8b9000d05c6445800282df221c001416d9102000a0b5c87d001505a643c800a82cf21d400541658e0e001a0b1c705000d057e381800682bb1c04003415b8dfe001a0a7c6fd000d053637d800682971b3400141498d96000a0a3c6c70005051630980068287184400341418c1e001a09fc60d000d04f630580068277182400341398c0e001a09bc605000d04d6301800682631804003412b8b82001a093c5bf000d04362de8006821716ec00341098b72001a083c5b7000d04162da8006820716cc00340ff8b62001a07ec5af000d03e62c0800281ef15f400140f58af2000a079c577000503a600385750009039600385730009038e00385710009037e003856f00090376003856d00090366003856b0009035e00185690001035600185670001034e0018565000103160018563000102f60018561000102de001855f000102be004855b001502ae0048559001502a600485570015029e00485550015029600485530015028e2a780088143152c004409f8962002204ec4ad0011025e1f0800881270f7c004409187ba0022046c2b90009022e15a800481130acc002408785620012042c2ab0009020e154800480fb09ec000407b84e2002203cc173000901de0b8800480eb05bc0024073828e0002038c0a9000901be053800480db0294002406b81460012034c09f0009019e04e800480cb01cc002406380e2001202cc06f0009013e0368004809301ac002404780d20012019c067000900c60328004805f018c002402d80660002015c031000100a60178000804f00ac0004025804e0002011c025000100860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e0028019000d005600080170005004e00080150005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x111c24744b394d629b425b84b28af3016c5d7439584060e520fcc1ed03f115de5608ad7156d09d613a8ba884d30984134457586ea2f841b7457397561f9462487e28ae3177c1038823132a1852056c207015915be3f08baa8adb1f7c5d5456b8fca2eaa003c00710fd0d261a48bb08ad30004448456784262be210bc21716cd151e00288cc8437086c2a34565840e18522b1c953176109f6000827c8ac3026c5d285f88abf25445d8455d841e282a1a5c34b17610d361a68bb086a30d445d8455b84161c222acc201006912d610984b4835f06bc5d441a983522ea20d2c1a5175106ae0d58ba8835b06b45d44205840a1b4a17cc2f9175d155e3a38ba88aab1d0c5d4455384362e2a17bc2f7175d00260048b928aa31f745d5411182222e9a087c10f174d153e10185ce8a9b00242a842b197521c445668746853308143dc86eb0da50136026859b175108e615882991b1604046c68ba71ada35c46ad82391a8203346a14299853235b22a5cbab0bc22cb437087dc834f069c5d442cf859e0b540f845499082178433445459c0a1e4470343f387e607c208ac115174d09de3c482768a8726344ca8bbe8a832b7c29fcab919022ac228cc51919d50a6614c8d7489f313e4818453d89f240ba118c2311a2d13ee27d8d268a772eac2ef85399756205c3f04537893e124c5de4535a0162b84806430b9e3e0c2c79045339cae206c72c45319ee2260c7b9452f8b3223fa296c79f03ca07fc00281fc8a573a541308e928a53399472b8c0b1cb1149e4c78bbe893b12745d74525964e2c945df452392fe25ec5df4521851e147e27b842082f7126c0bd84728a3b235c28dc58d11f10df638a871b03f509861308ba686f307dc0fa81f085571bc43bd42a7807e069a145c107024e23da126c3ef08f61082124c2010b05091e393871f03f508be5d587e518ba1f82113c6e9102a2022112c921123a07ea08ccba704e22f8408c422186fa0de45de421d9e3e0c4c790400b8442146c10e8225046a36cc11382a70516002c11782470492364c6ca824d0556350c6c1863f1a290aae68d8d2f055635046c08d2301f62e9a155cd3d1a5634ec6a88d631ada35e2145c28b1a960aac0808d5e854f0aac08082a71ac635ec0058d948a37061c6ee42219be237bc28d8ddf0442378228dc2351b5e0aec17482b3830e376a11ac2b30a360a646bd8235054e359228dcd91053235d46b64299846a35846af824d047308a46a3423584520a2c6a642298532146c28e823504721464114451d8462346228dc4fb1a5114665d38ce700c233a228bcea1000e3a8a28acedb000a3b72288cee911ba3baa286cfa107aa3e8a284d001159e400a27cd02d09f240aa283d04d0436413a154d0550012415a153c28b1aa20aa427d82471a590a2e153850704620a2a283c4fb1a5514165d58b2b0dbe1f7227dcd2301363492276cd811b061b0435d81fe89d323542c588f889cf081c0fe44e5853a0b3c13e44e38b1e1d2a270c6e70f01136e27c8afb09d513663f18baa889b3f942268fe689af252c5d844d58fb62eaa269cf711ee600ec4cb8bb089972acc6358aba810b0dac04283708993285c50c81fa89871d145d444c1975e0f4c02d82f6888b111422381fc897f02e405d81f0880310041ff81f0897b242448981fe897725345d844b78d7a1afc5df44b394e229b45358a6f03fe1adc35c8bbe89633f945398fe6895f264c4cc81fe895b2884558416b82d6071c5df44ab9326263c4cc81ff0f322efa247c1530739121e2238153084912062238153084d11c612d8177045911be39c81ab17fa0692030c061175d11ae36186c5177d0e4e49b839288a3233c0fd40278c4624dc4de402594ea29ec5df4023808e008c012802708a2045a234ca1f143a07ea231c8d111f10bee17d8bae88bf382c7104453912e254a08bc117174d11465d383d3175d113e4aa8bb088730fa420b4141828204f433143f988a62ef21e1c6ed14b90ed680a8213202d00f61f784ea80773dc41c08f7280733f947f38a81150607fa01bc119174d009e01c8ba9159a009c01c8ba9007600f40018201077e00dc5d5414983fe22744aa404f90d609c201bc5db0769009e0128027006e00ec1fc80391752011c027803d0006008c1008271087221ac5d7838d05f62b9c1df86650cc62b3404d86f10766188c0a481fb119e0f0a219c711156d05260a4814b101e10cc1de409b81362e9a21ecf431eb110e65ef8ba6886f3eb41078fae885b40dc2164113974e096c0894433881e06cc53143dd87ba4102216c3dd207d0d3e1a78bb0883b29b45358bbe87ab0f545d7441b91a623e220bc4f709d506ce0d981b711ed0ed62ea83b4881f05cc0ba88f683f307e45d5840b902a203a203cba90e8a053c3a143f997c22e9a1ebcb5307ad0d3e1a68c15069d0fb63c5878287cb2adc64a8ab487c71e2c3c78bbe87c33f942248fe687bf26245df43dda076085c81e43db8de229721ebc6f110090f363118664828f05240a3880e878b1c4455e43c391f223ec0c083bd101e07e21dfc84b17550ef60a0815b03fd0ede0a181fe876b2ea41d986d70db607ec0ff88cf112623e21d9cba90e8631943a0439d884a3054213439b837207fa19dc33b17610e5649b87c50c46173a1c9c93503f50e365d782ff18320bea17fc2ff175d0e1644b88f886cf) (ReplayFast.packedGroup 6 0xe447b9467f8cfe130a355c6e714ca058c3c146a99f923f62353c67b0aad1a9615982e882070aac37881028d4738143cf8e068d4338bc71b415f8dca1e0c0af880e8d3f099c1ba469d8dca20340af87828d3700fc0d741318262203a257cf71095e3dca098c1390262157a09ec145027a157a09fc44f027e12ea13ac8a306750906120823b17522b3413a469985a60b340f8469784a208b234ac6d703f51a4e11d817704591a4670287971c0d1a3e75e82911d7d110e75e88a31d7d110622184408d1b1bc456f82ab0207040c3c146778b9e17ec2e98f8d0bba0bf433b468590261a12345c89d120206d42274619988223fa0f3c8150c3105a60b481e7177d1a1e3438ba68d1308041bc468784b6043a342c819177d1a0e7b48f7c8d0304ac082878485430a8413e467f95822b2c5df467d8be62012158c2b10cf7316c261467995be0aaa33bc5e51f8219c433acfcd0ce73f747f646718b4214341ee85a3056610b4174466d95c60022220c4411779198611d84708cbb07b431b8c4f0c39196e40b81fe8cb30b4c16683788cab2b343888adf1569194e71b8e4a8ca3164c56688fa8c9317642a746478db6154230dc59111f6186c0938c450cd518fe2ea854e8c73164c47d812b0985161e2c382488c6f1b9440a880c82cb05940a6880c8c6b2b14450833b91f2042c480414997620cec19785df029118ce19781ff113a158a318c47d02f518be5d888a1167212ea248c49108e518b62ca862b8bc2212c332461f920a2efa30ec6e503f113fe59d84ff1761183e5d885df0c1d186e093810b0ccd1866374880c8c2f2afc55d41af975206a45fb81ae8c2b162c12446138e421c740fd46119762176459c860f9762228425d440b8dd2102a306c6dd0ad9182e5088a1303f5182641f87171079181e5d885df0ade05142af4605901e318c405460394de29c40ff43f387e20fca300c28104f917fe151827c87fb0a1413e41d387fa0fec0f841cf839e074c0fe45fd81960f2c1cf45fb9efa3dfc01d8f651e8e3d422fccfc71fb517de7e38fd685df3ef47cc82ee8beb3dd47c345f19e9a3d9a2d7cf4d1ec116767928f3a84df09bc787459b9df63c3a28bcefb1e29144628b85108b07397473945819cba39e216cc2d91c8d15fe7198e468afb38cc72642b5856a38820c3c1871bf914ae6f28dfc8a2b061c6fb42eb9bca37da15bc2890a563c9a144c26f0a2a3c42137c26f05120adc1758ec484df09bc77e42898afa0a242ce8e8a8afb15f42cd8e748afb15f42c18e5e8afb0b642c08e4885b30b642bf8e3485b30ad42be8e22856b0ab416c8e0c855b061c15a8df8830f0ab40c38de6806b003c006820100b60d9401a45ad87aa27ea296c79703ba14b2284c8730bfd141e57485ac89f32d642fd426d97061e92135c26d04d505661368158845308a42d7424b845235c412585091b110ab611482ad0a0e35ca1dac3b509f116961da85a48b4316842d245ef9fc63fca2f5cfe11fe517a67f18ff08bcb3f847f845e39f863f4a2eecfc31fa1174e7c883008b9f3dbc7c145cd9eda3e0a2e5cf6f1f0117267b68f808b8f3d0c7ad45c59e363cc22e1cf1d1e61170678e8f328b7f0b7478342659cfe09922dece8104c916ee72a8e688b73394c73445b79caa39aa2dace291c7d16ce7158e408017002c70c45b18016385a2d7cd71055908a62d782291a9116be6a28d5c8553411415442e9a0860aa215dd04520910ace8219048846b08d47004287846a37fa005c2350016380a11cc2871bd108d62d782b305d20aec11c82351b6116be1438dec8b4f0a1c6f542a9a08e0aa21eed03907b913e681484f88b4b409c27c453da04a14f22d1d0230a790ed67ff83b48b433ff41da45199ff61462286cff90a3113ee7fb84fa86033e7c18042fd9f3a0bf221bcf9b086e14347d34437886e3eca295cf0d0a2b09bc77c42dd9d960b7216dcec905b50ae676382b88a233b0c15b426f85d6144428a8ec104de3b4228ac5151dbd14462888eec84cb3a4413242af9d1e0aba14ace8d0529145e744828885d7167417585171d0e14ac74b45178a2e3a922cece710b37396c2c1ce450b0338c42bfce1f0afb382416ccdf5056b061c6f142ad9b0e092a0c3c509030e0b6415a8da91b0a0ab20c3c1871ba914266b785079a8a3562118ccd904610c1666b823085530c14154850720a50aa6154905a860b0c14284850720a114261549058876b0ed4809850920110ed61da901c8a3314648088509200d14661da901a89f713ec8078509200913ee1da901886030c042868faa860310dc7db42fd85fa14347d442fd886e3ed2177c2ef0a1a3e92177c4371f610b7616e82ef04de3b62177c5151dcd0b762888ef485b70b6c16e826f1dad0b7628a8ee485b7144477942b985720b6c1378ed485b7145477142b98a223bc215bc2b7057209bc76942b98a2a3b8215bc5111ddd099613282b70a563a7a15bc5171d590abe18082af0a563a72157c5171d550a5617e82950a563a6a14ac5171d510a2617782890a563a62144c5171d4d0a1e14382dd047236b415c4287830e3762125c24b05b60adc1578daa8497061c6eb4231852a13ec118828904960a1c28c44ab932e12aa293cf711ee6134c29344e18f1213822bdc7ed0fd22972272c00109c9138e5d4878d09c500f627b803c896f0c6427b84ea891f))) (q (ReplayFast.packedGroup 6 0x21be200827c90db228459c89568a0b2eac2f0884b0a0921ae7c682fc90cf01742ac486583f6091c37587a910b5074e0e9829e90c72b342ca88f88f9324643e4486181a207c242fc6f903fd216e36c820490b329bc4568a6090ab05f40ff4853966e154a421c8ad0d1a07fa41dc2610d191f2612187c89073108c2148155159e15523e4cb2d0f5a1f2241bc0bd03f520d61fa83f703e113565d584d50aa120ce1e7839e817b034c05e87a906c520c606180c703e1207e26484ca8b4f169c2ee430f861e207c5de42b5855a0ad422f81d71be500de5d3811517ae00da415cf7910531e147c48436904f04a45d34825974e017c08948238cd230f433546cd8f1a1b32410cd831b0204a45d3481f9e3e0c4479045f58992226c2b4430f9e423c7c1878bae86230c445d742ef8bea0bba40ec92306322ec2228c8d508a1200e02f811088b3292c22c47ff8c7a18ec23447fd9016317c40444ff89fe2eaa31fc7ab0be618fa3f5c6230baa1eac3f547fb82fe060c0f847f995be091c55844d598de13523fbc08b03f91fd672185331c9639823b7cba90b2a1dba33ac50d0ef219d23f9cfed0a191c163828bb08fdf24a449681fa8fd724b42f9854e8fcb0c8414082bd053d14a673385291c86392a340c8fb0df21a040ff47e38c0629923f0c29d062e0ff23efc0c70ab11f7648f89bc8fb707c425f85588dc33f947f3844d07f106a65d4823b035105560aa86e117511ef622a81fd15021ef23ecc7791f991f561528574869b30441a647d197620a343e247cb821e2f9c08847c9969a2c8a3e3c2670ae90dbe1b88c1706dd1f165d8835117b60d2a34fc8af0d3d1f0e1078bbe893b299c6308a6085f70bec17f849d04ce29723e0c003071607f23dfcb2d0aa1114e5d884528f7b000c0ff47bb915e15a23dccadf0f6f234c38047b584c220323d7c059008e06aa3d2cba902aa06aa034c27100d2043a3cdc90106761e6a3d0c8a1158a240431a879b836a07fa3c8cba7023a023c08a447588ea124238ec315017e0f2438e46d19c0a381c0ee81e503f901d60d3807503511b2e09081231779023604681fc8cef060c0d34671841607fa29ac5350d950c1629a8f97060a3cbc7a08f290da1174e29a8f97060a19da2dfc5350ce1169e7cb85d285df0c147cb82ee89f714d427d44379f2e10da12ec25d0b4d144622185108573110c15c42db88860b6a143c4430b7d08e612e82868463097411c4187846209740c3423584ba08d2144c25d088608c4144426f84620974221826e85b3097411882d8856f08c412e8443056e3cea28ac23104ba145215ac25d04620ad2156c25d04620ab2080c25d046204022dac00b0b6916ce00585b28b4314d42d043b58a6a0ed22d2c5350b49146629a85188a1b14d428645e3860a178a2eec3050bb90bf67cb82fc86033e5c7c983008f0b0c147df4779860a3f02148c8a305222ec2151c2a306d501260d380490359062e0c5818d03e10b265d881fb0592225c25d4193832606540f84777902e08ba3bacba707a60454138809500b607c23b9cba9047606140d342c9924a249c0fd42c5858a0b240f846b197623d2401d86b08ee32ea42c4876f909615523b5c23104ba0ab42a2845e8ecf189c4de476391aa26f23b0cf0b175e3cb4797875f86163c4c77b8efe8eb70c147cb8fc51e162ebc7808f131e5e3d047aa8f691efa3e3417e8fc11f9a1d5c7e48fbf086e3e247bc8f651ea23cfc3accf291e560c2c77b859a8eaf14d47ef86c90bde1694286875187ba168c21687508ea7201c63788048e971ebc5d545b1958a2aea005c25d0b621d4c6f9868f0e96002a3a9c28700151a3e0eb8dde860b3ee45108fba84bb36946d3830504ba2eaa182c155175108c611885990609110e221868f17611d4682582a88e9708e411a46338c662ec23a4c0b304b61a4a28ec0b303061c5a0c0c58d0a3a060447d4747830a1d1624b84728e8715146f047418dca1e5c3c1473f83061c4a39ecbb10bbe266426b405380a6008c2ac473b8a1e10e239ccf0b1e250246049809106e1198605986608e6b2d2c50d8b228e630a6c1bd85748e5f224c396c8ab0ad11cae5d383d50e4a096c2ac811301ce08b20bec17d14c91c9602e8bae8e4307ec36c8247175607ec26482988e3b0eac1cf40c1818202fc4de471b854a0f241ba468b8d162ec233ec68d0de219f4123466d96e219b2158cba90f1a1c44158436383f611a437783628e3303b407083488e2f016c389471596e628545914713807e1562387c1b712011c2e62286668e13241c55f89008e0f2ec445187058bc212ea26cc4d9188a1832381c8ff1202166456781a68c1b2eac40a860c89b32eac40a86dd09b11c0656683c48dff2ea456986df07651bf656788fa8df70a1414f46f991f6060447c46f78b3216542ac86f583062ea2379c851109608b40bb8ba882b715440ad856e8c8f2eac4258646853f0a7c13e46ed80861562085c1270216198a371c6f10ef905f60be8a5c8da708ec0c2822c80f301e40fe46d19e7e19de7ab8f690ced186630c89008d9f0c340fe46cd8f1207fa365cfdf0bde19c4364cfed1fde0f847ea8fd88d8f22542b446b59756205c2ef82288d6713f410d46b19ea2092e7b28f7884532eac2b68c5b0add04061148101049507560ea8bbe8d5f3bfc78941d79c0a075c70346ad9ee2) (q (ReplayFast.packedGroup 6 0xec7a345a39f96233436485190b4a168c1ee842d0d49277e5528aa70ece11a24eec31b09c923367ea8fd911991d962d1842c8b2f165c315475789de13cc5de45b3915e199a15ac9870ec906a62d981a8819b261c06682b48a6b16cc29a431d8b661d5a182c31d0b660c123adc5b3063a1d6a3b5c987019a1daa2e9c5b30ba516fe2d985be8b3b0c742ce45c7863a171a21ec31d0879061e0668186851303344c3828884df03344c3826e85b303344c382d88a2b033428a42ad819a0ab2080c0cd0201117e4c3845e8b6b261c2da400b930e002c7148e4087bb16cc1ee442d8b6610b24edc31d1e7d27664c38e2693af261c71249d5863a3d024e9c5990cc91bbe23486ef14b927465d587a710822dec314872310ba20f24e7c5910b1607fc234817c845f08bc46349cd89de140c27549cb89ee272618f89c1885210ac275405180a215624ddc6c10cc5196e40a865a936f010c01a49b5898a10824d5cb530ccd268602180c90069231e2b7857309fe231a4cfc1550aa126765bd862910790ade4c3831d019a3c2c15b47518b6616943a8499b943615022c0c581052915365d4804b1752054424681a680c701c403187f687a30f442a649958b2607fa4c8c8d3099516ce8198b55206914a64c38e270b650ef6728852885170ef433441278516049c64088fe931b143c5aa86668d2b162434a43bd8aa20ef42b74989976224542af48d79762227446b49878e963872484cf1f12123c824c2c05903f9260e7f48f651fb23de449b49798fb23f724b1c727048e08943964961959a10ca4aecb7b12b71c8c2a0424d851e09324acc5830a21255e14784f7085125562d782ee8edb0dcc5f2837486a70d1c18c83528ecb03342a28ba90da2208415a47558eaa381c22f82eb1be61db43b2817c8eab1d543a7817c893b05e40dc849c81f7033407d8d6d1b020ab24a8c951019b35046a180cd174d237e71c8e4b11bd254e3c28f1691af2ec42f084d68f67234446b81fa8f631ec43d981fa92a304046b6494f8b16235447f494d9572320c55b494b95be283455b43ad94c631f453243a387460eb233bcba9007e19da4a0c38b132619c249ec04d009623fa30ac6270c2924e614a8e611ced00ce02c8033022124de4148fc8926b24d41b54731891e1cc249acc2106d924ce35888288e630d1c3988371011e07f2498c155034d24be3788a6882b714e40ad492d82a2108248dc34900de0d4248cc5e112ad178e3cb877c852b178c14a45118bc61442157c5e3055d16f62f185bc84cb178c13242898bc60a22137c5e304dd0ade2f182b691fb13dc1f48428917b2d2c33346718ce207f20f2c56f0aa2198c07f83bc83533f5421b8fdd0a6a17bc7e485bf1f8a12c47f64045808a07940d44027992a009c45e89bc89eb13d410d43a786ea01ac1b54315874e0c541cf405d80ba1bda479cf190ec123c65d3805f0d0d216e50c885a91d714c47ae46a19cca14a429986a091d32e9c02f8118911308b444487b491cb2b3c5158a21084123860af8c4f0d39237e7318e2d0afd23662178fd4919b3fa47f584b11f8a17da465cfe51fce2a0c45448c99e3e3c8410e86ce918f10840aac1551755037e06f80e50c6523160598ba69187093423d807780ee10a2460cabf15b22af245fcf1f097a3c823c4c6db102a1e242ad48bd8c4e090a45dc6ef04091f765b988d30fb91cd63d687349173060c01a48b7913a262c2b146bd8d7e164433146b78d6e1af401c48b59686206440445e39d0a17d474142358bc608d44598dfa846b08d470948b39c0a381c6028df291630804234431d9e6e3cd418e8923176122a67f287bd1fcd229e311827281172ebc14b837501160bfa452c30d175d0e961cf83b1074a2ef2451cc831381226e46a8586912b234c5068adf158a2af20c4c1890df5224e04d826712ee0f4c1b548918bae153a447cbbf10322ccc2b7488d9c1e1514445cde10a562ea47078e1103ae37cc1754889980e08b2443c225137922165a780088e2b2d2c3d68b2b0e29056e0ad81fe8ad32d542878a5c8923225c112856888ef11dc248488380020de242fc2470ef51e1e7bc8f7b0a623d742d743df930a0f7a3bccadf0d9a1c443c3406180c22e9a333c6f115be29721d6c3ad177916ee09d885e8b6f16ec2db8e571cb2393c6058e428bbb20d427b84ea8277199c09d866488873c7c4888f2086030c0422142b98602177214ac295057108e611c8e128bc708d470a44438ef2178a21bc7791f9d0b7621b8f751f150b6e16d844305ba3c22430c2db1e091e1616d8f02886f10dc3c242fd9f1e0bf2067c0cf10c11e6601d8bb1095e1e743cc852690cb03345d344a389462eba428c0cd174d17d64288baa871b2ec444b88cf0f36114a17dc38d05f51326264886483a7004c0e940d581aa17d2440c0c5016e236c3fc43f3859e07c41f987e08cbb1d2c32e46078c0e2eaa38bc3d3174d1bee058871689b313645d543eb87d61bea379c8410de51bd6420885110961bd411644179436288420b40bd81ae02f23f2c3fb0fc91ef622b87bc90ff0fc418b828509c91cfe05d873e8ba31eac2e885e70a9d14ae12e852a872b175c2f9839490fb0c5438d487b803a005c1a3487984c2095c3a9487791b623640fd4875974e045c5f6811090072e9c12d880290e72b3437c47218e422eaa438c5e110d9) (ReplayFast.packedGroup 6 0x118422e846515be13540aa842109ee06c425d865b02da163c376857b152a1de434689c50e5607922cbc8ad0b2d181e08686628a972cb45b987348a0b2eac42586470c0e07fa1f1cba907c619fa078c08b175203c44258baa81e3022c5d480f10e021414230845d0a961084263470197561eb407846c791561b1a203cba90b2a2b3420346498852109427f899e8b2f2a0452f43639142135a078c08b175203c44258baa81e31d2c0458ba908c22eac0788923124224741b1820106f213945d740f181162ea43a58bab0bc21d6422e8461045e2b7c38880f1092e2eba078c6f101e22a5455286ed0cb605f45aa87f1096e22440d884ff0fa610a43b88a8106c622ac53140f195be022c3a58bab08ba11842f0822f01e21bc45d480bd0e222a9c54b88770dda19243bf865a81e32ebc4e383d501162ea43a58bab08c226f419381f508ca119c56f84e506f2033c100839f0e02192404d8ba70af221d42ac80f10b2d1c0623487008f832dec42e883c8eb31d645d5477f8fe205f23b9c6cb02311d6659c87258dbe1352376cba90f1a163c26143a39be60e8a317c1070cd117fe38f86eb10b516d62ff83788a2b164448143a38a2a0e8a2d1c5e10c5d159e35681fd09f33dc41c58f728747117c3a180cc871b3c2c5d78f011e261d62144cf711ee61ab43e084ae83f31e5c3cf81fe828f051c33580fd02121dfa0a3c0ff021a1dfa04ecb2d1755024e04e83a28123211c5df408d904619ac2cc81a681172eac0458b2d16e6247c39a405180460142045c9d11cde118422e846508ce40840488f850116248c3a581f503da13145d58e2d1c86178429985b50b7209940fc832b06320c6c7a3862f084210a404681f510622e9a046c38d10963784118823513b238ec7278e651cf60abc16d8ba71ada13e40808df31116275c71b87f51cee0a5443081470c9e190c6ab8d83019a15fc2c185111e0223cc78c89d50b82171c7aa8baf1cde14cc72180cd0afe160c28881530c5e3f147a38fd508ca119c029805b012615643768f5d033e3bdc7b48e0505120adc28b85cf1e5616bc2d389db1ea217ec7b2886b1ef61f644148fdd0bde168c1778f710d5a02320a3c1ed174e234c23285790dee1cfc0a3438d82aa2eac2f0874b08ca119c2a88b37174e1c9431184f9175e1bc44ef8bab08ba11842f0822f102a205c469846508ce2b7c1e9805b0df61bdc2ac86ed0cc627e45a787ed0ace27140e18685157e23041c682468e4b2e9c5d585e103da234c2328467138612f45d7805b0df61bdc0a34567955a2a5434044f988e21c940d18558897b1cac39286f70cc90bee07f878083f3125c5d741d98f3a159a0a0c1510ee5022e5d781f908ce274423084e506f211945d3805b0dda3bdc737809103da2eac2998e431c5a35b4080825d046a276471d8e4f1cca39ec157878513de37cc6fd888d13ae38dc3fa8e77052a3bfc47989d50dee1bec1e98697040211743a2849908ee27342f0874b11a63e1456f8f0b1e26051c3118469011617d442788470dea09840a08b55169e2d0c0ec84eb123a26bc2798247118213e20ecc6f108c2273456f8b5316aa2d3c5a184db09d600f427984bb0abe2ef444b8387041e091c3e38bbf0f06076453141418de211942338adf111205f431b82fb102e12f432d408b9c5a16d45d585330b7209945d3805b0dda3bdc1438d6d0202097411a89d91c76393c7328e7b055e1e147858f170b82171c37d8d570ab21bdc1e987451faa11dc6f989cd0bc240841178663028227e440a8b5316aa3d74275803d011613cc7a3830f177a3d5479481331ed2276c6c088750b9e17ec7a88515011e21ac7b286d111520c0422f85e50afe160c288859b0b3a16bc7bd8829086e3f742d1824f05dd1f0e5a785ab96862efa27cc7c31779093e7b883871ee5051e1008bab0bc21d2c56f824f0cca19ac37a82610556040c13d85ab0a0e13e44fe89f5122a2484112846905321f344fd814693eb270c4de81c316e227d42d649fb826a15824fac97507ad27be24d8bae93db03fc33141f983f22eba458ca7914fe2efa377c6ef03f516ce0aa81ac83f307d423084e510622e9a0bdc6270b161992048c32701222eba04bc817102a18ca049c46108ba1194233817b0e8a1bc45a98ba700b61f7c0d1822d1112098443c8817102a17cc31988b10b6619f2048c46513a227b44f78ba7079e20cc46984670d2e118422e817b0de2126423b8bab0bc21d2c56f89fb08ca27444f689ef174e0f3c41988d308ce1a5c0f6846108ba1bc424c847717561d2c56f8b5316aa13ac4e684e509e60e8c1bc8bbd0402014c02d8093012e024404587c7009e026c04788a7101e07e40fe8469102e054c53187bd13ea10924fdc9cd09ca0e941d1837900b61f7c37b89f90bea1bd4444826110f2205c40a87cf013621d404b8bbd0752280431189210cd606c44fd4a01916205f417d81ff097b12f43468a9911f527ee36081fe93f31bc45d585e1045e274c0a08663102a188c458817d03fe03fc08686c1009e1df24fbc2470f0118fe311863e93eb18d430149f3837205e453149ef83ea118406784e5175d27b624b8bae93d3018443a49e792d226224f2c1550531278e54081fe849f2ab438f8886846f08dc127822c8d2f08dc34b4129825207f20eac1d103a9278636a82988a0313bc28084ea8d4b)))) (q (q (ReplayFast.packedGroup 6 0x6ac7e285d31fca3f9c01c8a8315021a8c276857a8357168c4388319184e0dcc1b782670ad102660d58baf149e21444698ba7013227141ea8257021e2b7c02d8a7f149e188c12388828357234c56f8a7f149e3fd47168f851cde2b7c46985b11ada2eac39a90210202222c4eb8e370fea39dc14a8ba703562ea43118de1046208d429489d91c7616dc13283bd1cf60abc16d88611e163c5c2e0876113aa171c5d786f104763f144e283d510a23f5439480f90e3e08b413082d7174e293c428872901f22ebc3ac862308d2094a16bcef71dfe3c4c12384690002124418182e305e23c7c79489db0ea23f947f3845714a211543a9832305ad0c0e5d4851d06f10b5e04d887484a7234c3fc800106f106ae7378e2d1ada040444589d71c6e2eac3fa8e77052a3c2c25488d315be293c311876708d22aec53f8bab1cde38b46b681011116275c71b87f51cee0a5439a90210a66390c2d889c507aa21447c288ef04a60b5c5d78adf15762b3c5d487291ada2e9c7378ff50e3e258c18e8df3037e23c40d5809502a20d92129c8d315be293c311876708d22aec47a8bab0bc238b42d88e430a661cd48108e6f1ada040444589d71c6e1fd473b82951aae29fc47783a30cc627141ea885111a62b7c2348abb11de35b42d88e6f1f0a3fd4123871f12c61244133831d1be628fc0e5811304a60c0c03486c10d7619c2254cef71dfe3c4c6f08231046a14a44ec8e3b0b6e39bc13288d31ada040444589d71c6e0ef473d82af05b61fd473b829510c23c2c78b85c10ec227542e38baf15be293c311876708d22aec55f8ac914fe17846ab8735204214cc72185b11f8a27141ea88511f0a3f547fa86f1048e1c7c44b872f09220e8c18e8df303961da4478811301361d4c5a18b4f14a211ac7f386630ea2239c4ed8f211e510c766f08231046a14a44ec8e3b0b6e0994080888b13ae38dc1de8e7b055e0b6c4308f0b1e2e17043b089d50b8e2ebc6ab8fc51faa3d745d482eb056a15fc2c18511071a1d6c4ed8f471eae1d4401d8f691fca3f9c2e485fb08aa2a0c2d3886b094e13b418e43a39bc208c411a852913b238ec2db8e6f04ca35b4080888b13ae38dc1de8e7b055e0b6c4308f0b1e2e17043b089d50b8e2ebc311876708d23f147c28fd51eba2ea47fa85f50c8612a46c18df307461c7c4b1857f0b0614441c6875b13b63d1c7ab875100763da47f28fe70b9217ec22a85a710d6129c18ec7d90af60c72395c72b174d07ae0e181eb0b5929ce0bf818314e61fea49bc45508510c7618e86a5126d2a7e21b8fdc875f0f2415f83ae952f14442538a8b93f6160a544c6230c4e11a2543c1f703ea0de441a8a72950b17d426a4a7f956226f43b38a7b8c4611a2517c425185a107a15acd571bc228bc22f8005056929d6423822e94e70c6c42a4a6f80020de2536cbab0f56188c0ad862f8c5e1992529ca830f791dce3b98ba6949f234c4de4a0587962812525cf711ee629061c3838f177928fe0e48df2946f0b4c28e4a35848e14fa3fbce7b055d0e461c889408547143c0f8831b0545019603287f69467383c4eb4a31956a323c558446f83ba11ba517cd571bc22ea422f80cd0d2213b2512c365142d0cb61968a049447023c1c8836c943314b47034a178636074c0f848b99122026c5d3836b11720c6a509cf2913b5282e0808d6c809b013402588f8910f188c4434a098df60c6a503c7ab04e51d6e7e2876113aa3d547ae8f690b9e169c7ea838d0eb6276c7b88f730d5a1d444cc88ca940b02541b54a038d4a3da441485cf0bf6169c43581a88dbb1f4c7f3455b8dd229c436e88150ab503ee6ab80fb174d280622f8e3891cb14fc4728ab493f7117c2bf49f99e3e3c84221890d177d27d67b88f730d5a25024f7c53d0859277e435858303521444414859b0b3a1a924eecf011e2525064cc894093a315fc4ac49c79e52276c7a8430d9e3e0c34790499f871a276a455c1031085027e0518adf013d0c0e5d7829706060bfa2e1c07106e512a64de8ba710ca11c2253ce051c0e1b4410381f884d73d7472786a11cf60abc3c28e4b1cc2170c78b8e771e5a0a544ea8eff0b8e3c4c182426987a62e9a04fc09f00f6129c134826b095122a613081468ea33d747ab8750913f39dc14a489b88be38e4725488d853a0daa3a8cf690b9e17ec2d3886b0bca1f647ee8fed0a1a1d4242dcacf1299215614e827c8b6328342d848438d562152339c5e50fb219cc2df466d969e19b23e9c45508ae07f2352cf531eca1e1c3528f788f8f11a453245b38ade15b42fa85b288cf228456284668eff1ba45418a5e8ef31b6c2b9477193ba07c239acb2d0e691d660208034875f0c9c1d780bf073d1cae04c87ca8e0311942d746ed8b3e226a33fc8d3138d191e59b8b33177d15ee13782b70b3a0c2c77b449798920522098c8170261119e36e8a4688cb166c2ce4461912e1eea0b9c17902e6113a114c8ad13d6009452f413d9756177c09e822888bb2d4c4218666877f1ea43d581fa83cb227c52340f18f962e9a045c0f10c52022c24b8bae81172eac078808b1752079405e8627044907960458ba90e222eac2f080f110ca0efc230845d0eb202f4311862710ee11a40fd80010e960de446381e51752188c313846915be26e43db41e583ca1f4c27186c70cb507965d588170de22ea43888467077e) (q (ReplayFast.packedGroup 6 0x1f644358f7d1ed23d547a384f708420fd41bc41dd9cde38dc3fa8e77052a2ebc1e980b31e16234c0d58fc50de22ea411d8de1046208d429489d91c7616dc1328e431c9e14cc7328e7b055e0b6c5b990211f0a3f5456f8ff5045a1d2c0fb82610206077454684690402162c1bc8a87057a0b8c77b86f91e3e196c135880d14923f9a0eecadf175208ec11682610556018437887830206378411882350a52276471d85b71cde099472785331cca39ec15782db10c23c2c78b85c10ec227542e38baf20423e147ea8f5d1fea2534567804504a6174c4ed838d0a22160c2bf845f1c0a1a440ee84af0b92169c2f285bf1fda3f743ec886b1efa3da47aa8f47068e0bb45aa8889102e210a176c3190bba0dd4176873e87472a2c288430385e209c2129cfe51fce00e422b845509cd03ae6f08231046a276471d8e431416222c4eb8e370f56282c44589d7175e2e9c1e982031e16378411882350a5216dc73782651c9e14cc7328e7b055e0b6c7c28fd51752188c45385d1013603ac0c187fb106a29cc15e82e305e23bdc78f87cb04d60984081803881d72e9c05986f1175208ec116826105561e0c0308875023a03ac29681ae8187094c5d78bd91e162ea40bb8e2d12a2222c4eb8e371756178404f8de1046208d429489d91c7616dc73782651c86393c2998e651cf60abc16d809916e640845b88b6d11a63e147ea8adf1fea1bc40e481bf03563f1418180c310a2189c379811908d22e9c3a5894d07a62b3c55f8687013622d423586630b22166447a88e70f4a3bdc790857304d6205c01c40c39fea2eac6f08231046a27647168e3b1cde02645b990211c8614a42db82651c9e14cc7328e7b055e0b6c6ab89511116275c71b825311a6027c0d58fc5060607243788baf17b21fd473b82950bc22dc45b68f8515be270c1ea83a31ada2e9c6f08231046a14a44ec8e3b0b6e09947278e651cf60abc16d88611e163c5c2e0876113aa171c5d789511116275c71b8fd51eba2ea406180c7095220d41958855057a0b8c77b8f1f1dfe09ac7898fe51fce3ca454184571502276c14484ed1eae17240668f690b4e15fc2fd89de87471bcc343811902f619a43a5809b03861b0c45a8469177e2afc4a64303975e2f6478585331f0a3f5410187ab0c46229c5d385d101360f4c4018687018e12a441a832b053a21541b982bd05c601c477b8f1f119609aa129ce6f1c5a2eac04f809911a606ac7e289511bc237cc1758231046a276471d8e431c9e14cc7328e7b055e222c4eb8e370fea39dc14a88610a5216dc13282db16e640847c28f5d1fea2ebc7858f170b821d846b689d5056a171c2bf85830a220e344ed8f57140637cc6ab8fd51bc22ea47e285d31fca3f9c541845515020c0a0d5cac51295027e12980991526027c5d788510e52234c3268623174e091c000889706f21d6447c409f9752094c04f8749174d027e5d585e111a6270c1ea8baf1752094c11d809915462a4c3948b7320422dc45b68f851c5a2b7c7fa871f0de21c9c04f86f11be62ebc2998e431cde37843d58a070ba2282c5d3809b11160bac0d589d703ea3f1471b87f51cee0a541d18fe51fce115c22a832310ea0bc416b43a39bc208c411a852913b238ec2db82651c9e399473d82af05b621847858f170b821d844ea85c71416222c4eb8e37174e02cc5d78fd51eba2ea42e989db071a14442c1857f08be3814703852d03f2047444e83a3121221d40268b5504d60bcc45c8ef68747261c3aa409f848e000444b872f0922013413381af063a098404f80b306f21d2c3ac805b12020cec12c880f101a026c5aa8875126a0db408f811d1282114a18ec22d01760de216bc05b150d094e5d5809915462dcc8108adf175e2e9c1e9825310a203e43118d6d05ae23c43a5809b15462a4c5b88b6d11a61bc43b48247101e225c39782590a2a196a16bcde1046208d429489d91c5a38ec2db8e6f04ca390c7278bab0a66399473d82af05b6355c4a8888b13ae38dc3fa8e77052a21847858f170b821d844ea85c7175e2ea439488d31f0a3f547ae8ff51be61c7c378824705d61cbc24882b50afe160c288838d13b63d5c7b485cf0bf621ac18081a910521a9418e83d31756178459c85a310e206ac18c8c2701361a7c5aa8a6510f228f4542822c84a72eac7168e6f01322db45b88b7320422a8c5d38de1046208d429489d91c7616dc1328e431c9e14cc7328e7b055e0b6c4a8888b13ae2a4c5d48adf04a6234c5d783d3175617847218f8515be3fd4378876905ae2ebc1e98e2d1c6e2eac8108e6f140e174404d88f10356031c7e283a285af091c000872f083a17d433285910cb612a4478874b0a39094e46989c3175e3d747378ba707a6378411882350a52276471d85b704ca390c72785331cca39ec15782db1aae254444589d71c6e1fd473b829510c23c2c78b85c10ec227542e38ba91f0a3f547fa8df30e3e1c9c1758d6d056a15fc2c18511071a276c7ab8f690b9e17ec4358301035220a43528253048e1cbc24882d70639147604d880e8953031c1bc441d88e207d441843a39e162ebc2998fd506f22a1c15e82e31dee186c78f803904d50c767e285d31fca3f9c5418455060713b4253857a85af1bc42d1887103560c6461381bd01361a7c5aa875314ca215c20e42538de2355c2998e431f0a3d7450385d10136) (ReplayFast.packedGroup 6 0x2afc0cc88511352188c5d383cb04b61bcc3a581ed03ee03ac089808516862d3c235866311ce067c34280c303b9067e5d585e1045e20d437b82d3175d06665d4802502ee2eac2f080990cfe2e9c065825b0de62ebc32c84bd150d053e5588a891756178433f83d5174e032c12d86f302f611a4503809b11e22eba042c6870136044c5d585e1029e00241138085102e1fa40be89cf1376196a0a7cbab0bc2044c343809b010a206434281dd08d6241406140eb97b22eba061c98b0ab902163b4880a804b234c5d585e101322ea456f8ba70196009404f808516e626e419380c314422a340f689cd0de21d2c0fb857901d607dc3788a2111a6152c04940eb882e13ac27f80eb077a15b42b785f5029e098411681c3175d053e0a387830262053a075c8d3174e28842bc81f70de22eac2f0854b0e96032c5d585a90cb62ebc30d865913422a1a061cb73064e26e44d38b7116da027c5d48ba711a62eac2f0894d159e2afc3a581ed03ee07d407586f103ea07dc3a58327174e032c5aa84cd131a05f413380c30ff609f434c8bae81871bc45d585e1018609b42fa81dc81d703ac5a181990306177441a84db0362157c25d83bd11da08bc28e866a833307b45a186f103ea2afc1938ba701960f2c5d58ba9033222745d78659150e00444d0805b05ae1bdc28a868483331d2c55f8acf175617841de819903ea07dc0f683f505ae20d20ccc4b709b608bc2af85b30bea211c2a181f9083a08b2075c32701960f2c33383a304ce060c3fd883504fa1a645d74085804a15045448bab013200942a08a1b064e234c56f84ad17522ad455f8ac9159e027c5d380cb0bc219fc321867f11a612b40f68ab5157e2b24567809f17522d5425c88e5010a060c0cc40858e961bc45d380cb175617845d480c3102a204c5d78659150e03ac100805b10d215640a382ab0f06067c13d80850f45190e20b84eb09fe06c425d855f11da06f433285f5108e1f0c3a5826d030606620a7c14f03fd16a644485f50add15e60fb80cb175e19645398a871342016c37b86f88a972ebc0e1c65914e5024e25c8b55014207d40fb874b064e2e9c0658bab0d2e024c30d865b1012026c0e1451d838e05a228ac90511fd10761308782877b1fb40a3865a85af1d2c55f8bab0bc20b5c55f8ba70bc2211c37a8bbf04c215e4407809b06e2045c4c786c50aba239c33542d78cd219942b9846b11ea239c47681550e0608243ba8bae858b026c1b8426d8de22eac061822d1076196a0cccbaf01471964543408584da16a2012cbab0a962ea4394809915be2e9c06583cb11a62eac2f0832703da1bc40518b6d16e2269c4dc8a9315461d2c0fb802503ea07dc3a58ba7019607b434b8327175602842818b55099a12e4532817d010a2eac2f08b39147a12cc2b6866b0b22196a042c0930c36196c404809b038500961d1841d048e281c01288010a2900963788327174e032c1e58bab0bc22ea450385d1013620043f8836b06e202141338a63033217842fa8847058a227401281b70372240c32b855c858b026c0ff820b02c629dc3be82c500c219ac08b859900e226140d741998ade15cc26d815d106a07fc5d789a1113a1c3a051cde1046208d429489d91c5a38ec2db8d5712a2222c4eb8e37077a16f47378e7b055e0b6c5d58adf175202645d38729019607b43fa8e77052a21842998df305d635b415a8e430afe160c2888f011e32170447989d50b8e4084393871f0796234c7ea8f5d1fea16c47e280a30c46091c23488970e5e12445d78f0b071a099c4ed8f571ed2173c2fd82b91106196402d89a100a21bdc17f8ef711fe166c4528913094e094c2f285bf1fda3f743ec82fd0d4a15ec2ce882105da13b2051cadf11a62e9c39480cb03da1bc434b83270e4e0f2c5d585e105ae28845478469139a281c3d5809b0386105c275837109fe13cc0d8855f14da263c1c389970bea213c423822d01462ef41098bbf175e2d3c0cc42d78cfe234c2d88ba70e5207b4378832717562aec567851d0e962e9c06583cb175617845aa84cd097229940be84291506030c40b865b0f7a16445d7808f0cd6209c32c82d710e9147628e8b4f10d22ebc33388930ea5147655f8ac90de22e9c5d585e101d62eba28ac5910cd6139e08680ff0ef910760658001112e0de45d789a10cb2016c37b88f887471bc42f0866704ce0dac04d822710f22024453822d102e17d44e7866485db082c46442c5813604d40ff8a7d02c611ac4f4877c83bb196c35e8684838707b45d58b5503322eba049c48d058a10a404985fc83332e9c06583cb0cb22a1c02d89a10dee043c30d86f904c2196c40640eb8e96032c32c8a8700b61bdc332866b108e1bd40e182610d0a2efc5a1880c818722242fa88c6813302645bd8a4f0ffe256a04cc1ed1752030c04c8749174d027e5628a0d129902667fa8adf175638b404c8b732042027c06188d303563f140758f0b1be62ea46f08231046a14a44ec8e3b0b6e39bc1328e431c9e14cc7328e7b055e0b6c7c28fd51eba2e9c6b6810111160bac4eb8e370fea39dc14a88611e2e17043b089d50b8e07740cc8183175e2e9c1e980b31fca3f9c22b8455064608541818a868333174c17689db03320e3470283a285db060c7e285d313b60e3428885830afe117c70286910d46065c25785c90b4e17942df8fed1fba))) (q (ReplayFast.packedGroup 6 0xe3e4588fe68527024c5bd8292871b242c2ae43878b3616747a9429381261c8c5d58841070d08a6149827c843b3c7c790821d04523fb21c4c6dd1fc90e1e42e87a710790e0e7308580865b23fc64088f6861b188c31381fa860b1aac22e4303848e08b42f9887885af125c06f41dd95920772169c32f10e10ad62ce8f1f1e420874114c91304a5081622f857c83d315fc253845e83bb213c42940a391a62712049c02515be07745d48093175618fc2348201175e028a0eec02515be07745d581ed16a60b4c5b88b6d15461bc450f8a1d0c7e11a414a86270dda25d43a988570e9608a415a41dd97522b7c012820511a60b5c5b88b6d16a61bc4333817d12e225944bb8baf175608ec5d381ed0de202cc56f88790ea608b442b874b0e52060c40488b5129a096455f8a87177e0bc4181855c812707745d38093175d07765d381ed16a61bc4333817d12ee2ebc5d586f116a6032c46984610bc218fc43c87530ff2091c0f48b6d129a1d2c32c8abf10122a1c37a81dc8607049408c42d7938a25cc4b88666840b0b4c5b88b6d16a608145518bab0bc207b450e8a1f0de218fc23482950c4e05ec3768975108e08a432d88090e9508165d588d308c20b4c5a98b6d16e217840f686f10c7e199c0be824712e225dc4a68295157e1ea410288090f9a0772169c8d3149e1d9c53f8623048e11a423041bb8a1a06ea15ac65b10110a6e5a988af143a199a14ac87703f6189c4e1428b9146270a125c24b05f909be52c8a550ea509b644589d6846f3cac4ed41cb8882072a012c025046e2eaa127cba9047605fc2a642378f4e210431482238e461f0210fca37174d084e6b6810084232da4564884f0aa5018e0318211064507867028e070da207841c183890a6d084614d857483971d5c10c41c39b0604bc6c040d58ec227545d78f5d01aa0c144ed8909061a2a5c1c641bb876a13ec1ee853d057610b4154419f848e2ada06acf5d0ba500960f6802501aa2e9c5d58ba9175e178421d850f064e15d450280cb085e10d40dd821909de13cc27f84f70abe0e1c29b869702fe067a0d0c89d1326113a0cfc69914e5035606a8bae83333f146f08231046a14a44ec8e3b0b6e09947278e651cf60abc16d88611e2e170479689d50b8e3d547b485cf0b4e355c0808ba91be60bac15a857f0b0614447808f131e52276c7a885fb1eca21ac3ec85351f9220a43528f790b3a1ab427c859b0da23bdc137848d1b063604243812f0acd04ce069888681ab38b45d58d6d174e3e14012843b085e10d42878ba91fea12841e98df3065a234c0cc8b73033e3bdc06a90211ada04046f084a11be60bac21d850f174e0f4c196849f092610bc21a8ba90bb204cc11d81c303960cac3fd8379007e13140d784290342108a099c7ab1bc208c411a852913b238ec2db8e6f04ca390c72785331cca39ec15782db0202222c4eb8e370fea39dc14a88611dfe3c642e088f313aa171c1968f5d17520ad431188910afe026c2c1836b06da24d4288832b1e8e168c1c687fb1eaa3f144ed8f6909523d442e785fb0d2e3d942d3886b0fb214d47e488291ef23dcc127838f0eae2ef4245842881ab0844059821304761bc44508a0d035618d439487270e3e091c11689630e960354130865b0265084e10984c5043106665d58025086a143c469842f15be1cd452785b1096e17843b38a7f0c46091c2348897157612ec5678198843310a45fb8422842717840e542119bc208c411a852913b238ec2db8e6f04ca390c72785331cca39ec15782db0202222c4eb8e370fea39dc14a88611dfe3c642e088f313aa171c81082eb0a1e3d745d48d57056a15fc2c18511071a276c7ab8f690b9e17ec435830103763f1425b87d91e8e14d47a88fc91eca20a43528f791ee23dcc35684f90da20adc6c18d810d8204bc4a041bb8bc2143c0dd85a28397143c25b8ba701660f4c24f849309d61f544e684ff09e6157c36583870eae1a5c128830314e5070e2ec850f0c2206ee4368319184e1f520cfc19f06560af413e419f8ff6053c1bc419989fe10a20a7c0c7136d04ce52d880c8227177c4cc855e81d713fc27b84ba8143122c27983b1048a086a04cc1b914bd0096012809917522e9c5d780938cb228dc54340858d72030a02ec65b0fda1fa40be4025804a2b7c042882f0c4a20b4310805c810b2eac01288410bc202645d48adf0a92274c332858b010a287423487b10a9e026c09a821f0432084411181af174e0f2c087811500c206ec413852d10ba1b8a042c95d00490176234853e804b2eac2f080991752234c0128177010a2dcc4dc832700ba28845068a8d03da27345d380cb04b61bcc2bc817b0cca11a42c885d114da07fc27f86e9012613aa02ec085013226e45b88b6d175200940bb8bab0bc22b7c5d383cb0196096c23882370de608f43a5866901d62eac4dc85e1174e032c12d86f30cd219942c88b7303ee1d2c1e5832716e22db44698a93022604cc07c821301422e9c0658baf0cb20172050c835139a15e45de828b0142053a089cba7019620945d740eb929a2afc07580f90225053e27f84ea81f32eac2f086c30d8a030e4478baa810b0094469809915be053c01280991756021406180f914f5030e2f0867f07aa2e9c065825b0de605ec2348a070136072c343408595be234c0128bab0bc2026455d8acf1592) (q (ReplayFast.packedGroup 6 0x2ea40fb81f5175e027477b8a25029e2e9a04ec02512463e1448a891d1242247c810808b07d2143c5d58e2d09d613cc04e8e6f096e3d1c5d78f0b183214cc0fa8ff51eba37841188df31bf6390c5d48ba707a61f540a3836b074e02cc41880fb03c2074c2548d6d08be0b8c46f8f1f113e06620a3c0251246245448e8921123e0fa4280850f175638b427584f3013a39bc25b8f47175e3c2c2998e431bc208c411a8e3b1c9e39943fb87851e2e127c2498c1903ee0f847ae8df31bf62ea41e987d506d60e9c04d81e1146638dc3fa889f0ec212f47b481471e3e0c3c1718a730d2d051e7c28fc5004a24547ae85331c86378411882351c76393c73287f70f0a002c2dc82db1e2e170421e85cd0b4e38dc3fa889f1dfe3c4c0458ff512422474123891f2042128c1358a13028e3d442fd8627024e1bb47b2886b00c235b43ec81990a6a1b2c7e4804f1052057c0a541519326235a0a5c4af1ef1051e12388d908d2216c1d8409d83ea07dc39088a1158a08042748a25175d01ee71b87f4804b00940458092804b022c46984d907d2128c14a8025175201ec567848d013a05445d482950116136401284a311a601ec567809d028e0fa44dc8b6d16e2052c27f821908560c9c275414b97561fac56788d307d21c1444b8baf048e0aec55b874b175617842468acf033e2eac2f080df091a06840a581fb04020de20d0cbab09aa15b432f82590df9067e30d8149034207ec100837882a32ad455d8bab0bc21fac123800102de2e9c07588f90196086421584eb06f20e5c37b805b175d051e1f4831f09ee10e42158218813b2dcc1ca82a880f7022c26c84a3052a00945d4807b013a0d0c10b874b16f62dc45b689b9094602741f48bab0bc2067c5518a8d028e11240ec83e91756128c0aa8151082613542b689c1102a0c7c1cc8341029222a437a41d9884213dc075855f112e25ec5d782bb06620ccc06f8bab0fd607642e983bd03f6052c2b641d997561fac17a80df17561bac0d085a9029209640ec868485eb07ec17a85d2828f2eac2f083e90c92109447e884702aa157c291856d012e16440a3879d0cd6317c17d419f96e22db44dc84a3013a0fa45d587eb0bc2234c1f2856716e22db44dc8bab0fd6178446983e90946055420984d50ada27044238815063e0524382855f033e148c55f861a8acf108427b80eb0abe225c1238ab7157e23b429188470cc90f961f48bab0bc2192410c88fd108e03ac2af88970a46091c55f8ab686871d2c10b83e5094600245d581dd0fd6178446983e90686225c1238ab5157e157c4bd85230d0a29d2217c85d0e4619c21f2c3e9139500264f88b5110d200221a1c3e90e0a03ac4e4433381a21244067433183060de217acbaf05770b34198421787d22eac1938656813b2eac3f585e111a62d345b9809d0f920774154862702f62afc33f884713d627c41a185230d0a157c10b844911f90a5614a808b01250a56012808b09b22ea415d8acf11a60fa42518bab0bc21fac217821909fe13dc075855f112e091c55b8a1f05290aee01284d917561fac2f083e9085e23f421484ff01d6157c44b82470762257c313828a833f225c477819e85532aec1f2872704850596532817d02ca07fa012c08b0049072e7218566815f0aec154407b8d0e2ea426c808b01262ebc32c807b07d20cc419987fb06f21bec5d3407b87d20cc4249849f017e2ea405081f706f21fec39f807b05ea072c05783a480f702fc5d4823b045a0de403d869a8d0f2eac39187a710ba19c6420899c822f023c08b41a1975620543d486d50ad9044e0d0811303fd19b677f89590a91195e27f8b2d1381193607e88fe8c87099c4b28374827f04fc3cd844e85fb3de417e463f883a0bf226cc08b09b102d605a88328c4b218478b42ed85da22fa27ac24509e916ce37288150b65100620087708c43313c4074145828a04e4407874a88d7360c2358d808c2b3c2c5d78f010a923c4c77b830b142517fe09587808ba708041bc45d18f4e196c2b94335866a0ce41b842e98de205f2159c2b305d1171e13086f48b7b1b9c52f45b3901e313c31b45a38fea227a2c3c7930f2a2efa2bcc5df0bda159226cc579004a13645d380931752161a26ccc830e962eac59c887109b226043d04587975610b45d7814f0fca0de22c1c10105d5160679684bc8afb196c2b64579804a2eac56f8ac50af21c9c46987eb103d15e64698a308acf2eac716853313a1157677b85488a9f094c7f6454d80c21df22a5cf6b1ef9152628b82370a7b3c2c2cd452d889e14a662485628a3b286470245158ff608b20fcce0503f2381a14ac95f052914460a78ba686630cc414f4491802a0de2099c8cf01ae124205bc0b7026514165d888b685b716f416d426584ca0b6a143c5bd050d0f76132828685770f7415d42b387ba0aca27cc9d50b8d13be4ea8f56897b27547aa42398472276211ac23513b10abe73e82ae895338444eb44978362141222ec219107104f609e8bb08227044c5d841a183422ec221dc8690cd901160228ba881bf03a406f41d38022074a21ac7a90bfd02c60588758885b168c5d8412791aa1852083c107024d09ee030827a82af05540ab441d8d4a1ac21d8c4690761053e0c1814e876307ec2648a2f0f52055445d43a3920e241434243058b3e161a149cb530609024e04986290525) (ReplayFast.packedGroup 6 0xac0f845bd97620d1c1a5459d88f61d1224dc47b093611ca2bcc285034115be23d808b08e515562ca8554845309fc114424991b6092228fc29102aa28e428f428d89ee1f4c146839d02a607f22b3c267054a22f2146c28d126d155e63c88fa8a7b14cc4ac437786320d1c1bb4539906a07c418d85378506215209bc80d026e2012296c1ff0d9a04143c0444187d2110421341d98b1a0762294cba90b2a1bfa28dcba9132a1452197ca830b790c4e32d832f0af207fa11fc5df0ac9088e50e83128157098412d868c808320fc3ff8222802302ec0208010815302ac0548537037d01ee0f68bab1c5a01ea10dc23f043510ce2468acf08662ea228acba90e221b343534501922a028a27dc26110ba08b227acb550de21d4a279c7ef08bd13961eb85ed16a61bc4470810303fe180c4568a6889472d4c07d448f891e128a02ac0550231136e27f8b0109d509de56f827689b300ec7bc44a383fa111425144c38e220dc216fc59905be23fa215c6b7068102d618f80b48397140c0e540cd8ed603345d440439752010c03a42398472381411a82311bc2377c6018e06869b10ac5d842af855e2ec2131c26317610046008834c892318e45d444678ba22eaa187cb3908cd035e06b830e88c30fbc5108adf12c1117e508845e877b06141de400f801e1242217c3bb09e90fee3d3842e8627245c23040ad810202b2122c24506250f96310880c864b0cac1f242bb84c20c920c4c2d503110846593821082670fec15d40c5818a04ca00dc01b002e0cc20d6cad70c2d023633485f5011901e62968bb080e7109c03c81ac805b01f4016807289832d5426d44b585220862256c5af089d0c3e5d4837d159a0c3a251c28d043101e602480788927124c5d5449f8cb61ff2187c6d70edd0b461f382d1061d124e2ed853886a30a1421142fb85f62ad2032c91b00ca0d42245c86f03e1121e56284ca8787287c56f83c286e328341b8445f91321eea135cadf14361eda0ddc9ef037617e413584fa889f3dec414444b84ce1302088c28f118500be023802f022110e63df8baa876f18bc1db42b5859e0ad21c9c3930e29045e5d3811d022d10ae291844e83773f547e58fd9119a3fbc0dd441b9142104e562841a86270eec18942fb99222aca0a0cba908fa0502140c2810825096617d890504b10e8e5d5856f0746056a209c36510a90f961ff84e487a317d411d8664877b1ca41b8cadf129901be25f81f7074d019e037806706e10d360c5886686972ec41a6834a876338dc72886a08757234c4df43a78476145200ec01d002e023c1a3837080db2e9c04785c310e901ae035887500e201b41a5406b80ce01ac1a543999756212c39243978bc219a2056c37f011e0474056439587920e3e15283a6816b0eac05a4343974e0f3c06588f086830e3c7f243339762248430843318da215145d443258136043a189c48b0d650c3e23e874685f71a14483825883b32b4c0ec41e1921a078217ac59509850b8e18986ce85b70c8c04d803680ef01dc21041a1864a068216cc43d0b910b362eb8822856b06240f842af839204fa154c78d0aad09ae1f08fe884c7052419785288427112c25a4199974e017c131819883c324445df41cd82c207320ebc53d0b39072e2858bbc8393248411284510a3506fe28583d0835311444e14199974e0f4c39541778b2a2b343d988f8825f398415740db94422ac2049ca6718c6298a012cadf004a2eac3d3842e804b009404984a1175d024e7378bab175200940eb8de112a214ac5198e2d1c6e1fd444f8e43046208d471e8e4f0d421fdc4308f0b1e2e1d845d780db0126022c0f0809f1f8a234c6ab8915123e40844908ff517562ea40eb8de112a214ac5198e6f174e35b40cc8ef7025e3e144d8821315620594234412f975638b471b87f5113e3bfc7218de1046208d471e8e4f0d421fdc430800b0b6e0b6c78b85c109f23d742998fd5175206a40e580cd1b063604410812f0d760e24176826a81b72ea40128177047607240df869301b606ba14acf2d09f1087632d888883533f542a4859b09de3da42e785fb0b4e21ac0d487d910523f7420e85ef0b3a08742df40938116024a10bcbab05b214cc4ac41e183c2248448e82468427032c2384199829e06620f0c08b004a024c2508bae804b00943a541d9914223e204ec21305d5009604e885d004a248448e86130ce22eaa0e9ca2b11f102765d3809d175e2ea40a7819983ea07dc1b28a8682cb17d411d85e102f503ee378810301ab20140b2880c813b022c5d7802512460664573891d1242234c04e89b10ff212b4234820103420de204ecf8503320274573808b013e3f14012891501f640847fa8baf1dee39bc5d585331c86378411882351c5a38ec7278e650fee1e1400585b907ba37cc6fd8ba91ada040417584a91c6e1fd444f8eff11e63c642e084f901a90686166885481ab3bdc77f8f5d175614cc7168fd51c863c2c78980d51fca3f9c5418a8108ae115414484a70b92117c2d381cb0b3618542778f690bf621ac0d48829056a10720cfc0b30da5066601287270e3e08920b2c13702c9027604e81990f4e2eaa0cccbab085e02720afc0050cb5052e4648207117d02763a5809d004a0fa4251808b175e0aec1bc820111a6247449089b1048e11a45584147959e121a07dc927124a2c4c5888a34813b))))) (q (q (q (ReplayFast.packedGroup 6 0x19d415945cd8a6e21ac2e682b28ed73fb405786758a1a12a22e6c67509510ed67e285cd0d92143425482b3076a1d962f585e907c23f523accfc90b990b767bc82dc8bef17dc7f54437886e3f7a2f4c7d90bd117363ec8fde8b733dac7bf45b79ed217322d2cf691efd14ae29585b88017002c2dc45a18a5616da2cec00b0b6d14de81085a089e340842d244a9a0421d92074c0e90a6d0af618c84f0814f0f9c2ce40a5814e02920edc9210951069624281da80230af40d2400d801a004236cc759175d0bd617a8ba886932d4c1a44187830e28ca35bc43d0b950b8624682e08a6b15747a844fd813a27ea26cc6d90ad910ae21586b90d6d11e67e290211ea63dac7be886b0fb214d47e4882909b212447a343bb8b221dc210dc47909fa0eec10d411d87a6017c08e41c9927e07222fdca4b05dd11fe1488400885f11fc217403d863200f2171c2e305f109e613c8ba688333d742fd440988321024275431587920afc18a45fb8bf61ba47b447519eba17342e48f6900763d1c3aa42e995be0ba2374c6e909dd161e10781ca89a7134c33485868d83360c3608d80842f390c4cf8a130ea2085c071876a8b0f161c3cc47718d8219aa010c0250522013200fc021003e1bfa326c0d901ba22fa00cc0e501d222fa00bc01700321bfa082c1050c991dbe77b855d0a2e13ba1a4c3490576089a20ec41d10511db65d88f49007625523b5c82105d914e635a853886df0c641a3836e8ce721ac81086728ed303cc0d942d3922a0b4a371c2250dc51d8611b8f508d1f37ec347434996a6079a054cb7b0691005618c801507ea02a23afc291051e24023adca1309dd1d46509899f12121d421a4c8d30c5101fe5d883b900fe0d223acc62509791d5677f86ea840b2804102475189da085a2bcc3f50af11d3628783e909d51bae35886ea870727ec1c145558aaa2ea21abc35706b6043a2aac6df0aa91d261fb892c86932ec414784f706911d160fb81f5059d021e41a84288107020c043872488db2884394846d15611cee567847d09951cbe48f8b228d6f1adc01c86bf068112f62c0875f09790ac62c982b085c30a3c17045cf9e023c2c4cf8f131ea213bc7b585cf05723df47bf85311eba3d92278c50309e213aa1d8c3171c5e0ec2337ceff0cdd1cae5508a8d11f5077e03081de8e4b0db461283728e472e9c12d88e88e2b19742e1470f8cc604d43fe470b83ee064a352cf010a2d0f6e5a583da89b31a9426c470396e22b744424213819a27ec410851c83b7076c109441d9eba10721c7c50f071d1bfe4648bae8de71ba427c46b39be61aca375c4bd0dd33c2c789438387061aba371c4510d8e07ea36ec451070a07ea36ac3d507922712368c3ef08e51b3e0aa86df09ee09322aacba915a6155202acba7023e0152366ca5f065e278a362cbab0a6624e21c3c3871ec907960ff860303c91b0e19889fa8d1f28cc347810083bf017c3bd416783be059c5df4529909614a213cc05f04f11af645089008953188c44843999756178459c83988203040451984a91166160a359c5d11bf612a42318de10b050996295857f0b6e0c5c132406780ce2ec20c3c5d1030d12f679784bc89df3cbc27744f99e5e13e22abc8610aad1ac64308f188d2b1e142ab466f8f0a3c6211cc2391c75192611c8e3c801708e40054235846a38ea2bfc2351c7914ae11a800a819b03342bf425d92a20972080c1010a5514e656986b08a6f038c34a42818eda1922020c7a7008102a60098280814b0294054451386ca14e21b1c363176113d648f866e85870af429b401185860042219c47b08650e3628984f48597031c165819500a1088e35f838c81af234411140d381a6035a358c6df0c06228459c8a4688bf233c494845e8d2b1b3436d874c84cb1fdc13245f98e222b345b988d315651746080825c862f390c29985f8834b0c5c2e8403394362202017c02f0066069221ccbab0bc210e22a8cbab1096178431586950aa118a631485be8d4f03f44f641bb9f8a3f24364850d076a06ec057437b97620dec3e846a58be21e1a350c1890d0d0d8e59c836289b33d245d885f109b11a4e2c881070cc5166e19384ea846f08dc785859a8d0f0f4c310467193d60a2a337cb730e69126e160818f093519ae385866a87970f3c065831f073d04565d383cb022919a67b8898f1ee509ae5b9826a8caf2ec432b808a8237047c02b811a8cbf0a4447c4657852212ea324c3730aea026c5aa880488c737cc2a2861482c72b1444c8462829b058c0a6878085bf0a4416f44a587f62eaa0dfc4a5037d17063918adf1579155e2e08f0b1e2d09b66b6810104da01ec42e85568c7311a455b462183e20c6c44642eb92a20baa2abc7230e9619c45d5411d823a023c08d452f8aae14ba03dce6f00f6227a30bc11703f918566fd8a32859b2ec411087c4858f188c16640678632019a13ec2c704f9184e5308c9114bd18462ca88728c03143c1f484b6880f234c5d48acd080d1676160859c8bf3393c73242f5959a0bd22f7c8d30b7d121e46984868b771b943c4449186321cea203c595080e12442dd45d7941a2b7c53245d38bc219ba2d8cadf125d0c1e46985b080cf2ec41a381fd00ce0d2a040c081060d174614e86008aab15545d445c383fe196c2f6881089e707ec22884f28b7f26fc64489bc80fb1b7c3a6402b80fa) (q (ReplayFast.packedGroup 6 0x442a84c9052213a2035c1f503ee0b3c5d88bab06320fbc27b887f07e6064c1008023175216544258acd079a14a41d981550db61b5c22881fb11f2180c0b7816d052221942118ba700a20f4c02d806b0fa6111456f8092804707dc0fa83f3040221fc0c983ef059e2eac23e83e711a62b7c37883fb174e0f4c02d87df018e1bdc0118393096e2d5410e84131476175a10ec5e308d22a442ea86230df22eac3a5861b07a208722f1c3190cce2994133806d05190e4e18c84d114360e4c5a5801d051a29921c9c43507250f9e23e83e70e8d09467ae803b0d050886130825104420a020f5ca1503d515867ae876c8a13016c15d42438bc62ea209dc8d3109616543888acd0c22090c07486270275090e42585950bf20f3412142179e163c4c10b41eb96e6121a09ac66b0df2186c32d87fd026a15840ff85090c6e27fc0f546038df204ea2e6c6030fc6298c5aa88928b5f2ec4291869881f72b7c07d413b8276186c0ff444182aa1102007cf5d0b5e003a279c0390bb60ed67f2842b08061014046439f886a13ca092cf5d1f8a3c2c5d78ef71dfe04941da8f13073d13ce56284f30e4e0dc22b8c5ed102e1ff220ecba9109616541e685e102f619d2007cfd5083a3f243648fd9001e3fa42b888cc85bb3d447b28fc50c7e16bc0e7897905ba17ac7b88f730d5a14dc4cc85cc84973d7401d824a8117061423e808b0da1085e5098019042d1a7e06b824707fd085e6ab82171426007c25346998c8e157a33acba901a6165456686dc8cc303a427643a59eba0e92187ca71061d101e5d485950c221dc2083c591020e19aa1becba906fa101a2fdc05b0ded17de2ed88170e1d178e38884068a5314a45d4455597521654425855502c60df21e6c5d507991286001849e804f234c01341cd84b612840e181cc8b9b232c3b545a38076152a2d0c03b0b9515fe1c8869e824b0d3c3268f4717623d741a78755024915ee4b8896b0515039e43585cb0602179407344bd82c607ea1f8c28307e215ba023c047035d0f0625e8958874b3d4420c8f65031f3f547e2886b12f217ac1d2818e85df0f0417741a5834a07f22b8c44d0bf5153e095832c8a7323441c245178ede19ca261cf65002e271a25ec1c301990e7e7f28fe71426115c1cf449b87de126a207c2350b410ffe234854087432b7c469829b0b7e189c311846914690e7e541814a85df0e841cf41b3881e06cc52f41019faa3f1428b81011faa3f146ab851714263d447b2882b1f923f64364800f1fd217dc7f382ef15062a041ff85ae8203284c7f28100825b1104213812d08890bd638888490f160bd224ac26103bd084e6f98ba91bc20bac1094447887e15ea221cacf132110fe6c18d8110421aec17643ff89da0ada1dacfc517623d1c36c8f510b6e3d942d385b910d6073c4bc882b0bd60e967b88f730d5a14dc4cc8787056507a600f81e8870f070c15b421393f61d0c1094311803e0be600c81e885ef1b9c2f142139aae27ec34880cd0426039427641d3945a074a013cb13004d079650781e484f3206c3da423f84720c5a0f2cb2d0f5a2d2c39741d99752212c17a41bf959a1ecc26541998806101433b419187fe0de20c7c5cb1056169c7e485eb1fb23fbc33a418d849e144a0b0c161088e10fa0c5cb6d070d006e7e28f511eca0bf40e7897905ba17ac2d7853708ca0acc4ac84a913f6143400d854e824b005c4fa867282473f14339868304a621ac00d8017039e27ec509812282431b7c56381e4823b2b1c26141019fda3d444c1800e81df245413140e19fea143204acfed0a31018e41a83fc80bf1a143fe400f8a32003a02ac2cf0c61003e2788784801b0fec5d38baf0166096c006822d01de23a2006c3fb1cde35b42e88ba70cc2377c0808baf033209942bf83170fee003477b86950166096c7168e370b463bfc35886f303ea06fc08e80551752003c1c488d3159a13d413c8095013623a4090812507a6017c0c78191031a062c7fa82fb106a0c6c000829d16da2dc44e681d91f8a018c5d783fb174e02cc12d8279012a062c14e81f5031a0c6c3308ba9001e003441a81bf11a6066427a88e902420f4c070805f06d2245425b84eb0e9613fc3ab8349092a052417c83110ca1018e7ae875100c60a7434c83a5092a0bda031cf850b4e3c2c11f83d300be1284222850f087e0be40b08062847f3f542f2834f0a6e3c7c790864d0032110c17682b304b224342ef8571095208fc5df850d108a1d2c7f6815b12f2251c4358f47097a27d434141d9967228340ec8635077e14e21a9c4f706a500365d7800d174e02cc12d8279012a144c0fa4387909a214a1abc4ff13110d3e3128eff0ea23c4c2d38a130bca10642e641c19faa25e2091c959070e20aa076c8150ef1039e29b882b076903865d380b3078e048c412400f87f62e9c3308ba904d60fec5d3866117620c6427b825b01662ea40e0822d175e017c47482790e32038407380ed012a003c14287db069e23741ad8461096d07065d88319174e096c05984f7031a0de400982850bba1f140e083568ee32b3428a43b5953e1dc20e7cfc5076907360e781cd03f91e267e285b70b5e169c22783b486d32e9c1e9836901e11e1e25488cb0fe519d629b86748f0b12a4159477b9eca19344e343b59f920ed222ec44508b919ce2e486830b4e19ca3b8cfed0ceb) (ReplayFast.packedGroup 6 0x169c0e18a1f14aa0c343fe81cb08d1070e0b78de10e961bc45d588b515be248448e82471fea01ac4698f5d0a66390c6ab87f9129a2dc455f846b019a25642ae84191ea221ac7b281cf105619a4293868510ae203a0a3c2cf07cd04ce48f8b2d11a6137426f84c70a1e0a942f0874b0fba009c5b98ba70c4e188c38b81e50aea0e3c39d81330bc20cf41c0848f084224640018155113a15f2099c7070592108438f89e4819f143c0fa81f7054a2eac00b874b0cb20c9c1e4838f06ea0dac04d81c315be0c9c2f088d303b60b441f486010e9a034c27f8151019e234c56f89b1123a26cc51a824714aa11a40e587fc819f03ac383855f112e04cc2da838b048e033c3fd820100a611a40fe8147156d072e182865a8387005c27a8baa837f134c29381bb90ae1e0a074c59510962b3438880e882df2eac2ca862d159a02f429c830c81a7178459c88a1158a10b41b186bd0c6a13a411281b50cb61362035cb6d03b901662f08b390c1a18d4169404780b2011a00bc01707f62eaa00bc06b03da005c5d48bab0e2207643c7884b0b2a0bd4069874b11a6090c1e6840710c60c342ed85f7092605bc33181e312c206fc35c8ae316da2efa0d9c24708d227840fd414d96a6089c04d87eb079e032c1a1834900c2049c0a687c6830f189c182417781960f3c5d5820100b611a41ff82e9137207fc05583bb04e104ee1f484f703ea07dc09d837882c72b7c5d581ed0a66390c7168ef70402060c02d846912c209b43368de11aae033410988210399052e1f484f7018e20c409dc3090bba0a140bb405f891e1114567865f0431005e5d8806b002e2e9c5d581ed0fd6234c3a5805f17561fac035839e80bf2d4c019829b15be04ec0f687eb0536091c56f874b16a615c41e980cb0af20de4100805b08d20ffc377834905d225345b88b6d134e25dc02f413b8742039c113896d12ea25dc4e186270ddd039e5b68b710fd60a6c12386f115be15c446980e708d22a342c58627060a06cc0ff40e78fd60a6c1238adf0ae226ac174894d12ee25c402fc96503fe2afc3fe82230d0900ce0f68b5311a61d2c248821112562dcc0198027138a132c4f889eb12ea2afc02f403396e60fa4152850f09ee0f4c0fb8659019615e450d83790ff6110c0288481091e023c1bb40179cde2eac0f6825d1c5a08d418b87f71e923bdc4698d6d002e068c3aa401797562ec403581ed174e058c00b81631f0a35b40358f491cde3bdc6ab825d1c5a103c1ee8bab03da08d418b87f70d2a10f42998e431fea07ac08e8de104da3bfc3aa80e70a922564066843f0e72284a00bce6f1c5a390c2998d5704ba08d418b87f707a635b40198f851e923bdc6ab825d081e0f7434a843d1eba2ec401d85c91f8a169c18c8ff51756143c24883e907c22dcc013813b0886378413687311e163bfc3aa801703863c4c12880cd142621ac4ac89330bd211947e48561086e06ea019c14b15be0f4c18c874b09a22dcc013803316960f6c10e82e9112612820a5cfd51f8a3e1401d8f5d1e923bdc20783dd0d2a10f47fa867301ce3f947f38a8308aa2a0422b84a709da052c0c38a1300f63bfc7858f12834709b456685451756355c136807b0b2a212c38886110cc2061a0b1c06b17622e9c4698e6f175607b412e8e2d046a0c5c3fb8f491dee1964065857906f2080402d86f715be058c128875504da212c180896082c72eac5d8806b03da2e9c0fb83d302c615e41bc8201019619643fd80510796068c10e86f115be3f5434b805b0dee3f141d4831905de35b47a48e6f1dee0974716840f07ba08d418b87f70d2a10f47ae803b0b9214cc7218ff505720c845aa84cd0a16072c37084850bca178c29b84690566175431183cd09520f44425850d08e209b47f682131dfe25e44ac853504950c867a48e6f1dee355c12e8e2d081e0f745d581ed046a0c5c3fb8695087a3d745d8803b0b920ae40358fd51ada234c1e983190a66390c7fa801d096e0e2423085e51bc209b429b8eff056612a42868fed12f2092c7a8854912b2033421f8a131e163c4a180c3cd08d108763788adf09ba2dcc50d84430725068e27b83190a1e21f41ca83e9088a0cdc10c4163974e032c32c806b1762234c5d5874b158a2b7c5068371077a0c1c3938b7116da15e41bc805b0fbe1bdc297841302c609645228a430e4217542b640e7976209442d08f491ea2092c1808f5d1eca00ec49981cf0c0212c47ea80e682ef10c410c406b834601ac0fb8bb117562e9c3f5835f0002064c5d587eb06be034c5d481770522087414d8ba91756212c46984f707de16540fa81f7059e0c840f8883100a2101c388820708b90d7e5d580d31752212c186837c86430c841f5421d97561fac2aa41a380d607d40fb82cf03da2ec45d5874b030a0fbc23e83e700aa11d43688adf09321bc414d8ba70fd6234c1fd824703460b3c562821c83470d7c54884a313560eb413383f303450d7e0f6829b174e1fac123874b16a615c41f781f503ee0b3c1af8aa508d2162c31381270dda1be42df806103fe0f3c065834886bf0a6c12386f113560eb413383f303ea07dc0f888310402016c0fd86f706be147c47c41a384c22e9c0f8883100b61f7c028869709f60a3411e81a300d20e741e383f887e70c841fe43b3813621e210ec435043a080402d80c70dee12f210ec30903e2))) (q (ReplayFast.packedGroup 6 0x240447c8259036a1664320864b1b0615ac0aa8427034e022411e84a7056e003a039c74b15be01b45d58017166607d437885e1014623040de8647108e215c06a81df0f0613040b5831b0dee198a038c8d3137a0a2c54a8aad037a13a448085ad13fa141c13d878102ce0aaa017c4ff030a2b7c37883270196166c2608697131a0354133805d09f61ff411e809b14821c9200dce6f175609747168235062e1fdc00b804702de09b477b8eff0d62390c299852b07ba1a5437988d309ea3f543a5801b1f0a00bc0698071002e248448e8247175607d40fb85e1030a0b3c0458291174e01cc3498107015617d4432822c80e739bc5d5825d1c5a08d418b87f7002e011c0b7826d1dee3bfc3588e430a6614ac1ee86950de61d4400d8f850e96234c01780d31f8a169c7ea83ef03ea07dc1678631030a11f40458291124204b46b6821312b2157420c886b12f217ac5d383d31be61b447a3891d048e248c6f0806b09ea2b7c3788f5d0bc201b4039874b008e2b7c00b892103ea07dc1678bab11a6022c148812d00da39bc12e8e2d046a0c5c3fb816f04da3bdc77f86b11c8614cc29583dd0d2a1bcc3a8801b1f0a00bc0698fc50b4e3f541f786311ada084c4ac855d083221ac4bc85eb174e0f4c6f98f471246378403584f50de23d74599893b09823dcc06a82e910ae01744fc87fd0202026c04184a680e7135c03988650c4e26bc0d988c1095e02440528267052e0b9c0498f1f0372129c08040738522005c5d588d303ea07dc16786d107de248448e824700d605bc2f0874b00e62a54274890111f208941d18599053217d4498407385222eac00b85e109ae0f4c3a588d301a6248448e8247124601ac0b781f50756230406781bd012208344188685053a08a42b6857506e6055425c808f00e501c67fa812480db1bc45a7886901a900be00b8921123a091c5d588d302de2b7c0118943013e00bc5d383d3128613dc490891d048e248c5108a1f08d20c34100858b049213a44a7837900c22b3c14e828500da009403b82e2805f1fe401789af020d00be00b80471756234c0118ba707a635b4490891d048e2b7c04f8fc51fea251400d8f85124639bc12e8e2d046a0c5c3fb816f04da3bdc77f86b11bc201ac27a81f70de23f547ae85e10e961fe44a689af16e22b3c55f802f007639bc77b8e431aae09745d585330a560f7411a83170fee1a5437985e116aa2d0c2ee84b708d6060c06683b500e100be5328a5d01aa0ba4130805d02b615b43fe85f502aa057404d889303fe00bc2668207051901c64ac85168037005c490891d048e2eac46989231cde355c12e8e2d046a0c5c3fb804702de09b477b8eff0d62390c299852b07ba1a543798de100d613d456f8fd51eba178432c83c9136226cc4d1889508763f145d38d6d019601c47a386eb0036011c00b89211756234c48e8247136201c45d380cb134610ec4d983c90cb2248c0358adf0de21d2c0c283ef08fa11d4368808b0d2e0a44083812d1182033c59984db0982035442b84fb177e08f42c3401b9fea0ffc17d80db0402162c0b2817b04920c1455f83791e1611c44238061053a08a46f982130a4e01b4175821712b21a0c19885cf05ba111c00d412d952213a423440cf85222eac00b85e109ae041c490891d048e248c03588d315be1bc43a588c101220294133829d05e6199c0498379168606e42ac86f702b60b7c335884703a902961ba828116aa01742d440918bc205444cb898f0122056a038c0230af21a241ff404784d207dc0fa8bab002e033c0a38ff50e96234c099860101a639bc77b8e431aae0974299852b07ba38b411a83170fee1a547a3843d1f0a3d740b78de104da3bfc37586b11ada011c32686c1019a25642ae84191ea221ac7b287891e161192023c1f51756005c06781f70266058427f874d063639bc30081471fea070c6b68ba71f0a1d2c46980d31f8a09747168235062e1fdc77b8e430a6614ac1ee86951e8e10f40b7826d0ea2169c77f86eb07d2143c1528f5d014a2e9c0fa831b00b6031c0c183e903ee0d540878875041201c402381cb088a12d403c40a59ee20db4341809b10d6073c4158f651ea2076c06381830d2e234c737801717561d2c0b1815f040211a4047809b00b6031c0c18adf0bc218143fe826109f6013c52d80a50dea08f4062856b048e05544a68acf0259058600b8e6f019e07dc0fa8bab026618040a38ff5038635b45d38d5704ba38b411a83170fee05bc1368ef71dfe1ac47a386eb1bc2390c299852b07ba1a5421e874b11a6034c1f48f850a1e0a947ae85e109761c1c0d8855f112e009451181dd00061b043518445019a08644ac84c50aba0dd420c8f51071621ac7b281fd0f1205840e641dd83ee07d456f814707d201ac469850f054a17843a5815b0cb617d4423856d02aa072c04d81db0c0a1ff4123886914aa07744a6898f159e26d41ba41dd95be143c3a5824703ba131418d842104022b3c31c41dd95be0dd41b5899701362efc3fe8abf14aa2ada0e6cdf3056d072e5d382a50e4a0a8c1c8818300b6011c43a41c383860f4c5d341c3802e033c49081f703ea2474123850f17560fa449184db028e1d2c46981330c02034c7e28e6f1dee390c12e85330a560f747168235062e1fdc34a8f47087a3e14152837506d6054404d816f04da35b477f87510d62) (q (ReplayFast.packedGroup 6 0x6c7378bab04ba38b411a83170fee005c023816f04da3bdc77f86b11c8614cc29583dd0d2a1bcc46984f503ea3f543a5801d143e283450e8469061a08042c5876305160c6c0928a8d082e2d5409a401d805e3e145d383d3001e3fd43a58bab002e011c00d816f15be07dc73785e1011213dc18c80230522228444e88971292196c123815b0ada25342fa8155159e107c21084cd106a00740c180c709f6012430287d31126024a011c01700362eac2f0874b008e03ac56f806d005e3e145d383d31ada003c7fa8e6f1aae09747168235062e1fdc0b7826d1dee3bfc3588e430a6614ac1ee86950de6378403588d309ea07d40fb8fd51eba00ec041802b10ca00a4266883507ea00b40118b3916663f140188fe504a6100c20280490f5e08243ba40318ce61dbc4ac80cd1b0611ac3208abf11f100a618c8adf0de21d2c2758b55131a299406a826704c201743fe809b05761c94018802910f60e041a387d306f221c40a9835080571d2c0238adf00da020c01d801700362eac0178f85174e0f4c6b6800f1fea39bc6ab825d1c5a08d418b87f702de09b477b8eff0d62390c299852b07ba1a543798de100d613d40fa81f71faa3d7404684cd106a00b401584f300462ce47e286730ede2564066843f1e160d3a046c3190076005c00d8bab0bc21d2c02380eb15be01b40178f85174e0f4c6b6800f1fea39bc6ab825d1c5a08d418b87f702de09b477b8eff0d62390c299852b07ba1a5437987511bc201ac27a86f11faa3d742758b55131a299406a826710ae017478587fd1e26026c392833d070221c448c8fc504322ccc2d38a7908d627e41568a130dd2048a044cbab04ba38b411a83170fee05bc1368ef71dfe1ac472185330a560f7434a86f309ea3f54216812480a30c6443d801d011e0142011c2010de21d2c48c80230a76171c0a24083807600bc7c28d6d174e003c7fa874b1756005c0238e6f1aae09747168235062e1fdc0b7826d1dee3bfc3588e430a6614ac1ee86950de6378403588d309ea3f547ae80710306016c06380530dee094c20d88f91f8a2afc339876f12b2084c066825b0e46360c37a80f880e30c640fb8379106a0a741fe402f974e0f4c6b6800f1fea1d2c5d58017008e39bc6ab825d1c5a08d418b87f702de09b477b8eff0d62390c299852b07ba1a5437987511bc213d456f86f11faa3d7432c83270bfa00bc0ed809b0bce0d0c01c8df3042625642ae8419011228845068fc50572179429b82b3095214347f689790c7e01c417e8f651ea23d1c27b841716aa020a044c03901360f4c56f86f11faa3d742e68fc50572179429b82b3095214347f689790c7e01547a38f511eca01c417e402f805e0a440448a2108d206843444089802e00bc44b8247175622847e28ba7019635b40078ff50e96011c737825d1c5a08d418b87f702de09b477b8eff0d62390c299852b07ba1a54379875100d6234c27a8adf1faa3d742f0806d0ff225344dc88ed11c619ac1e88f21085611c410989590aba106415c85e50a6e0acc254850d1fda25e431f8f0b08c9020e19c834506e60864039c2670d9901c635689f50a3a0e1a02ac339066a01461b98267131900be193801b0de22eac00b85e10e96015425d8079005e288423484c102f613a44a788470f9e2afc0e2880d10d2191a017cbab002e178400d805509762ccc03c8ba701960c9c32c83d3001e01ac469804715be1bc43a5806d005e26e43fc853f018a220c394826700b6014437b82ff072223fc0f08857050100be3a5804715be01b45d580170bc2006c02a84bb166601e45d380cb0cb2003c038802f0b1605ec274894f0cd62afc0e28168805f1d2c0238adf00da2eac00d805500f2005c2f084bb064e003c03581f70de200bc0c187fb077a20d40008abf098206cc06a849d03fe215c2a1402f974e032c32c8bab002e01ac4698adf0de201cc000837900b61bdc47c88ff157e00ba039cbab002e2ccc03585e10e96091c0fd894d05322b3c55f81550fae023407c81c702d61c8c0dd864680e3234c5d580170bc21fe40d6867f110606f402d86470dee211c3324055864e19645d385fd0196003c3a58bab002e011c03588d302de2b7c0fb86f10af20d141bc87fb004a080402d84690dee01b447c88ff157e00bc4dc87f908960312017cbab04b217843a5866b0cca0f440e888470b562222011c31908d22b7c1c08643018a024c0d9839a801f005c4698adf03ea07dc37882cf07de022c02a8291001e1644082833b11fe2a642ff400f9756005c00d802303ea07dc167808b052201e42f0847d030a1b4432b8b3307de015403588d315be1bc4007862300e21d2c5d58017008e006c1f781f703ea1784011847d059e0614368865701160a4403c8ba707a6003c0ed809b0106179c311849908ea234c27a86f1064e032c01784c115221e6c10588150c6e222413085f5006200dc094839680e301c45b880b6801f39bc5d58d5704ba38b411a83170fee005c023816f04da3bdc77f86b11c8614cc29583dd0d2a1bcc3a8801b0e96008c2168fc503ee07d41f780550bc211f416781850da2195c045829100f235b410989590aba106415c8ba707a62ccc27f8df309323d1c23a8de100d6234c27a8adf0de23f54096806d005e3e1443589790bd601c44328697001e2a6412388f90bf6220a007c073152a) (ReplayFast.packedGroup 6 0x3d944cc851d0706271a018c6a700621e02064c3cf0192142200dc10d01a2003c5d780e70402006c234410d81a22b7c3888acd129903465d48baf001e2e9c0a780e680e30afc18a80d100e103b67e2803b1eba092c076410b8d4a1d82083c3f506560b0a03ec07d11d6023a014c0bd061a00a441b403583ea2e9c1bc8831006a016c10a810e82033f1417e80df0bd220ac0528f8505660c9c254874d038202da07fcbb10bc224842af81b1109617843d580ff0db620543f340ff8c460edc16340f996a61bc43a5826101561c52076cf6501c1039e0fa81f70a25038641580cd8eb21d9405280cd015d037e7e287590eca029415980cd895202dc06683e11faa1aa206dc9ad124226c43fc4055966a0152065cfe90195034e35985d10d1d033e7f784f0819b3fbc07040cb9fde1462063cfed09e102de7f680e0814b3fd429b4091852a16da047c4f90b6d023621e85b681170a542e4408989f21722041c2950b9501f627c85ca80d708dc2774069846e3d4a032ca131ea501565b6805480c705445d84017802e2eaa02fc0ed175500265b8800880bb2b2c0c54059829e12343a481f080132b8c00440559586154a024c28f09ee12343a4814f0611011e2c2859f049100ce5d5884b0bc2248c48e892109b61d2c26a85510dae0c32018c1090c0d00be03282e0803b212c00e402d8326029a015c30d0053162431540238b3200d200ec78d0b1e01f200dc84b0b2a0f32007c00f175d005e2ed8776801f003c00b841d1755003e5d583fb03da39bc77b8e431aae09745d585330a560f7400780171c5a08d418b87f70d2a07d40fb801d0b221b0432685310e961fac20d88d3174e35b47e281a31dfe1ac4379801b00461ba406b816f0b96091c6f080ab019a25640148f471ea2152c15c802d002e003c2988e6f1756355c12e8e2d046a0c5c3fb85e1003a35b446981a31dee3bfc3588e430a6614ac1ee86950de6193436080230dd2172c2c8841b1f8a00a47a38f510a960ae43f580d7048e061c234816f1bc203344ac8adf0e96006c035891503ea07dc0a38ff50d3e25345b88abf005626e47c284791e161192016cf0b08ca17c40178029001e2eac3f5801d11a6005c06b8247030e11a42f08ba701562b7c03589150b221964065802d0d3e25345b889b9157e00aa017cf85031e3fd4167808b005a0a444328106805b2eac00b85e1030a022c11682910bea1a4a015c62f0cd6211c35f85ae8053003c00b8bab0fd6007446980d7048e2e9c055874b0036164420d81f503ee00a4015800f17561fac5a9801d002e07dc2c8841b11a61d2c00d80d7174e091c055802915be061c377826701b2037432c831f07960d14045817700c60de2015c7eb16a6035c56f88d3048e061c37786f100d6245406e897712e225941eb88b50ffa028c21d822310ae2efc0738259157e0b3c3af808a805313dc1238ba703ea16440018bab002e17841f4805f0276052c100818300b61bd40fd84690d2e08b4034810b053208f41ec83c70dfa1102011ca131e163c4a00dc8d30fd62dcc00d8a290f92289c186872706090076007801717561d2c469805903ee24543f585e1174e00a4510802b174e07d448a85e10e96051c0118033165a025c00e402b85361bc45a98adf143e11a41238571061a08041bc802b15be2d4c27b887f0af20a141d0857b04321dfc073402b812e18cc3fe814d12ea06a2014c1f70e96006c01189ab16a622b44bb849e80472e9c1e981f5122a17843a581470066037c04b801d09fe1d341b0831b00b6031c087887504c216cc31986bb062500764c489e712ce1ff200dcb2d16e62d34397400f9cde3bdc7218d5704ba2eac299852b07ba38b411a83170fee1a540fa80470de23f5400b816f09ea234c6f0826d1dfe1ac437987510036003c00e86c10c6a3f145d38d6d019a25642ae84190572008c7a38029143e287418683bb0c362a345478a4f0156032c2bc877480533bdc00b816f04da3bfc5d58d5704ba38b411a83170fee1ac42998de10d82390c6b680cd12b21dbc5d383d311a618d47e280d91fea14ac1ee86950de613d47ae803b00a2232c3398f8506322eac6ab825d1c5a08d418b87f7002e05bc1368ef71dfe1ac472185330a560f7434a86f30ea2234c31a8fc51bc21b046b680cd12b2157420c82b9174e0f4c32680d91fea13d47ae86590bfa015404788cb0bca14dc15984a90a1a3fb44bc863f1e161192011c55d08321dbc00b8bab174e234c31a85911fea2b7c7ea8f5d0e960e947c280cb0046076c311809b077619ac1a1811504c2139a011c017174e032c46986350c9a3fd456f8ef7004626e40eb82dc8047164400b8bab020e0eec33588970e46043407f89f6803b003c7fa874b1756005c023801b1cde355c12e8e2d046a0c5c3fb816f04da3bdc77f86b11c8614cc29583dd0d2a1bcc6f084f51faa3d745d38d6d005e3e1400e81db0bce00e4011803b005228347e286730ede2564066843f1e160d3a014c039174e35b45d58d5704ba38b411a83170fee09b477b8eff0d62390c299852b07ba1a543798de115be1bc47ea8f5d00760c642e68fc50ce61dbc4ac80cd087e3c2c1a740239756355c12e8235062e1fdc77b8eff0d62390c299852b07ba1a5437987511faa3d747a3842d0dd63f142d38673074a27d41e08548803b00bc7c2800f1fea)))) (q (q (ReplayFast.packedGroup 6 0x1ad43a5407180e202cc5d34021975e061411d800d00e6234c0068093004202cc5d3402188fa061411d83ef09f607dc0fa8741059e06bc01084728127234c04980fb01662e9a049c1850476003404c833b009a24040ff814102ea06dc04981f7028d03ee40b86f1030a08ec27d874b03ee07d44078137059e026c5aa8ba70df61a1a04cc291113a0c940ff831d04c2040a042c601007a21fc3a58b5502460c72039c00f09f61d2c0fb81f5028e128a038c6f1030a08ec27d874b03ee07d40988137059e13045048ba680cf234c033889d0302089402f406783fe14b4328405f8f3601e202cca9516e22db45568a9d002e00345d486f1005602f43a5802280ab21fc1bc40239752234c2f0802303b216544258385061a174c3c78084809300341208277118a13ea01ac3ef043600f415e887f06f202ec16a8475003900c61588ba88057215c1f6401d8a162e9c1e9805b0d96013c43a809b0719005e0f68baf176200745b984f716f639bc4698f491dee3e140068ba71ada005c0158ba71ada00d400b402b86320dec01580471bc238b4785803080573f147c28b7b1cde00346f985331c86002c1ee80d30d660ec43fb86951e923d745d8803b05b2169c5b986011faa0f4c18c8245047602cc37884f716e22db434b84fb045a1d2c03d825f0eaa094443589790bd6029415984a9016e3f94226802b0856088416688471026001c14e841508221e2c33b8378808f060c27b846103360674210828506f100d611d80b317622dcc27b800d0c020c64019818306f2004c14285dd06ba1f12019c29b16a61bc456f84fb0e9618dc402867d01aa170c4bb85f3151a1bbc309876910bd005e77b801d16f639bc0068df30a66390c00583dd01a61acc1d887f70d2a2dcc7a48bb1002e24e43aa8ddf0b06234c5d484610a8a14cc7218fc51dee3e1401d84b70d6e1d2c7168b550b4e27ec4ac810b0b4621ac06f882b1eca3d742b8802280633f1401d8f5d1be614cc721800b07ba08e418b87f70d2a0b642d386b30b0600ec7ae85331c86194c49c87550d5e094443580df10563d944e382f90059007600e81ec805b14f4085402b8682083c370401d975e2dcc00e4029801a2e9c05982e9005600a4149402b8ae21d2a014c51b048213ea011c8d3080d00761f78bb10436003430082bd096e21fc3a581f703ea2d54285870b06f212fc1678475155a2a9407d8261174e016c3b9401b832a0de200bc6b31be62ea46ef85450b06226a008c8cb00721e4408b878d04c21532007c0b3174d001600d800f000a004427b8bab03da1fac00e80170536093412381550046004427b800f00362eac5d7800503da2e9c00e80170fd60a6c123828f07de11ec21482c115be1bc45a9814f00921d2c2b8837905420f0c37786cd061a011a011cba910960d9a00ec01b001e00445d787e5014e1c2a00bc43515be001400486f1002e28343f58b530536175c42c830d0992091c53584b3008e1f8c32d85db0bda201c2b2885707bd005e42780548023006c5d88bab000a003c5d7801117521fac014800105361c2c0534011975e003c00d8ba7029e06145d882c106f2006c1f8800e800b006c007800509362eba002cbab022a212c00d800f00220fbc3a581f703ea0ca400b84ff003a2d542818c250a1e008c367828f02222ebc08380e70e1615bc23a802b001e041c00d83ef022211ec4ab828f0a422eac367871115be1bc44258817000a003c2718510800b196c366800502fa116422d8ba702b201640ab402b8ad608ac2de82cb174d007608a8011002e13fc5d5800f003607dc56f847b07de1bc400e831912ae12dc08884c109b62cb457f8afd175e041c073807111a600b44e28a6507aa11545d382cb00cd007627f800f00360fbc5d581f703ea0ca43888adf0e961bc44258bb10bc200cc596805f006213ac2cd832b06361c2c100856f052202f42b18baf003a1d2c007862304e60f34145809b0b320f5401a401d90ee00a400e84690e59008e007801b07de2eac0fb81f506521c4456f874b0de2212c5d885e100be00c401183790e1615bc14880bd024a158c5d7801d02f20262011cbab0bc2003c00d847b0de20a0c214822f04fa205c039401d801e07fc5d381431062008c3314017801e006c23d83ef175607dc0fa83290e222b7c3a586f11096124c00e8b55184a143c25c80170d9e0a3c4ab811109aa08ac2f085d5069616f41ac837f0006122c52986cd040229940b88836803b1d2c5d5884b0926003c00d847b07de07dc3888adf0de20074367831909ee255c25b84d5169610e4115834b06fe294c5d78107005a286c532401d8de22eac4258bb10bc200cc0188496802f2eac56f86f110962ec407f85e1006200745d5884b1762178426a86d70a1e2d542b4817d02b6005c01583be824b24740158224803b28740144017976224740b68704802304545d586f110961d2c00b801116aa143c506801c80232eac08a83991762006c0088b2b007900465d5811510960e645d886df001e13542ea8baf024a288430580110d11049608a839917622ebc00d803d0e96006c00781f71756212c00b839917621bc426e8b4b002200b400ec71115be2b1c00e87e28247098407d4115801e2ebc0838ba9174e053c1bc410f8c921672069c0d30c91006e00d8baa821b081436240d18d0616947b88f730d5a) (q (ReplayFast.packedGroup 6 0x1ce18c8ba9047613ec3a581f700e61bc45068adf158a234c06a833a810b0c645d4823b1476175c039cb55096e1774204840d054d01c65528aad16e62dec0278ba9175e08ec0068084809f03a40278bae80d71acc03d404f801e047400788d3086a011c5b98034808f2b4c5d88b3911420aba01ac03510fe1c2a019c225027d008e11d818509f61972010c5930551006673787f71c5a08fa00bc057009d004e29e806a801f07b4006802116f62dcc011823b0032005c469800f00261b945a980d7174e00dc56f869104163c2c77b8e6f1be601c432483b10fee254c2998e4300160f7434a8531175e3f147c283d3008e38b46f0806500de1abc4fd895900d601f42d380331e8e00b42a5886b01be20ac2f884650dfe045c24a8790806700345a98adf04762dcc27b86010066060c1bc83f5050a1d2c10c822712ee0cba009cadf002e0064007802304762dec3788b5301ae2e9c01b801280e335b435940378e520c0a009c00d00422dec0118019002e24540078037117e3c2c77b8e6f1be635b406986b307621fdc4a985331c86002c1ee86950a622ebc5b98fc51f0a004c7a385810106169c0288de10b06019435789c70a9621ac06f882b0be211944ac80711c5a27ea038c6a305ae07e2032ce6f127238b432940518de22b3405e8066806f2d4c2b8874a802700345d383d316a61bc411d8b7309ee180418c803303060de400983f5050a1d2c10a85dd043215c41b487910b2e01843de81ff0f020eb4084812b0e55006656f8f0b1dee00845bd8e6f001a37cc5b98023003238b411c83170fee254c2998e4300160f7434a869101c63d747e28f8500ca006407180dd00720034348820b1eba008c7858baf1dee37cc2998e43001600845bd8e6f07ba2dcc4698fc51f0a00ec3008fd5006e1c445518de1046238b430a82390ca60ec409789390d2a254c35780890b4e179405282b3095202dc4bc886b04a21d6c03586ff12b227ec2c18d6b07a60142032cf4700e21c446f082310c2a194c49c86af0eaa023c2d3806513f6160c6b640719e163bdc4a9800d1be614cc0058e6f07ba1a54716869101c62ebc4698fc51f0a011c6f0823100de185408689fb0d5e1d54032808f0b4d01be6f985831ad9019677b8f0b175e25640168f650b4a21ac06f882b089e1ab41768700808f082c00684610b7601242708277150605fc0ce819b174e0184130842501660f4c027806f04fe0c8a01bc601001a1b941058037008e28841fb83f5156e01bc56782610d5618743c18b5501360dbc10a8044808f082c00684b70e9607d45aa82270d3a026c130806f174e0a7405983d30e4a046c1a34037808e012200ccadf0042234c03289611bc2008c7858b7b16e6005c00c803715260034393871f044a1ca47ae823b1dee37cc2998e43001639bc1ee8e2d04720c5c3fb869512a601cc2ef8817174e02cc27d874b0c0a179c09c8453048d00de00c800d0042234c032896100463c2c5bd8e6f16e62dc45b68017156e2afc37881bf1e8e37847ae8ef71be614cc721800b07ba3f147c28e2d04720c5c3fb869512a60b642d3803701ca35b435985830ca624e435787550d0621ac03880de80e708947a3823111a614cc7e28ef71f0a37cc45f805f0b02227404881f90b4e18543298d6d1272160c35789fb01a2271c4ac886b1eca119425680de80e320ac7b289c703d200b201bcf471eba3bdc45f85810d0621ac06f882b1eca271c357826c8033003401088d300ca25846f08f5d004608ec7858ef71be614cc721800b16f639bc1ee8b731f8a3e1401d86011faa00dc1fa837904da38b43578239062e1fdc34a89530112169c0cc8fe50bca029415984a9016e25e443582510eb601ac00f801912b2129c27e403780422dcc469806512c2008c7858baf16f63bdc7c2803680cb3bdc0068df30a66390c005802116f639bc1ee8b73144238b411c83170fee1a547ae80231e162ebc5b88b6d002e3f147c286f100ca008450f800d0de237cc7218b7b1cde2dcc5108e2d04720c5c3fb8a8d1546008c00b802b00e2019c06c84af00e6072435a874a80e73f147c28ef71be614cc0058b7b1cde0f7434a8f471eba0b642d38f0b12a62dc45b68b731e8e3c2c77b874b027a2ccc4fc85810d0621ac06f882b1eca271c357807b0d6635b2032cde1006e3d1c03282d91ada169c35985830ca624e435787550d0621ac06f882b1eca271c188802c80cb2a8c26984af037e1e0448780fd0e5500de6f0800d0de239bc6f98e2d04720c5c3fb89530a66390c00583dd0d2a3d747e282450076180415e84b71faa1d2c0fa826d16aa142c35780890b4e01941038817026e1ff41308ba7013601bc05983d301e200dc08d87e104660bc436582e5034901967e28df3117e1d6c341886b01be25e441587651eca029403282b308ca12a44ac80b700721a8c4fd809c80e30034378823b11a612dc023874b16aa2e9c05984fb0f0604dc39b8680804700844698ba900462b7c4b04023802e2db45b88a9b004501665d48acd11a61c4437880bd16a600ac02c8ba9159a18043a585710a362274384833f0c3e186202cc0670e9615c2011c00d17521c44378802b175202f456687110e96008a010c01716f62a745568a95154a01640108baf00b206145b983ef155a005c01a8049001a1bc454a8aad153a02f403380710392) (ReplayFast.packedGroup 6 0x2342d380dd01c600e4105806f13f6009c5d38959005a3f541e98f65071e16e437f886b08ca12b4066401f9e163bdc737800d1be614cc721800b07ba08e418b87f70d2a091c46980131eba001c7a38bb1001e3e141ff8ba71ada02cc1e986b30b06194c49c875500461abc046886b0b4e0334093818700c212bc08b882b1eca271c016801f0d8500f632a8ba8806f2ec448f87348067234c32a40239e8e1d543578022804f3d1c5d8865312721d54357808d0b4e179405280af095202dc4bc886b0d06034401186ad01c60bb2011cf4717621a0c2d2877b095d0076006800f000e00645d88a4f00463f147c28f4700263d7477b8e6f1be614cc721800b07ba234c6b680d30d660ec43fb8695174e2ebc785865500ca1d5404685a70d5e37842c186d5018208ec71686530c46193c3b383ff08d21ca4123873b11061d2c01f805b0cee01d408b81550dfe15cc4e380d1102a3d94435828901c100660038bb1001e006448f87348033007400980071762009c01b891d124200645d38baf04160034123847d15be1bc40c2823b01660f4c0c484fb03ea07dc1bc84010f06077c13f80450c2d00665d78007176200dc490891d001e00cc7e2801d0026009c7a38ef71f0a2e9c00682471cde37cc2998e4300160f7400c86951eba02cc0cf80fb00aa02ac13688bf00723f5425787550cde020c34185a710d617944bc80c7015e12a404a8fe90d5220ac7b289c71e161aba01bc8d3003a061411d8013001e030427d8ba70e9607d40fb80370c3a079c04d8b550d422eba01bc01d000e234c00780c1174e1b4c05183d500262b7c01b8a9915222afc56480ab175e003411d818509f61bc43c181f703ea1d2c5d880fb0312015415a829d01320c6c036807909560a0201bc8d301822ebc0fb81f501f60624200829100bd00ce4698bb1112a2ce44508ac5086a01cc0194027801a2b7c378818517621c4456680bd0092019c5d380b301f62eba00ec00717522ec400788d3159a02f400e8225039216340c085150d6a1d2a00ec7b9143a0c345274013801e001c5d889150026234c5d38655175208ec06080d715be1bc45a980371562287c00e4013801e001c5d88baf001a1bc45a98ba7016600f411d8013030a062436984fb10f2220c56f8026807b001c0078bb1175202f406b801c804f17cc48a8501149e217c4b780f70ddd00865d485930f1a19ec010402391a60ccc2438ac503a603d440f4013975e0152003c013000e003c469862880372e9c1c48057023e0462003c0130036003c011826b1752001c01e8ba6800f008c007801b000e004a011c1ed0026006c1358ba900462eba003c009169a1eb4469892b0422009c2f7864f138a19142658b2313d62afc292868510ae001c1f2875d0e9e14fa010c0211751006e00d80a90025006e00d81ec807b08ec059825703e608b41d387290002150450f801c80372ebc009800f0036008c30083a0804708ec0068adf174e02cc5a986f109ee01540c4819f08fa008c01e829b06f209843a581f7006e0a1434685c30b2e021a00dc8d3174e003c5d4801b0ca901561f3874480772b7c183401d861a17ba009c1ed175e0fec469800f174e02cc1e9808500261eb401d8013174e0f4c059800f054a1bc41358b4b175208ec00e899b0a1e1ca449a83b3045900ee56f86f104d6286c5a58ba90ace22f439d8a65063208ec01d8ba910fe06241bc403b93361ca4116826110f20a0406a889306fe000c267828c803b09ac5d4887f03120de2009c0851f8a2e9c1e980b31dee00346f985331c86002c73783dd11a600ec7ae800f1f0a18047ea8adf003635b435980d307621fdc34a8655175208ec0098a2108da0fd439d837900b6066401f81171fca01d437f8e2d0ca624e4337808b0b4e179405280af095202dc4bc886b04a21d6c78586ae802700346f98d6d001e234c32a8de10b062ea411d8ef70a66390c0058e6f07ba034c35983b10fee1a5427b8fc5016600ec7ae8f85003a09843c8822d0e52060c17d8379159e0a1421080771c5a065c37f86531c0a24e44fd866f12b2022c35285a70026094407680691e16119200ec4b716aa003400788d30c0219546f08ba91dee39bc7ea8fc501661d2c6f98d6d0b0614cc721800b07ba034c35983b10fee1a54378803b1eba3e140f38071026e22fc28e88cb113624e4337808b0b4e179405280af095202dc4bc886b04a21d6c78586ae803702cc10d887f07de006c15e84b700aa0b5423a801c810b2b145d383d30166234c007831915be1bc45068895060e0f143948ba9085e0624369874b03ea07dc0c8837904be0b3c14e8477044101c605682790f2100660068df30031013e02b8772801f003c0f6404d9762228459c8ac511a606ac039871f00671c9c019403d958a08ec50683bd001a2b7c50686f108be2d4c5d380b3006e13ec3a584e4801f003c0388089009e003c5628ba9007a1ca40c28370807b2dcc300800f00e2156c3cb804f0dca2dcc56288d3175208ec02680e301ba283456f87e3158a22640428b55007902161b8824704060212026c04d035d02265d88073941a0c3a038c00f086a2b14469807117622ce4450813f09d20892038c00f158a013c5d480710e5206141b8407196e618045b9800f009e01cc038800f11a606ac3788b73009e22641238203010901ce03980b3174d))) (q (q (ReplayFast.packedGroup 6 0x2b7c3a580a111a6003c27f8b3716661304275850b00120a440018275020a09540fe8acf0f0224f400c4009895e1a0c15c801d136219546f0858313f6002200ec0791762312459b8007079202fc00e835b02360e4200ec3730136202432d87cf0e121414061400f800e2ebc32c871d1e8e0ebc77b8e6f001a37cc0f685331c86002c1ee8e2d04720c5c3fb8695002207dc05f8261074e0fd4193822917622e9c11d84fb0e520684148801b1eba35b4359807b0eaa0234369804d1f8a0f243c8833109ea273414e885710d20284469800f0972142c38389b3124226c417d865507fe2afc5648de1060a149c2c1868313f60ae4004400f801a1bc456f8bb1000e0dd439e800f136624844d883ff060a018c0ff400992b2042c7b28101089a013c129400183da001c5d786590e3a2ec427a800d0de20c9c0fb81f50e960f240088055054a143c3a684ff003a07b40038baf0cb21c745d880bf09ea0c9c3a684ff0a1e0fa4152801100aa07dc3a583af11a60f2411d800d04c213ec434885700120e9c3c88729174e1c6c1b5800104520a7c04d829100261cf437888b515be2ec400789b3124226c406d82fb07fe295452b8a4d157e2b24182880904b22efc0ff898f0a8d007600b871b06d6026c137840b0ea6296c06280db02261a3412385d901d62e9c1488a37142d005e5d881ed0e9624545a980d70cba19f40a4401384160c8c00b81fc801f2ec4089813f00f2041455f8ac909561e02004cbaf000e02fc0f680090cb21c745d8891507d20c9c0fb874b075e234c008823b04c213ec42b8c5f074e060c14f829100f2259c4b48809102a13d40078013157e2b241a6401b96a6001c5d78659016a24543a580bf001a01e44bd897f12fa03e400d820b05b6089a00dc00911a6003c00f8abf15921a3442b8bbe8033054c2374011975203a45d7800717520ebc77b800d1be6377c1188463021e192456f80bf11a6006c5d8826b03da0c5c14385331c8611847168653025e1a545668031095e3d1c1938711017a151402e804700a200747e282071cde35b449c85830eaa27ec35b89590216152c15c8011000e2ebc5d483af001a2b7c469801b17621c440288461159a02f400c81c90d6a1d2a00cc1ed174e205c19386f1004213043a581370ffa07d40fb8139019211fc03c4011803210ec02c80211eba13fc260874b1eca0044080402197522ec435a874a80371c7432c4019934a269c17d4015902e04dc39e860516aa0b12003c01916e6001c48f8734800f001c00c8bb104d600545d740118de22e9c1e980110036098409b401987f6006200ecb7b10ba1e9c304863b0c7a20fc38686f115be1a3405e8041106e1e0c43b82250b821b1c39984668033001c0128baf003202e405d818c8033006400e80210e52009a010c025175208ec1168007175e00840fa8028804f2b7c04f40258032047400e401597521234025823b049e13dc14783b90632005403f87fb06ca06bc03a802e803b00640138ba90042001c0128baf109600546418ba701662ea4388846106ce0af425b81550a16039c290801d00b6122424182150ee500960128ba88053005425f848d009608ec14783b903ee039c10a836500a6010c170808106a5009e0038021174e2ebc00a814f06f100964698654804729bc123402180422e9c0038ba9175e053c0734021974e00841cc8bb0804300340108007175e006401180270049008e0038baf0046053c0734023804200343888adf0de200ac14d8022804f053c07340258e222b7c378802b16a602f41f48bb1122a002402e87eb0bc221dc01188af143a1eec2d8857708660a44224852306ae10a2011c0bd17622454004805d0e22212c3f585e1061a20dc33885890b5e07bc1f140218a6639bc01089390046390c0f64023801a008c716865280471acc6b6402183da00841cc8bb080432ebc7218f0b1eba001c1858019001a1c442998f471cde3e146f98fc5020e009c7168ddf047208c418b846304ca1fdc2e286d9011a169c56680211ada38b47ae85451e8e2ec46f9858313f625644ee89c7004a3d94435802301bd009e0a78378804b3d747a38bb10d06169426189f4803f03bc5d8401991a62ebc00c8bb1006900760588378803307b40038baf003224744908107174e007441b820106f100660038baf003e2e9c00e8027153a2a5455280070e222e9c083802500322d4c014870a804f39bc0068df31ada034c35983b10fee2e9c721853300d63c2c31285d104ca155c0038baf003a1514185801f1f0a3d7408380251c5a00647ea8ddf0b0627ec4ac89dd0eb601f454a8aa5006200d40138f471f8a271c2d38f650b72008c4358a9f0d5217ac06782b30952032c12982cb01cd009e59c860f00e6048200fc1ed003e2ebc0038ba7003a248448e8007106e08040734025820e029c0ca8378804720ac07484ae803f001c5d38baf003a26f43dc80bd143a0c3200ec2c107de11ec5d48185003211cc14180248033053c1bc401389fe1d341958378800f0fec003400f8676098a003c1ed000e003c01b801911a6003c01e8019001e004c01d8fc48027003c0038019175e00745d88921123a00cc6f08e2d003e3bdc737800d1c5a003c003801300322ebc00e881d0066378478585331c8637cc11886910c2a194c49c8f851e8e3d7400583dd04720c5c3fb86950eaa) (ReplayFast.packedGroup 4 0x2b7c0fb81f50e9600440078921123a217c030873f001607b40068007175e0f2432c871d064e000c00486f10e9607dc0088bb1001e248456f891d10be018439f883506f206841488015053a091c34681ff174e018c140400f800607b43788007017e2ebc19386590e3a2ec43a583af11a60f24098800f0e521c9c38f8017176206c434585d9151e1b8a00bc01300f212ec00b800d001e1ca438880030de22b7c0038baf0cb21c745d883af11a6004411d84bb020a17643be80230f3e1a6a00bc5d903fe091c011846903ce03140298b550afd004e0038baf03ee0044009821f1069004e0038baf03ee07d40088291034207c410f400f83da00343788003000e2ebc19386590e3a1d2c09883c90012000456f81f703ea004433c868d00c21cfc1bc8835053a06841488079001607fc089817303720dd45aa8a5e801718740f3809b16aa1882004c1ed0de22ec43a5891516a6035c1f280170cfa312404b4003975e001c32c81f7064e0f2400880bf04c20e9c3c88ba707ea08a40098007175e196438e8f47075e3bdc737800d1be607b42998e4300160f747168239062e1fdc34a801103ee02fc13083a707ea0c9c1148bb1174e08ec27d872903420a4400d8f5d1ada1acc03d8755011a1b4c0268fc507921e4419884f5139a0a7442b88690de2)) (q (ReplayFast.packedGroup 3 0x4001800b166e003c005800d000e02fc5d783c90cb21c741938003001207b456f81f703ea1d2c4698011047618740f3809b16aa13043108461007e060c38981af00c20bda007c00f1346248448e893f0e06091c42f80610e7e20d42608137101a22ac12c846901e60cb2007c003000207b40038baf0cb21c7400686f115be0ebc469800f002601e40a2879b151e27cc0ff81050efa04242a7400f801600340038baf0792196438e8327000600240f686f1176207dc3a580110cf21a34030873f06f220d414e81a109820a443a9813700f2026c0ff89930e49002e0068007175e0f2432c871d000600240f68bb10de2) (ReplayFast.packedGroup 1 0x175600142528baf0022001c00683af064e1d2c0f681f70cb21c745d88adf0de2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x88018006000008080006000000004080020008000000818000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x88018006000008080006000000004080020008000000818000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x88018006000008080006000000004080020008000000818000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [51, 52, 59, 87, 101, 115, 122, 157, 158, 175, 183, 205, 206, 219, 220, 231, 235] 0x88018006000008080006000000004080020008000000818000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 25 ≠ false
    have hv : Q7.OrbitH7.ext p d 25 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 24) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j16.mpr trivial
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
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 57 ≠ false
    have hv : Q7.OrbitH7.ext p d 57 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
    exact (j15.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
  · change Q7.OrbitH7.ext p d 103 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 110 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 45) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 45 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j14.mp hpred)
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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

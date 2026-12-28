import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2b3a133c38106ee045a132c03d07020d2a131c0ad022d098669b8d390f122b3a124c24915a1097e28d8ad684bb29bc567425b95921a2c12582598d2a0462032c065022d094e3348ac684a3035c06d810e849b1224243810e84972b2434580bf0d1108f635786b115c508e64f989ef13da27c408c86a90d562b8a11bceb513ea3ada11acd3704b234e2119cf030a963c12117c91112160462116cacd038a13740f8cb1d03e108ae6768d02843709e45694219959a07a458f81c2842f278c5b489e682573b940958ee683db2b4c15481ec842b390c1fd8e4484270e1c28d42119c3a38ba106ce7d025239fa104cf070411082e59d851c83ef07dc788420983ee3c3a102c9ef13da2b8a101cacd09b6070a0fbcf0b025a3c320fac689159107b6569821f03b507a60fa8acc83cf25f44a441df818a034c08c41dd9a6e094469c41db84ee2b4a0e8c51915ad073e192831f021d073656681a909aa053a0dcc32d0371072e13f8b2704f5071e1fc83f5022d071650a81c383de2b320e0c87316d221da0dfc667158d06f647e8901023106ee3358ac683730c9c08741b3891629b40d941b795a21504059823e836b150428a41b3901e27c44da41b1912e226c08941ad8a4e1dba092c08f024906ae1c8838f021d069e44a894a834b3cb479e415182a2366a0d0c1511b3106760a88d96833705446ca419982a2364a099c1331961065e0998cae832704cc656418f826632aa0c6c133195104ee09d8ca2831704ec65041898276327a0c3c13b1939061609d8c9a827f04fc6424181827e320a0bfc13f190105f609f8c7e82f704fc63e4179801631d20a5c14b184505de0a58c2082eb052c60f41738296307209ec13d1805050e0a18bf282d7050c5f84145828a2f9209cc14517c504d65ea813502722f1a0b3c13517850596562863082c72b142ec4161958217020afcac10b7d0576561830282b72afc0c5409d957e02720acc94716da252a0abc69f0d422b8a0aac11f0c22228430241539b5a20c46d741519b1e00046c8414f83d62b320a6cac3026e06b2013c349004e0d420a3cbfb17fa050630d8ace816f02dc568413f98f2048463d413b992e326409bcacd03562b42099cca5024e329a098cc6518c630e458b8c3a8017002c62f8c4e801705340a7814b184a052460b8147180e050c5fc8141026604dc09d813f0262002c79d8f391711002e0058b96826304c45d2413f827e2eba09dc13b177904de09b8bcc826704cc5ee414182822faa0a7cc27186d05360a58149027a312c6268c391876309c6198c23182a300c5fd8b0517f904d609a8bb1023a2eca09ac1351769052e60c81231835052609e8147180904f60a4814b027a04e409a8bd717b22f445e28bc717822ed404d8bb2829705145f3414982862fd20a3c147028a05045f4414782862fda0a2cbdf00062f820a1cbed023e2fba0a0c133027a2f6a099c13702662f2a09bc13b026e2eea09dc13f02762eb209fc13f02823ce479b8b868283002c5ca413f82622e8a09ec13302722f22099c13702662ee209bc13b026e2eaa09dc13b027a3cdc79a8b84827b002c5c9413b82622e8209cc133026a2eda099c13702662ea209bc13702723cd47998b828273002c5c8413782622e7a09ac133174e04d409b8f311e5e2dfa09bc00b171904d60988b9a826704cc09a8f331e622e0209ac00b171d04ce5ce813195862e62005cabf171500260048b4b001504be0048b49001504b60048b47001504ae0048b45001504a60048b3f0015001e0048b29001500160028af3000d049e0028af1000d048e0028aef000d000e0028aed000d00060008aeb000504860008ae90005047e0008ae7000504760008ae5000504665628ac115bd045e5618abf15b9044e5608ac515b5043e55f8ac315b10436557800a82132ab40054107954e002a07fcaa5001503f6510800a81f7287c00540f99432002a07ac98f001503c641f800681d320dc00340e78ffe000a072c7f70015038e3fa800a81c31c0400340d58df6001a069c6f9000d03463798006819f1bbc00340cb8d8e000a064c6c50005031e3618002818b191c00340c38c86001a060c63d000d02fe31d8006817b17ec00140bb8bea001a05cc5f1000d02d62f68006816317ac00340af8bce001a055c5e5000d02a62d78002814b16b400140a38b56000a050c5a90005026e2d380028133001c2d28004812f001c2d180048123001c2d080048117001c2cf8004810f001c2ce8004810b001c2cd80048107000c2cc80008103000c2cb800080ff000c2ca800080fb000c2c9800080f7000c2c8800080f3161c00440778afe002203ac57d001101ce273800880e31394004406f88ea0022036c473001101ae237800880d30c54002406786260012032c30d0009018e16d800080c30b24004405f837a001202ec1bb0009016e0dc800480af06cc002405583620012029c17d000101460bb8000809f032c002404d81860012024c0c10009011e05e8004808b02e4002403b810e000201cc085000100de0418000805701fc000402980f20012013c073000900960358004804700ac0004021804e000200fc025000100760028023000d006e0028021000d0066002801f000d005e0028019000d005600080170005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x18d2184caa30bb90a6655086bc852f2a8450441af88d60c2207bc46b01ed06962bc81ae813f15d404f4135826a0d7a0a3c13518aa051c14c8c6a830b04d40c281a518ad04ae095829686a70d4c14b435782560d5a1d4c35306ad0e9e7598ec2874b3acc76043a39d623b021d0ce931d450e7e7498ea0873b39840d043999c82394a1cbce3f1ca50e4e7208e50872338fc728438f9c3a38c21c4ce1f1c5d0e0e6fd8e0e86fb37f470743799bfa38421b9c1931bcd05466af815086df35840a8436d9a6635221b4cd351a950d9e6858d1e8017002c67d4363801633e21afcc55030904d61af813518590d7e6148c4082973c540a541979e26052a0c5cf151e3106067898f188287050c671416782863382005c143001633920a2c1671991050e1af8181032e062c0a2814319250d7e0b38ccc86b7059c665414b9e2e052a0fbcf0903ed0a5e77c829686af3bdc14b42c79dea0b1a1aacef3058d04ae767812a86a73b3409542a79d960a9a14dcec9054d0a567638294834339bc0d0419d9cda0672106ce6b041a0a6c73b420d841a3a0a15fcded0543054c6ec41939b56064a0c7cda9031d06266d38188853b368c0c3415383320a741508da102a636c2150c2a11b7d0a7614e8dcc82a335c40a8417d9ade05f20b9cd6d02e50a8e6b4816a83330d140cc82a31ace0afc6bb42a3854636121a2cd51068734ec1a0cd25066b3444198cd01065f33ac195ccd7031b05ec661418598d2051a0bdc299065606340c28c8b18ce05ea195ccb319690a6662981a5985230f209ccbc1027105de5df8138829706940a581771e45052e0a58f2a834b069414c81771e410a660a58f28825704ac77182991db104ae0958eec854f0a9c77082991dad0a9e0958eea852b0a5476f82991da90a560958ee88343068414d8e7a83430834743419d833a0a6c73c419d841a3a120cdc19b053639d20cdc20d1d01064e0c9819b02a636e20cdc2a11b8d064e14e8dd4831f063c0c981531b6d064e1508dc4831f0a746e941898312063c0a98db4831f0a846e14189853a37420c3c1870312054c6d94189854237020c3c29d1b9d05460a88187057e35fa0c3c2a31b1905f60d0817d057e35f20bec2a31b1505ce0ce8173057e35ea0b9c2a31b1105ae0cd816b057e35e20b5c2a31b0d059e0b38193028a323c0c44167996632e20a3c147031e061c0be8c8c828f32cc65b413982e60a540a3816b0272059c15343258dc62b3a190cedb142a3b7218fce650882399a0c1c9871591048609081a30305000600088431056201a11ec11f0166022211cc9ed13de08f411c431d84f21faa18dcad7073a06d218cc74d02a90c5e563866516a606ea18acacf0eee2d543ba40cd82460332189c51d15ad0c4628a8ad6861f147c56b430d8ee62b3a185c771159d0c1e3bb8ace860b00044034303825a2a32180c005108104be097858085fb198c56342fb8cca2b1a17cc7b515a50bde3d88ad285e704dc56286e685bf000416f42f1816e2b143174165816e0592094c12913210bbe093870285db047c044402d823a00b20eac1d51595075e0eb8aca83b3076456542eb82421b32121c24315a109161228ad0848309045684247848e2b42004c00915610b8e3b78ace85c3145c56b427d84fa2b4a0e5c1cb15a50b763468ac885b7047c30242d98d222b2216bc68915910b563478ac885a71ee456942d18d162b22167c7b315a505fe3d78ad282eb00242c5414582fe05d46368c6f0262313c62a8c3f184e05120bac175059e0b440ba8c27028a31046148173052a051c0b58139054e059c5df8af917810b460ba8c3b187e309c0a242cf987230fc6138144845f390c1178e4483a7074c56542cd92b20562165cac70f8a18640df42bb897612e454f8b3505750b26566819f03f207a2153c2a717a50a5e14b8f00858f0a5c77f417582ea316a0a3c14717fd0a5614a8c0c858b00f4014834a858737fc1b98e0080cf0d24033834a8583001408b42bf9aea09e46b942bd9a8e348c69542bb908e251215bc35115ee0d3215ac5d715910ace26a82b083e707cc56642b189762cc425942af91fe23ec57142ad89b612fa155caa10b8909e613c87e9159109e656982af15a108a6569828704f2089e1148227021d05e608e85b282932b3c3bb8b5d0ee504fe36b876e827b228444e811282770fdc1f98ae0826725245b7894480170aac15681330276050c64a813f0016309c09e8c2f02f204c4621400b82f204c40a48c4718ba002c63b42ad996632f2155cccf198106066598cba82870604155817518ba050c0a48c48855731cc0ba8c59189d05d60a18c45184e051609a8c2a828704d409e8c30826b05d415582ad028605141538134855b051c60042ab852a303a153cac9179e175c5e842a39b02001c6c142a19b7600146de429d9b92211c6e5429b959239c44c38e7285332b2c76884cf1da50a5e77e825d1df505de78e812f1e3d052e79280091e4d052609e8c3502960a540a48c12827b05dc14b814702790a5e14a8c10828f2fec5fe8147012a2b1a11fc23f15a10a5660480b718150a366fc8e0b1c1a37fc7008df3166e37aa0f7c38505ca0f320f5cacd03d6015c0f7428b8232048c08b4285908a079a13fc87d04ed09ee3ba8ace84ef220c08c40f181e203a44da4273826e02dc11f426f936e2d9c4dc426b8eda)) (q (ReplayFast.packedGroup 6 0xae2298c51304ba097a04ec09501390a8619582a08a5f25644a5407180e22b82296ce5d0339016602c802c8a571334097452981da043a293c3fd0dba26d2290c6d705d5147e4f8882713c5147656b856904bd069e4ac81a68a370d6c1cf45198a2a0dfc57044939d2a0f5c75f835703ee124c1048355054e08dc75c44bd9c92083625e8e590419145e34d8ac88487090c568449b803600640b48ac709422b221d3ce951d323abc1d383a903ee124c104835509360a6a1bfcdff06fe380228ace0106f637fa1eacdff166e38020cdc3d503350c4e56b82e1167a0c4a27dc4fb1599144e2b58a9f15a51446564897d05ad143e613849488bf12cc22f423592fa2b220eec23503ba2b82283c8a9115a044a006c00d065a00cc283450b84fa2c440ed450987fa279a283c10f04a200b2282cd37095634e2281cacb050e0752280c34d16560d2a162c067058a045a27fce4d1d7a3974756819d09fb12cc74e44fb89b6053a27ccb2b079113de1f68b2d07d513ce1e68b03078d0fee3e2861905f9025604a83fa89cf2b2c26484e689df000c08b44e9923a0ff40018405022d139e01f81d289cb20b418244e389ba030a270c43f0835137e19281d689bb1f240ea44d79bd638246eb83428443088456844d395ae087c0da42598d26096202dc1d300b6075217fc2e706a10b7e1c282ff05bd12560988c4e88c30d1c598834e87870f0c59c83c488b325f44a24321824e046218fc3211d5e0e9c24d845882ef0c8418f84951c1a386c7038460828b05dc66a8acd15963304100814519ba33c21cec32108b10d4e190835286b70c7c1ce419b892a0c7c0cd429586420a52106c31f04190cae0bb835a853b118c14e418988c6062209cc17702720cac6ac418f88c6063a1b9c46306e513160bb814482f704e40bb817a828705dc0a1415382ee118c09c8152843b05dc09c821c82d704e40bb846302d6385a0ccc13902ee0662197c17702720cba260c13902ee0cac6a9418d82ee04e40c6418582ee04e40c2413182ee04e4098436780160d9a1d4c321075104ae190812a86af0c841ab42a786420a9a14dc32105350e8624a83a0873f12541cf419d863e06720d0c31f1cc6068225ec4951d1d12ce24a8e9089630af46868d1689571e1c3c18118895304641fe882513c9129e565828703a501a60348116894737fc1458e008943319434d8c62826b388c10a8134893f2b4c24ec2a904f9126e11b8ebc893304e40bb8cd50319124626484b886c707dc1aa82090925059e10b882f040a284c4ef400b82ee0d8c0b38cd3092e1244005416782ce002a24bc201197d125674489991d1505de6438325191104e65658177008604e2249cf1b029512460a2814288931124215448f81360b5a0a0c1410c320f2a246cac70d2a02e4129448b96a20bea242c6970d322b8a025cac90232174c12d402f805e012c016448389aa12fa069c2e301a60c32240c035005911ee415811288c338647168e3b08c111e656982a903b5083e673820f19d1051e66a8186826b389c71b8e48826304d409881468127024c1f044778006071a23ac287159511ce6ef8df28403339c1008ce88813390c2048e4488e33a64754446f8302065a236cd370f0634e2230c39907b20e7472e839f033a1182235c1c7079505b641589e482d33194631816902da045a234c0d504f5119e71584659c763932231cd9d05d2367a230c3a31d22116422fce9d08b73ab475e44118822045a22cc3a9053607dc1aa81810412065a22bcd171a55115630b88dc88a3183416d444d95921a4c31582dc889718b416d4447817602e417d40c385c6030c13d4437911222145714427958e1a4c30981be884b132456540dd8622150456840d981b203740874423942a12da20fc95512ba081213bc2770f061e1c20f42778efe1e1c3c4878304ee2b8a20fc8870231107650a84db10dd000640680008837132401f83488487090c58e824481bf087c06f441983f20a2a20bca15096d05c64cc84b482df05c40b78ae0882b02dc16b44139012207c182440f8fca1f9c102440d84960b4405d83fc881702b412140c18182031416e4403958e185434981be87ff26544cb81128573265415c40df81be0f7a1fec9f113e604621fdc141158d0fde13c82a905f10fce5688247161a09220f8cacd03e2070a1edc32901ba0f6a15cc80b00010a9615282b915c10b7e17282de806300c406e802c87df2b5c2a0831107d30894111810e87cb1f943de82f887c707e40fe81c687c307e40fe811687bf0aa4143828087bb2b2c01e81fd03ad0f6e019802c866f0cdc19c810e87b3393410a43d79d2e3aaa0cdce8d1cd2066a1eace471cad0f4e7128e3887a3389471a43459c06385a1a1cddb1bdd0a8e6ed8df4853b0a8c14e43419a7a354a19acd3d1ab10cc66898d26857f344c696418d831a340a0bdc17b19bd0a866628cde833305ec66c4187998a33620b5c153057e38120a9c153054237c20a9c15302d6061c0cc8da482a7054c6ee416b865e05ac1a28d6a865f0cac1a18d54865708741a08d3e843b087419a8d28843b08741988d14843b06341978d04831b06141958cee830b05ec0c68cda82f706140bd8cc68113047c06b808f043a0222145c3811102222c1bb828a879f26242e543bf942e17821dbca1714190eb65408a7e87572a8c375435f9546) (ReplayFast.packedGroup 6 0x142e002856c83972b4c28581cb01b6089a30ecd3704ee34e230dc9f1104a27a2277c1e3047d0d0614e81dd0681095612a84ee8c2b026404580970951183e69b8d390a0a095c12a82c08bdf07ec2f7460b83263ab20b1c2b502c518066ff8e010af216b205ac0b505f9135e5668cd504020872203ccc115962b3466a82010c010f562e083d509ad10067218e450802101c57042c78a5a0b1c72646099ab61622302ccf10b790dae1b582fe8b230e6c2c846039c0e1702093c1270ad9055e0ab83fc8bfb17046958e071a8217f2300c187045517fe023804f09ed17f66f98d5702e6377a2fdc335046517e61158d1882bb20c40ae432184560cc2131c1c704c50b1e7218e4508120c82104c2c704110d161a0829d06860d741a245f79bc237ca190c91d06410fc670385c11c4d0bd61fe89e484c70fc41f682f504c517d66ab81728be713f47568ebd05360d8a053c0a705d90d3e1a88afb069d0cbe197829c88b70e8c27e845b073917c67148e37042a39222f7c28f03a917b63de87c709ba2b8c096856282f3044c2ea81788bd70c242e345e9822611fe316847e8bcf0d0c1a245e59a6e16bc69c45e39bfe10dc70045e18ba6111c43845dd904a220443841b5872a06d22ecc77f15c5175e5398ae28b9f150412145cd8442087c17b45cb8722146a2e4c97d129902d605a81be827f1864536813e8b8b256417e4463830e118a081c105020500264c180088aa7022c02541038206074a16ccebd1d52154c1b1429f96ae0b6206ac0d5037d09f65698283053e09f22e1c875169e21e22d6c8810231101644a897712990d56202844880e30d54104406f86920d3403780708717256444a897912990e2644a89790a5d08ce1c582330711124e119849288df08cc1c5846e82a30e2c1198150874f08cc1d3431f84660c7a0bbc38b046605da24cc5ad184e12621cec23307390d161c583448273309c2d68138871f0e2c1c74211871608420bdcc2702f5087661385ad043906666138198865f309c2d6832e8983309c2d684c0831b309c2d6818c830b309c0c24131984e04c2115c5ad04550d9e2d68366801716b40058d0b1a4107de11981f6841308cc10445c1871638622dfc5ad1a1116f62d68d068b770e2c70d459d8b3a0d422dbc6190f8a0c5c05a82fc862f1f1416585b7062d16e64c085d510dd0b8656b830f164a0b822cec4410b3916de02180d588820d22067c0d104d60354067842c81c32b244c0844d0095034606880e113c905ae21a841a82a716b41c58c2702a60d142d9816a86c708cc1ab836288bb16b461381990456125c0c64335866a05ca02ec05d07e505d622e81748b670f546f5423384662b422d8cd31057911a607084688b5f095c56841df85c6077c18645ad99fa088467f45ab899212d2258cd231a5e12c22d4c2d10ca205e21b8c03d06e214022d3c4fd1d59169642188450225168e04b808b07f916864f889ba8b3f0d0414e404380862b2a2cec04305f9166e1e8819a8817150420545999a6e095469c4597864a26d2182c1130a0e0c122bbcc271592313c2508184892b309c24a456b9a3234ac2bb4221844215ac56942138a82084a2cac54d1bed164e6a787ab1a99164605983e68b1f1d2c3a681128b1b159c219458b823e044a219c4c9096d10b64f28b6b13cd101621684328643101448b83208adf37fc1338e008ab705cc6a08d5686bb37fc29e8e0086b30d741ac834c82fb256430c88dc82e715bc0b941518ade0da469881511a8a0dcc6ad838302fa08442a683911bee146c70583a31c36156c1ce429d8ade0a722c4c56f02f90dbe2b7836e8b0f15bc0a841538ade054a0b5c56f02d5161608b81c705ce0f2a190c321022d160e1f683eb030620c443c458180ae01540ec41db95a60aa40ed4093879a0f2417380928aff148c2928562825f1494097447995a6159c23c445f88fa12e201cc037007208fa1c4cddf1bf20a341bc8e1b071238ac1c88e3b0a3639341d1852d08be0e72253cacb007e129a2bec7c50f7515ee2558ace893f132425a447995a6127c588847888db11b456745799bfe222c70045779a863434198457593be2de44f045738882106a2b7cd650526358a0a1c14319aa33721c5ce151c260e2a2b6c69d0d460462092cac7021e0364092456b8ea22b3a2b1c1ff03f62b822b0c60f05b515762b682808ab738ac75e8e3b1d5a393429684fc8aab33041508acb19e233cc1008cd3030d10ce2198ae08aa73ae4153446f842a388c1518e0d1c3638ac71d8e4d0a5a13f47568ebd06ae07dc237820906aa0a9c75c8ea91d32083409a8e191c0e0b0c26b430394ce0c0a1b4c3691a4634ba2a8c567049a0c42259c2cf0a262b5a231cc4f184e04c220cc0bb01620b52207cacb064a1b7420c81d6881b2b24207840c874308145718a6713690e7e46182e911921384423894686b70d6c1d041a183420e820c4c1a1073d05ce0b981888287050c67b43a189660e820c9c4b31d3d063e0c78463032637a22a7c18f1bc915360c78de2833b397c0ce452981d614a2149cacb159e1f841498ac68a4f021c293454989922b2a2a3c7e50d2e0b42000c9950001037e2b480de81bb2b5c3a880dc87cb0f94569447f8e9a184416d42df864e11fc16f4543915a112a29ec88104ce222c190450b8a162b4a29bc74d0c4e182416d42b9913a))) (q (q (ReplayFast.packedGroup 6 0x33e58a80ce8887190456642f785ee2b4a156c323055909f6221827c812714a4049420b95ae082c188417f82fe2b4a208c89b08fd081e2088e428033007400c82068cf709e411f46079c76180c10d4429959610a433b420f8c0e083a10dce95043519e6010824c843738cc1ec8135043519de42385aa831703ac0c5467584b219d216cce9505b1176606585d8808b013402282408823391420484108ceb23ac47682d485b33a6416c46719592096408c862b05a90b66752823705b119ae17283c48cd3097413d466783f62b2a332c4c90a0100960f98025029d0b3e4be813282ff0b3c5b0817e8cc704dc0a7466189120ac232fca9f15a5196e42385c8853738f41cc851b07460ea40a580710536195675e8ead09fa14b4328c2151c990e161c282e507950b8612e82e08c9f241c4878ae28c9b20c441783ea8c9712ac18a4183830625dc1f646498b4a11621f9c19f03e6017c1f946478a4e0462322c1b9069116062c081c68c4b0134312464387c60042320c1f90c81124626d8323092119060cf81f283b30c940ec463d8dae26d2317c4d5092111a60618469023116de2db8ad6893f2b5c28982e0839f159c24f4059821e073c02c44f989f20f1a312c04f09f218920a3c32b159a335466e81468c4f2b1c30c8959037d1896027804d078d188624a832b19ba181418045ef8bde2b2a2f5cebd06af0a6c1ab42db8e9a0b6a0abcac907fa055c2e982d08987134426184b686c7348c17941158c422b2a088c111022a074a1abc35706c601c454f80c6841f18a416d420799ce33a4566820f040d17a6417898110dd16de29f81d08ac704dc4f2434d95a2157c29d834c8a8b09e42b1400994f200220bac54502e9081e10381168b2325f42d281328857036421a842a836306c42f44563826e053a0a3c1470aa3125c30245399d8a0a6a281c53915c1119e0c4862482af27b44f78156850f153414342ad89920ab20a3c2a1028e16f2229c4530855115653686d70c321f143b742f78f8a0bda227cd410b110ed62a6863c850f37dc14343ab8bd6058a1c4c48505b90d9674a8e331c760e643234361889e158a1acce0b071d062e13880ed0aa1052e0c5814a869b088418841399a4604e218bce49033907b6569852903d90bae19485aa857b153c6fb42879c16119a13ec291025d08a648084548437062432041e587fa0ffc4f341cb872618ba0cbc51b0c4d01e608983ff0dae26ca006c389001a12b4196832715a20fbc1c3400d959600340b580790ae625344be8ac882d70ca40b541818da20baa006cac7001a01e456584c912b206042568acf07f6010c1a4842f129a25f45644181958e256403c8181065225344be8ac883032b2c1c485aa801b2b2c264838915a6065c01f8503001a06020cbcacf15962b4c03c8389032e12b40e5821f15a1072e56389590c322b4c2648ac912fa2534067821b05260bf40218349085d065e565849f158e2564194894d12fa2b22006c00d159906065698287093e0c9c0e581e3159905ce08e824c819f0ca407580ed049a127a063c181032d01e64238acb00f22b1c27040a389be0b8a03cc847159613844ac8079159e1f1430c86431682266453688471596132450a831707f616dc02180a302c2171c1d588430b1e0b8c0ef80c70c2901e66a78ad30c862d0411b8489090e26645678a6d108e3b1456584c91bae28541c48cc1098a050c0058acd19aa080466e86051a3a0da40fb800d158e191430c895915a2125469882bd043e09f40f684070c12127456485290a9a0a4c1808e55037e0d3420185f500f21a5441780cf02e500365698489090e2b2c264803f04a208a428181e5001901e66eb8ddf1bf20de4146838f0a8238cc7788e9516823a9426483591bd637cc0bb82130772148c29283b5070e0d2428c803500f2093405983ec86b31504264835906ca0d842c846478a360f6431346459a1a345a321c84715960e242d545918b2200d41264641833a116a2b6cc650ada318a09fcacf0e961f1409f463f8262061a31ecdf70c77382c2df449d893a2b4a0b7cc6502de318a2ddc6030b8215e41a185050b3d0e262b284af0a262b2c1c4857302b10e262b28513059a2b1a1b7ce3d1c99024e1288ac907122b1a008c43f01250036008800f0019063e1b7818e8b0f161c0c7437386de0dca0fbc58706e5062e0fb818a830307dc0c0438f8b760e3a31cc5bb1c5916fe2dd8e2a8287050c2df45899aba16222deccf30b79152e2a58ad08b0713dc2c145518aa22b5a205c40b15a1084e1098ad68a4f024429345478a8e2b220adc32502b5189627e83a6853b189414e450b828a345a0b4cc6518c6142c0b445fb8a9a0cc42fd45ad93e61b942164129847204a410244c1885a27a453d827285e7130414e40c7818e1b74179459d847e011c12341738b5a05ca1a6c59d069915ae6a083348603348c2b54173837a0ff41808118827304e40b943fb87f62b1a31ac3fd13d117660528112853f2b2412c829f04b5098669b8d3904c21762318c3911c7618be28d8e4d0c4f14b422dcea51d2a08dc22d422b84560afa0beca6d02f9189668684c08be73a9411b83a31d2a17ca311c8e311ce15d2180c827101e0c02233c5bb08ce14b2310c1d915ea075a0a2c1450b7915562aa85bc8b8338242e0461f959a33541008152824f3194631812702d1) (ReplayFast.packedGroup 6 0x2b5c23e8489090e0944134826d04e209d400f8167158e25643cc84030f4a2a6454981570f561eb409f8acd05722b244cc8ad101f2266408f88a10ac2018c13989e5142a10cc56540f98b4a044c0bc85d5091e2b2c0b28093099218cc07c86af052e0c940b0826e83e714bc142813f02790606043855282cf2b5c00f82751c6600f4244848704a214a423e8e551bae3a9476282371d2a02c662781310656050c0a38d1d1592117468c85b100160da41b982151c462b1c2508c391de233545668acb1982080418085890a9a08cc68681388127136c191843280ef02b4568407386e2098a036c2d105aa02dc33d40699a1a0c042fd405f95ae134c59e820a808f0c940e9403d84ea2b4456b84d3070d007e56b8275003e09c45688541041500ee01e81fd03a900e62ea85a8806f2554571402b816221e2014cad70a7e082a012c6e50301007e00f8ace80470ad450a814e804325245b98946803f007c56b874d0e961ea43cf87ab0912121c294825115922b1c4bc80210b4a251428385d50b5100862d28948803f007c56380db01ae093456b401f93323a5413a827104da008c287832b0286002c01b8ec515ae11f4244848704a22b246278c390a86051c68e8369003e1e8c3d680931c463bc401088a9159a335422e8acb1982080468c85b1060216240c78433159225e422684a1189e08dc7528e55142a136c6f58ad1105e00ec6eb854f1bbe37dc1468df306f20e3c2df829b1c4e180c2bc83fd085a13042ec851080431e8c56485430042032c565858d142a16b421689f101c100863d686491591007e56b8ac912f211f401b8023133209d401481370046266413a827104da09a423e8ac9003e11044ac895512ba017c56886e5004a12244cc8a150056198c01081aa804b01a43f287e7004a0814252882f13d2152c11f8039048e0934023862080d32b244bc857d089a2a64034405f803e25744ac84411592150c23e8037004609d4138826d00be2b24138826d0f4a2b340128a1509b6169422c882f0b72141a02fc57d153224a4496805f13322854252806d09b62b32036cad1159225e422685e9105e055c2ea89e90982170c0898a7305ba0004242888906a1017e25b85488053017c3d28a93153211340148a1502ae10b202fc5210a8615f43f287e70c92141c0148a15085a107c142402988662b2a012c137004a19e42a2401f9592150c01b802304ea01cc244848704a21f14564842712f211f409b8023133209d4138826d15a21b945668077070e2254015801f1592109c4bc847d13320ad4010824d0072152c03689e907fa111c43884db0d31007e27d81e90cc6129441785e107fa04644f480050a9608fc01c8247049a011c02f801f0052045a03bc47d0dca12242438ac915a209443e2842712f204dc01b899904e209b44a587a515262a640348a150cc600840db824c80e701cc50a84b7084901ce244848704a21f14564842708fa04dc4cc826d00ee0ad4010824d0072152c039882f13d101de244848704a21f14564842712f209b4417807707fa13ec2f04077959225e423e899904da27a42a58039049a0474283811310862532039cac912f227cc4f883fd04b20a7c17d87a50b6a141c4a5402980521402036cac9104e19d2015cacd0dae04dc4cc8a15138212dc33181f3099601cc0108667137226dc126825d05d200ac01c83c7078a14ec29a806d00ee2b82034cacd105e055c07089e9098200142a581f5047e091c15a804703d20f84565403b9a1a04e201bc0ed01d6093456b4023804611f456b4023895a008c423899904e209b4564832907162b5c4bc824d064601a4564802313322b5c126884704da09c4256803b064620bc015803712f21e945498a99089a055c0b38137029e0ad42a382d10bd203e401c824913a612142768789055e0c0a0b3c44d02ae2b2410b842d14e6284424288f705b901a64a28949088225544ae8025026e01a42e985d50a0e14843d1844d07fa1ab410b842d14e623c4508838880d320bc56485470bd203e40b38a130bad00960158037007607cc0128039049213b402f862509f201a41e246638cc61482031c0630046043a0b4c59902d11ac60e384f88977285425d45fb8b1217ea02ec19f00b9035629980d48a8718342a146af8086074a356c82f14f2284c4f4445d99aa2b345638c3909421172355c5a512ee21ba05dc24b05a202ec08c46438c860752354c5b30c051a9e6f986898c061a2470046a59a4634aa351c5e50d391a86423832908b117ae75683a50bd50b6675682d881f321bc07c88768c432b2c01a8621058a0752240c32d09011a7e29382588d3b141456880030b32045a12acd1706ce054469b8d390a0a0954568469b843e2b42117c11310520c12103c22f0006081a34cc43315951a5e04a81488d23134426c8ae0832f389c0cb468f9d8a1a0422d468d8f3a0b5a345c38d0aca0b8200cc0190945065e74a8e3d073219440cb46559c4e0e7671e83990a360e8c32a839c8d13180c2dd88811bfd1a1e106864f842a3922157c2af0c9e13e228bc51701991a162b384d28d03135423e84ba8cff10cc5654641865210ca299c0430375140e29985028c432b2c01a805a8adb025c048856d1591133e0a184c5198111fe2a58a7c82c32b2c2678a0682bf010c0b04041958e01040af44558e9611520c6c18d0c41)) (q (ReplayFast.packedGroup 6 0x6241d182af03c20bec34842af846e3a941578e550a5a13f47568ebd1d8a0d5a17dcad10a8202b42ce83ed07d201ac01a832d0cc9043619280a507fe0ad40f48203038604dc50a84a9015e032408a81130b4a0bec000891f0aa5001e05281490c1a0ffc309825d0a4a09ec09d832501921b74003811502261694254882b015e00ac4f282fb021a107a2c4c2c915a1161e13c81cd15a115f634b83c88af32b5c2bc82f70af71f1415a8489090e052404a857b0902089c087823d15a115ee01c857a814f1204053810e8af71a0c56445558aaa1a3a2bccad705ee159c2698ad086171f141e3814104ba0c32023cacf14da0524023830a8ac334e43b08ace85eb11f417a45598bce16642f2856e8aab395429644ff9c7613fc1ab44e59a5614aa13ace3b0726393428d852d04e902060c4827480fb01f4040834905d20ffc2724553905600aa279cd4d159a2b2c10081450bf21a9429543c7879a13cc1e38ac7012a11043e282fc807b1f1401e43cf8f4e251202bc15f0e120f3c387405580ae01540eb454f888210bc4a6454d89920aba2a4c3590a5e0e3a29dce4d1c76127631d849d0a5f16cc6f941cf9332073a150c2a10b7a33540c3452b9a1a121469183208a3b137405140478526011a287c25d04bd143617489b489f712ac3bf878910fa2b8a274c8250956173a271cac9189e12840cc44cf8c0a125c09843318642125c19844cd88ba12c2014cad70ace00a2265c18706411306423832312ee00aa098c1310b7a335431f4303865617e41818cbe84db0d9c13643f3885211741b484b107e512964cb866282f70e2c0bd449d9c1a16fa24cce0d0c710e3e706838e892b382c31c42338a9e08ca248c54f1bf1123e2a682328917350c2c444859a8617d2241c4cf1a3511b62678d1c8017133c00541438286346a22ec1431a3910a60a1800a857f126415f433189320cc2195c4991a310a8624a82a0845f1254195413182620a8205ec0bd022506362d2822e8273063409c40f981f22b5a076c0ed15a509a656b8541044a0e6c134425384a62b1a203c26915ad04be21e812e804b265c012428d810e0a32202c9790a0e2542201cdd7028d0f564be803886fb133c0a2837d1a9a161c1ea860884db0da413643f38c12161a136c26d0b0d0f5668e84b0828f133c0058d0d1a360da41b984b1028e04c462743a78cba0b8a1c5c13106550e2623e848286fb002c68e836886f337ac6f9830086e3132425b435f8c6e0efc0b14351908e0ca44a6416b85d205aa1a1c4d508650cd6719813485e73a5427e82d7041a39542b2868b08fa116a0b4c59f05e611b40b4431f9c460f4c327430f959e137c271402b805621ba182c99905610c0e1008acc86030f5430140d795ae0e542b2830e802b0e1c56b401395ae0e5428e400f802a003c0098ad7049a035a16ec6030b8216cc1a142d9888a0a442954059821e00d402c42d79d2a3a641d38a9f063d0abe1948565097d0a8e2b282ea84a7122c129429f818e15c40a5428d813215ea142c50d09ea13e2004ca130fce2a64004427589fa17aa138cea507460b62027c04f009a0f2a137c03f099210d4194806684db12c430441d380b6074c274859684d3097c5a181d084c7024c5a1849084b70ca432d42499a1a0872123c03912fa2b2202ec05d15a100ee01d8aca847f2b341f98ad0825f0a242ac84cd025d08ce1bc837d0b6637da0abcc4f026215542038156830f12540c3421789921a020fac2210a262c9c17c41f3899212e20daccdd0c09062e17383e08303173456841678c121a6c6a64157860217d4568821f1a9903ee56b838d0a3903e62b281b481db087c24e40eb8b8a2b1a06dc99909a5035e56b856507d206d2031c2a300c502f64108809060902c64ac840480d334bc6a240638d5216ea014cad7043e00a2025c085030100e601c827104ea2b1c06d80d715a22b5c126805e807b186433640399592313c267800b0a1e051c68e836900c63a947788ad7159a00f400f8e331d2a09d41388269104a20ac01c8ad7009603b4075824d0851012e07c806315ae007c74a82751caa012c56884d30912121c1288dd71d8a3a9411b8e330162211409f813c80972b4401e884510ae20ac41280f900c63a9456b801f1d2a09d413884d30a822664244848704be0944025858f159d012e6eb8e551d8a08dc719804b04ba2b243d687a50f320b5c168825b0d2a00942d280bd03bd012e29780b0807300e407c8ad70316150456840399caa055c4cc8489090e094422e8d190b62012c7118215060216240c78ad11a4615041098acf1a1a09743e2833100d22b243d5879f0f52163c01c894880d301a44128e950ba6213443285051c0237ac19a83830a9e08446fb83911c16146c2df8e3b1c9a14b4762845a80d303ec3d287e7129211044ae8dd7084a01a469b8d390bca1a7413b81c106460daa0abc0f904ea134c5684069899e347468c85b10b12002c1b4818f042a388c11b8ec500d103ee5678ac905a2096c20a86950dba090c2bd827a80972b244ac8133129a1eac3d687a50f322a4c54c88a10806055c0258025027a05e42ea848f1596132404986af03820c9413780fb02c2282c1af816481f32b5c1c34063959a09d456b84d508fa0ac201ecac9007a2b5c24484870a520944563816712b207cc56b80630a822b42031c03d1592) (ReplayFast.packedGroup 6 0x7f426480e30f8a06b41928049006d014e00380e3004e031400883e303f207f43e282f700a602543b481410b0a0ba406940538992014c3398ac8806f16142d78036818b09e43e282b503d208640e18137142a25dc41786230aea2b444798a7911ee114406280a507fe10b430a841f12a2212c2d28129019229ac23485d31591031617b80fd0ace036c2d2842d083e2542013c00701c61f14013801104ba039405280c5012a06b41928048818b03940528027002209741f181f903fa13240038585079616bc17480370c1a1da4030404980ee0bf40dd8955015e19cc06281df02c600142ed83e10532012435d40778236139a030c3ff00c226d201bc0370f8a06b40dd8325022201dc06640e5804e004426487c505ee048404a80e500a5048617b802700220f8c0fc81fd0992001c3e2858507960ba401b80530ed2034a072c6731591034e12e856700c226d406d8ad080c3048c1fe85d31591014e0d681bb064a129a01bc673159100461f187c50792004404a81bb0ce62b22013c4c9000e038c13c87c5056a07a410c81c3142a034c0528027012a043402981ef00c226644cb83ff023e0394052832509be089c08a87090a66022c3868673006d039604a8137056a2b442a081a303a2043c171823b0902299c32681010aea06ec0848673030101863e284c9056a09e40f48095021a001c02981ef0386285410c80e315a215040908406804f034c0528279056a070c50a821903d204dc10184c90f8a018412e810d0c2618341ff80e5142a04dc05283ff0c2a335468684830f4635346f584c91c660854711820104f20ad41fc83f5075e0d743518ec5198205141be8d1709620e0c35286090422156c0c38391057a18ec71d8ad1039e0b242578027038d073e30a83f50d46343469183210b3e37841bc821b1de103960a082e90a4e12a42e98ac880c3034c0528279056a070c50a821903d204dc00383c5079219ac17480610c2618343b583ff0c2a149c08c80030d620b245684061814a09e415a81c309a213640f484c90f8a03942ab813b00c200ea072c0a504f20ad40e18a15043207a409b84c90f8a039426484df044e0cfc0b8861481cb0b8c53381cf133205c41ff8313065a047c07241cf814a09e415a81c309a2136450a81e9026e086426487c5039e029413c82b503d213243e280610075073e09d827d037602bc33980c502c614242ef8109075a11fa0c0c31d08fe0eb43f74121812a04dc1f4823b09021934080857513ca0bf4084841e80a71f1426482b504f207a404a810d014a070c1d8812107fe047c02984af004e071c1648ad082430ec43e284c9056a09e40f48137012a070c50a82190c2a089c09084af004e16240e3412187621f1404a8279056a070c2648ad105c60b2417081c7095a009a029c99902e20c4c02981b8821b02940d683250dae137c11381150a66022c339816306121c3438440e580a6043a030c0e300c20a3c17e81bb12aa02bc33980c50d76058c1df86c081a709e415a81c3142a08640f4813709921f1417b856701a6025407281ad044e2b4406d861481cb159c56885cd0425034e13c82b503d204dc10c82f70ace04bc0e184d109b2285400387c501ca097406986130ed204840e7813b050609e43e282b50c2a0434431803903020a020e7c14105d2149c25485d31591034e12e812f099206b4069832503b2137c08a82830a6604ec05780c5079612a419f81ce81cb0bdc2b387c501c9089e1928b5d09be045429981e5815e077a01dc03b0b01048606d8ad0821b09e44f28ad108d20b2423b40fd932e1482072cad1014f1734109400795ae1f1407283e3061615f412e8007029209ec30686d7014e029428380010225029e3e280e507c60c2c173857d04ba09ec19283bb07c20b9400382b505ee007c2bd8481044e029c0908ad081cb001c56b8279056a080c4bb8219105e070c50a81e9026e1f142ba8ad111e623dc164845101fa02941ff842d0c2a27cc07240fd85ee15ec34240e5829202543098119000600ac35885a504ba032413d40378612058a003c7c504f215e43d18ad7000e2d0c4cc8d4d1c6634e410a8e231a1a052424180950c2600dc0fe81f907c61614358830b050a097427682e90a4e3bc40a2837d0962345c30486a50ab608cc108839101ca07842ce40e5842a388c13186011d2a13247198deb057a18ec71d8e4d0312035a01bc2b504f215e42c387c502921834309809515ae001c5a184c91d8a00dc13c82b5040637ac3e281490c26343424187a31a9a38cc69c82151c460fe41ae8ef1028a0df42588d170706182435282110ab60e4415e863b1c76086c3018df31bae377a01bc30b079200dc33440d78c82155201bc6dd0219001e15a82790af202942c384c90f4635347198d39042a388c3e28d0d0292120c04a86130c1a0ffc74a82ad056a09e42bc80a50b0e1f140a4860d012a184c26483e303d2080c0e18137142a1364268800707860ba401b8003038e0b24568403787fe18540f2811907fa152c08486dd0a4e279417789b701ae299c535885710c6039407e803712910ab618583c9070a0ba4173825d04f6149c064814506fa12c468b86090d4a156c1198211072204341f085230a4a169415782ad10da215427580770b050abe77881fb0c0208dc75284c91c66085471182791bd60af431d8e3b1c9a)))) (q (q (q (ReplayFast.packedGroup 6 0x57c33983aa808b000c2208007087210f402882b504f210fc56b8677090e211c21981fb03fe2b5c2818ad103f207f40f084d90afe1ac41098269008a027410f83e9013e120407980ee80ab38046f583b480a325243418ac8802f26642d54007856a09e400b8a9f043207a409b81c3142a33541008003045e3374302842f1bae11041018deb1d8a2b5c77885671a9a002c236836903ee056411b8ea51caa085471180071096215c7008575070623cc1088e3309620e4430485950c7638ec726852d03420e8c1ab8ebd1d5a3a5427e401799aa0804001822f19ba18146eb8279056a080c0f484c9038608646f58137142a13642688e95002e1e946a68ad1001611b41b481f71d8a3bc411b8ea5085e395421e84391c460ad416481dd1a1a12c468b8609091e165410880551bfe3804251833d109a27cc02884b480ab18ec1ce8e271a4617f2029c3931c9a146c296868e802f285426c84d1099233541008003045e3374302842f087a10e42208ad102b23bc456b8e95001611b41b48e55042a388c0ee8d0d000e12c468b884b10ae0dcc7008575070623cc1088d231c660e44695851b089e0a1c347400783ce2b22001cad100060f8c0fd800715ae005c2918525153e13240498dd71de21e946a687a10f8a0ad42a0805506222664244806704ba085c75280931bd613247628279056a2854011805310a2190425281b91c02395408f8077012a0eec046808f07c2001401381e500c101de1f181f903fa34342418e95046e0854711800b0b0a0f2c2f28ac905d217540c68e330a160542033c0a303c21a44256806700ee0f82051c4891332150426482790a8a12dc42381b90166060c326802b05ea184c1228787029101de1ba82fe80cf09e42ce4061815606ea02ac223044a13d40dc85aa80a326644f240499d8a388c50a88510c82380472a86030ca9000e0038ad7002e2a7c3d082790f8a0ad40f481c5026e03f456882c9034600dc00185d5159100ee19384ad07dd00de10b84c9012a06b4192822707ba001430a8117133202340dc85aa8007150410b8093006e184c30683ff0226169441589e507fa000c2a981c70b0a02b40c14037899206b419284df07ba11ac264803f006a010c19f82fd096a24a412680010b15005e0038a9f15ae132413c801703fa07e41f186b1079a0b9c1f0808d006d005e0038ad715a2127c1348173000e2a7c13c82b5038607a43d08ad7042e04dc07e8093038a37ac2648ef10f4a35347628a9315321f1424f8541042609a44cc84ad049a08ec01a84810692005c04a81010762052432680e313ca107c11c81be802f09e415a81c3095a1324126803500ce12044cc82c903d204dc0e286b10792000c00b803b0c26183423d82f4807709e415a82c90ade07140f481370c2a34346eb82151c460524071803b09063a5411b8ea51262107c72a842d028a38cc12a403b8092057c01d85c7020a0c240df867302c501263368673159100de5688037034607840dc84b6802308247628294800f00441f18007013609e456b804905d20b9417383e100a2078426c80610afe097426487c515a2150405682410b3a095c27882230b9a089413d81490372032430682fb02e20632028c01100920b9c1f083e304f20ad40a7805104ba0f240468ad115ae13240d181b909722d0c1b840518022012417383e10246001c05583e315ae01441fe82b50a8a0ba4264809b00ee0eec02a860d0cb20ffc29389b502321b5c0af81130b8e208c18489e502c62174029832903cd015613c82b5029e13243e2830d0b5e015203bc011000e02ac1f1809b0f8a0f2404a82e30dae2b4456b8541080e015c2e6406184f200dc1e4405595a215040d180ad048613c41128285037212fa029c423168612e2028c279056a0734568404980220f8c56b81fb000e010c13c83cd07960504292852300920784348805106ea1182028c03707c101263e281ad064a01dc0558279056a009c0a7403795a21504022402784ba0c342648ad10a82068c0138ad10a8202b42d7808d048606e427884f5097d009e1f0800503ca12ac06a8327065a06e41f480b30489004656b8279056a07a41018deb0992001c02182151c46080466a87c50022025477880270f463534660814506fa137c051846d035a343418384b101c618240c384f304660af410880c515a2348c719854106420e4420382311a6e167c6f08379093a0cd471d8651033a068401b40278022025400380430f8a0bdc2b3802704ba029c56840379d8a0bca013c4c90a39004613c82b50386285410c81e9026e080c6f580070156026c10a8e230402335477880110f463534660814506fa11b468684b10c1200dc309860d0cb20ff41ff842d13ca061c30a8e3310ae218c42684f31a4614144a48e0104660af419085651d8a084431d859f072238ec013403784f20ad40f482190992001c021809b0156080c0e18a150022075c028805502b606440d2814d0a82065407b81af03aa137c3d187c5021a0c1c1e4866b04d2101c07183f502ba043c11d80c507ce1204082842101dd009e6f083790435004609b80430f8a0bdc07e801104ba009c309860d07fa044c1ff816c804f132405140118ace029c568400795ae009c00380e3018a07f40fc83e30022097402980a5006e02543068769028216141748060806f029412e83e303f2) (ReplayFast.packedGroup 6 0xdfc15282c901ed028e20980448097034408c80c0804f15041c380030f8a0b4c154821f080e0c4401382350071009e4cc8541070e1f1415a8acb09020934059823d012a0ecc0a4864d036e090c09b878705e9008e00f8e33042a388c72a8dd700061f145098a1110ce21744a2894d152625547788d0d0906098402480230ba62b22011c387142a19844338541056a0b4c154821f007208b40118407050211d45658433037208f404a83bb004d012600583691d2a21b46f588511c023b142c98d2303ee01a41c18609042201543184037870e06b42128095084608f40dc401f905e007c0248037115a23cc45485d90ae900de00f89770006028c0258cd50016343424183691de208dc74a8acb04c637ac76282011caa375c7528cc1028a12c468b8373006e087c0ab81671a9a377c11982bd0a92348c231809c806f007c66a800b1a1a120c1b48dd70092051425883731a2e330477882371d2a2b2c1318deb1d8a080441789770a820e1c7118e551d4a1f14188850f133200dc6918089128a1eb46a68609091e084404e863f189d028e3a580fc8113266442185a50bb2032406140499596132400f882f1d4a000c15a8a15045a105c33083050372047c11b804911e622a42ec851f13c627cc070404990ba3bc474a81fd12ee000c4a287ad1a9a012c3078d0d090621b46f58d230092051201bc451041e23dc31a401f905e000c3e282b5003e23cc4548acb006e13244548977000628542118661037209a402584c90846285433081b90976121c19683e9056a08b4044858f0baa2b2201bc575026e011416982a9043e017c01b814e808b04042c7401f9596098c417897700061f14084801f0ba2130401584330b56210c2c78036803f04245658d0d06ce120c1b48e9504c637ac762882f12ee15041c38e231caa375c00187c5056a04344238327065a0d444a2887907de0fa401d824d008a03fc54c8531133207c405983e303fa090c691860f00d20dcc00f85930c12123c2ca82110146175456440a38e9607e408f89770a9e33546868ef1046e13241008ea50f8a163c05e800104ee33040a281411a2e09ac69584cb0145007e05982b503e20e1c16982a9003e0f7c0a7810505d904360848acb04c620bc4bb8541070e000c3e282b5086616ac261803704421d2c3a684070b4a148c292854f10f204342648541070e000403e834f006a0dec12682a501660b24121804f04cd04362c785d5159100de2448541070e0ad416982a9043e007c16484070902093405981b705da04dc0f08036821325dc001804b12ee21744a283871596132425d848708460cb41f48a150cc206e402282b5045a07f468684831de208dc74a82631bd63a9430780890b26348c0a2804990a238041b383691c46375c2588d1706e60e0c10886091a5601542ad8048811302cc50a838700061f1416982a9003e022401182ed020b02541dd80268203175456440fd8e9a16941e740f988ca035a024cddf1be60122061c0c305e903be2fc809e80070ad413c8ad1039a000c0778ac90baa0ae42c740ef8006313c66a838b19ba133c3cf8d4d07e613343048dd7091e2b5c6918ad10f3a1d343a5822104f20ad471182110a820e1c10a84071a1a148c29280ef01f2266456487e70fca1a0c2e985d50b1e20ac56582c901ee040426485650652108c4158279159217543418999085e03f441585a5080a141c43c895d12aa107c00089e9069e222407941019c6601cc1c88deb0b2a18ec71d8ad7070e148c29280731bd613242b28329084610bc66a838b19ba133c68b8d2b1bae3bc42d2887904ca183c2ad8ddf1be6180c762821a81fb0ad456485d510da218426d814f080a107c2b140ef80062b5c1c3822115a2150420385250a46375c3cf8d4d1de2313c66a838b19ba133c13c82b51caa2b2c16480ef00061d2c3a685a50f3a25dc4a285070baa2b22077c0731bd60144700856f109a02b407b82431332093c1a6851880e70c8c16484c90a82136c101807301de0d82028ce95042a0e2c7118e331d8a014207bce010ade128c428859d13e6158a054ce33046e343474a8e230a560c846ef80a70d4e38ec19a83d9015103ce08485d681df157c0ba405590a221b402a409f9a4634ac04f848a81cb377c05340199bae37cc353860300320c82028c00b08da0da40fb838304220e4428d8ad1099a07343048ea50b2a08dc02840e38bf2139206dc5f904550276695809c8147388c6eb83250dba0f74251860f0c7615ac05140d38d2214d4291825e819b0ba40be85270379031626d867e813b0c8404e40ab807e14ca054c52d041a13f4138409d9c4614ac6ef80a70d4e0272053c4910939028e6ef8df30c06027204fcd0d06410276711865480ef377c29684910a75019e23e82b280072b2c0018ac90cfa17540aa82b9027e044a030c0af015600f2003c03f008603aa001c003070e2b5a001c003085e001a028c3a30c7613fa022cad704d2093424f4007800610fc61c8e55000e011454f87a51a9a132456b86811bae33540058201045e3374302846d06d207dc0498deb1de23b140fe8e2315a2348c25886091a1a123c2ca8d17042234ac5648c4f0942174c0cc860f064214ac2cf8ddf06f212740cb4045800610fc5958439000e0f8c0fc81fd08821f1456b8051015201142af857f0d620f1c04a80ab037e)) (q (ReplayFast.packedGroup 6 0xc84077848f0b2a009c412884d1056141470081130ad60d6409f8ddf0722388c0538022804f313c68683290aca005c26487c5004e1d2c06480cb05ea184c0608306804f080431f8321071633743028d171a5638cc6f58dd70226169415c88791c460994108860f072215ac6ef80e51be638ec10d86a705ba353419780df1871008e6f986068003001456b856506522b2c2198a150026029400180230a0e00043a6860d08962b22000c013014a000c0028ad115ae2b2c15184870aca0ca42198a1504c620bc4bb80230a0e005c264842f071a1f1438481130b4a02f43858001057201f443c854115920a5c1a78035004e038444483e912ba1b744f9850f02c226e2011c32915ae159400b80cb0b5a18540704013802617545644013800a004c5688ad7072a24ec4a0893106a2250c54f87c5085e008c2c780dd10560ae40008ac91596009e264826308360d3c2118349084e21e402180350a7a094c12680ad07f2013c046851680472a7c0028ad7072a10bc2a0893b128224c41a880030f8a0b4c154821f007203ec14084490a461494011401395a22b5c00280030f8a05fc2e6856905520e542a083291592004c1ea855d00ea10bc291844900472b2c21982830d2100160028ad6803f02bc33780bf06be0bc2002c0030f8a001400f8a9f0ace12cc17c80a50e9604f4166401f803e25f4564401f800a007c0118cd5014a25647628ef11bd6018430c8e551bae3a943e282b515a2150474a8a6d057208dc2c78027108e212c700802d10ae21744ac80610f8a1eb41c3815909a62284044402d9a9a00dc03f811f02aa0114208866f1c660b2c01e8c4f0806010c1c5838319ba133c22e84b10c1216541ac81771be6377c0ab838706221dbc1268325084a040c0164045814a058c184870d0e1100de09f85a4804f25644a6813f0279008e15c80230b1e1754564402392b22b4430c80030f8a0b4c01c82a9043e0a0423a80eb0136008c3e2800305a62b4410f82a9050211d4313802702aa19bc564402788aa1692011c94d08aa04f200fc4db064619fa002cad10f8a001454f80030ace0be43a6874b0b4a12cc05281f507fe163c2a0838716860744291825d1a9a3bc42ab82b5159633040a280271152039c293801f12fa2b2200fce551d2a388c6eb8d0d06ce3354241836903ee12c4304848f0422085471983910a36348c68b8d2b099208042a08387129211040118b1d189e18fc0548deb09b60c8c1b581f1003e0f82011ce551bae0e1c1648073094637ac6278050803f17fc2054005800a174c5644005800a25f456440059c46085400f8e33000a008c1108ef115961ea46a68cd51a1a120c0a284b10c12395474a8dd700160da40fb848f04220e4428d8045004e3a9411b83a31a46345c6958201198215041c3840704ba02942c7882b01ba00dc2b0855b1bbe1244237859f064218fc62740458992375c50a805501f1009e3a6874b0f4e192456440238046174c56440239d2a002c00f8e33042a388c72a8dd70046087c6a68d0d1d8a3bc4241836903ee05140ab84b102ce03942478e3b0422072a011c0230006001474a800b003e38cc2a08215070e388c72a8dd7056a2b2c6608145098a11741b48ef1080e0c442918525133212c41b980270f5a3b141318d4d1bd61824247859504220e4428d845b0a5a393471d863b1c0214541bf884d054a0b2407b402795961f1417c83f70592009c4be8ac8804f266456584c90a820e1c3e2803909020934059823d012a02341d981ad0292193419283dd0582012a011c0050016007c7198541042a0e1c7118e551bae3a9415a8a1510ce2144436885d045a19841588ec51c0237ac2438e95046e2b2c21981f907c607f419681b90c1e0fa405983eb1de209a46868483028a345c0a88d4d05521eb401c8949050208f422081c9011a0eec0328460800b00142e98ac8800b00144be8ac8800b009c00f8023000a088468683670a820e1c20385250a463a543a6874b0b4a3bc469180dd1c6608547118e551bae000c15a8acb0992011419286dd0eca158466083dd06da13140a1806906e601242c98ec504c618246f5848f0b2a08441c8851b08b614b47268e3b0c7637fc7008881109a030a024c4c9133215041c387c502fe252415480390882120412680b3036e08f409b819f011a0ecc1dd84a9022e160c1bb834701561a4c56440458a820e1c110840704ba00dc415858f0baa2b2201bc99900061f1401b80970c26012c135403793320ff44da80e70089009e00f8023000a34343a6874b0b4a3bc46918e33042a388c72a8dd7056a120c565822d03fa183c0248cc106ce120c1b4886d1bd621447008ec510ce28445098e95042a39546eb894912ba2554130806906e60e0c10883910a36116c2968e4d1c7601542278d2b1a2e04c462740058a820e1c00187c5056a0b4c3dd80270552087c11689291266285420380390cc207ac14080370dba11d45658ac903fa10cc21381b9023208f4002808d022d008e01185d31591008e011897d1591008e01180270e9a1d2c2d2838701ba266411080a30a82101c29285231de225142c98ec51596098c6f580c31056163c2ea8ac88187375c68683671a4614141b681f71d2a266400f8e330a8208547118e55056a3304262814300d21824247859504220e4428d845b0a5a393471d863b0a2a) (ReplayFast.packedGroup 6 0x343425886090b2a3a547198cd5030e002c0248ddf0a5a15242e585f280af37cc301805680d72b2c1318ad6806b00d40124065806a009202bce3306b2125403b8e3b0a5a0e5c04040478c3a167a011cef11c4608540118064806f2b5c1178cd519ba011c22e8acb040233040c385f90b6210a41b48d4d0c12063c6eb848f00fa37ac2ca84c9158e1f14719821500ae144c77880231d8a1a0401b8ddf0a920e4474a80890c4e186453680071a463434024832103121a9c06b806b06ca285472a8329128224ec00b8501001a2b242ee82e90d3d022610a8e33187208bc66e804708ba08040c385f90b6210a41b48609031e123c6f585950046377c2a483911be613243408ec51de22b1c711803d1c76086c3448ac9189e12841244057842a38cc1178cd519ba011c22e8acb040233040c385f90b6210a41b48d4d0c12063c6eb848f00ae388c10883911d2a01f46f5800b007a38ec72681891bbe348c11b84c91de2343419086a7026a067427e83a5011239542b2868e811334346918ad11c463a5410a8c3919aa37ac5638e33041a3a64757849303360f445648c4f09420a740a985e7003a1664251405795a2150456389590f8a186405a8acb000e0fec1c384c9027e015c17b85cd0e9a101c2d283bd07720d2419482cf1591015e050805680473434011407d95ae098c56540779c660f640358e3a80eb38cc1c8821480e70614198406b892a14bc24c406998ca1acc6314065846600f410882748093348c6f58e3300160c846ef86a71be6126471d83d8805b2b2c1008cc100c9006e66a8deb0092179c00d8deb0bce00b402586a280a330ec563805b0c06014414e4065801618fc62740618d26184c06a405b9bc237cc1804053959600fc32140518096006c093401d9a720a3469b401b803a006c2b7404f810a021c300404b812e0264300403d9bae0392012cad7004a013a019ce951c66085471d8052804b0ad40128ac915a2174c2ea8cd500ce00cc1128ac700963bc412683db1caa2b2c711822f004a2b446868143043e353466a8cdd008e09b425881671bae123c1088e9500ce345c6f58ec5040200f4660404b844a088c0dc85ab159500f611b8ea5030e348c04e40339bd629b411182251d8a08845638dd70372012c4cc8ef109ea09341ed80331caa313c56582010866132416c803d02460c3c0fc843f058900f61fe84d909a20ae461d822f1a1a050c66e80470962059c2ca821f1a9a09b42478a6d046e2b1c66081570bde377c2a48df3007a22540d8800d0dae143201ece951d4a38cc2008177072237fc700851506ba019444081dd093638ec10e803d0931012e2d58aca808f154415040319c4608542cd402d99aa30ec0c3861f0642126c2b68344804b00942e98ac8804b00c415a8ac90baa2d3c66a804b15962b442a084890572163c563803f00aa044c36b81b3045e33741008605099a2b1c56880431a9a1824264803f0a8212246608187001600b4719889500c606e40288ad103721a84059879504860094255804680a302cc3258242805b3bc40278deb1bae377c6f98ac70806123c2ca85490dae06cc56885411d2a11f47528489046e3b1403084c9007e2b442a08e9508fa3a9424482371d8a0a4c26e805b005a08dc42383291caa0b3c0bb8795004a128a016c43303c2078c2ce81b70ade00b4028406180c63bc45688847065206e472a82cf016605dc5498a9904860184700404b95a2012a032ce951d4a05dc28d8dff1c02116c1c082c680c7084c1de84e080c309dc18a4055899229b408f8611063206e405b84330a3a078427740519caa05da027c3230189011e08c8617008d00c601885d31591012e2a0820a806300c456540499876061c563832102d100c65648ad1158e08dc20182b5169e010c6a680310baa2b44563843f056a01241968327070e150401d83ef0a1e07c44cc824d03f207f41f1811f011e16141e5812305d20ff431e818c806338cc74a8541042a0e1c117820119aa3374302845d00ce3a940498deb1d8a2b1c21f8e231bae10a4778820b1a1a12242588d170c12123c108839100620ca425681b91caa07c404781fd07c6183c1e5804b02a100c661d822f04023374302845d1a1a12c43048d170a82082c24484870426148c7788e95042a2b1c264827d007e388c6eb84b70986199426c8031189e05bc72a81990a3608ac347852b00ed012e19d8dfe80932b1c5688e951de2024c61d822f0402335466e860508ba2d3c0218d4d00ce3a94264827d1bd63b1401f82371c46100c6eb82b5096a12dc2618665090e122426c80311caa084c6868523189e12c468b816f0c12066424782111a460272018cac7099209f401f843f071a00c4092842b051e01ac069404588fa1532021c03907bd00c619c8030807b167c031403780ce000201ac067000100b612683370061009e21880d90666114a011c22b0a55007e16e8e2680270ad409b81e88017348c0714005989e04c42bb838b099a03bc1008aca800300141948013014a2b5c00187c5056a2b2c15180010016047c3a6860d049a00c424080cf05f225044988451003e06fa005cd2315ae2b440008d0d159608040098cd5000a10bc19482a30aca313c1c58cdd0c0a345c695800b09060da46eb84b106e610cc56485d3169e128410a8e33142a098c6f58ec5014a3bc40018cc10c7e))) (q (q (ReplayFast.packedGroup 6 0x5140178acb198200144bb8ad71caa2a7c5498ec500ca00ce262845d0962348c5688cd51d4a388c01f82011bd63bc456b82371bae051c0028c4f0c7e17e4077848f04220094193832d07d23a540218d4d1a1a0272012c997099220bc33284230bba16b443880251112003c05d402f95961324002897715ae225401784d508fa0aea017c02f000a22545368acb099225dc56b8ac9001210443508591129615cc3a589970dae254c4ab82e90066159c1f28205136900ce002882f12ee2b5c0328423136a1034438402f95922b44002841115962b5c54f806515260ae444a8a6d099200fc4178977087e00cc36b8997087e2b2c0028ad7153e0194549889514da20bc4bb80350dae265c5498a9f000a225453684c9105e25dc423892d0836108c17488710b5a08a40174035929a21dc4a988c9081a26d2019c1b10b4a04742dc894d10ee107425d8953119219844cc84870a8206ac20683e9136a097c1de840f08c100be4da827f0819009656480f504fe18ac16a400f95921f9420680f313d1001e66a861f053a34dc69c801d0bce1e1c3004005804a001423e8ad6800b003c002802515ae2b44154821f1686121c2448251050211d2002cacb001e2b4456b802516862b242448487006e25f401c8d0d1bd630e41178cc105421334214845d06d22b1c002818f189e1284100821f1de238cc10a83870426375c2478595000e388c1088391005e013c31d8e3b19aa04e46ef8df30c063b1410d402f842a38cc61c822f19820a84266842908ba0da45638acb159200140c7802513322b5c5a1800f006a2b4410f8541070e375c2478489090e00dc4be80390426001c7118211072237ac2ca8c4f1a4612841548d0d00e613241958d2b0f8a3a54778802f036e02cc11e8137033e090c02683b3077615bc326863b1c7639340c48041108e108c03082f4805f009456b848915a2003c10f8acb12fa00e41c38b430426001c711852305520a04144828309923bc412681b9005e183c2b5803d006616342618e5509b20d5434840418992107406b400789921f1430c83b907820ef4003823d0c8900de56b8ad10a82087c1238059073602cc11e826909ee0eca012cad7004a003c1c384d315a100b64388b6d10e90096007856715ad008e0008024801f2b5c00784d508fa0ac456b800f09aa2b2c0228ad1099200dc01f85ef1caa100c23e8cc1098a3bc46a68e330abe155c0118e23042a0e1c16f8d0d02863a5476282630c5e37ac19683e9189e16dc098852309621464304838304220e4428d8dd70b2a18ec71d8e4d0a5a13f416b820d026a180c6f98ddf19aa00b2011cac915ae2b2c00784c909aa011400a847d0c5e211c1674015953e1a02007ccc1098a2b2c00a8d0d0286100c11b8e951d4a08046a68e33001e39547628c4f026212c468b86090046335431f400f80aa37ac56b8ad119821314565801509920e1c01b8d0d028600fc2f7843f080601040248e2304023bc46a68e330652003c62781310962345c3048d231a563b1432082eb09861364243813b01b2112434881dd0a46156c02984f9007a08cc085811b1c7608446318c3b072e086c66a829d00b5015656b826315950126263827c80832b5c00a82371d2a3a9466084c5159608046a68e330aca39542018d0d02863b1462781310962345c304802319aa18fa01dc51506fe0d0200acac915962b5c01b8a6d007e13242f7806b010200d44be807d15322a4c568801505d200ec00a8077159225f442388c91186253201dc42308660adc1a484d9001a10ec222893d118201bc0e0886f025a222c442840f111210dc2f687e505c609ac20a822109d10056568803715962b24264806b15ae020401a80771bae3b144be8e551bd600fc2018a6d046e3a547528cc1098a3bc46a68015108e108c00b8527189e04c426686090b2a123c031866502ae177402e8ddf1c02015a00ac03715962b24264806b15ae020401a897d007e29b40e0808915ae02045688541064e0cb41f480151332082a00acac900d625f456b8081006a070401b807d0572005401d874b0e9a1e743d3817901721a34168824b02ca194c31982ab008100ee53685271982131401b8acb15a234340a1832715ae0cb41f4854100fa2a4c564806b010200d46eb897d007e100c6a6803b0cc20154627813109621824247808d1bd633042628143026212c430485951596132474a82011de22b5c13c8cd5047e18fc251804906b201d40c480d6811b02ec288824b0b4221fc0b28161076e18da044c423002e21bc293882500ba140203ec037159601dc1cf8ac900d601dc4be8133159600dc01f84c90102211c21984d91de2375c26180170bde29b403e8acb1c86391420484010522074a03bcacb006e05ac53680810652005c293806b0992108c56b8c4f086a00d401f8ac912fa375c137834b0bba1a8c02e8e0100d637ac6a68cc1098a04c422e8d0d096218242ca8403091e0d6468b80811596132474a82011de22b5c7198cd50d4a18fc2ad8ddf00ea37cc301807703121a3c0ce85f10bce167c691832080bb2b2c01f888b051602ec08c81f904f20454187822100b902060358acb15923bc456b85130aca2d0c2af8557059e211c0f98acb006e00fc2648dd70bde1344200807d9caa3b142018d4d198213140a2845d096218242478acb040237ac6a684c508ba) (ReplayFast.packedGroup 6 0x12c04183291caa146c5648c4f09420194024805d0a5a00a4003847d1d4a169c03f4007959e2b340028ad30ace08dc74a8d4f187208bc686814319820a8413684b10c12348c22b8acb00b612141198deb057a335402580830652395428d8ac71592128462780650092017429680290bee211c10a82011c6601847118dd70082001c00f803100ae01d475c803f00f200440634083959e2b340028ad30ace2b4466a8d0d187233041508d2308ae353c565805b090a08bc0a1826d096218241198deb057a012c10a82371d2a2b1c10084c91c660e247528083090e12240f68ac9189e395425080650a3601241d1805d0a5a169c03f408395962b3c566800515a6159c2d5407f98720a8422b805b090a17dc56384a11caa08dc74a8dd7000e01fc71b84bd08e23ae401f80790022031a030cad1043e256418d85c91591007601e80610039020601a846c80e3036c295404b9c66085402582c300e101661e9805500b101be30688ad05b501966918acb1982080414e404b9bd601bc6eb8472809337ac2fb8064803f3a545638ac90942313c6a78c39004e12f471b8049003d011e1f880411c02012c02340419bd60102039c0570c1601dc039829f00223ae474a847080cb375c032407f9bae005a035c21500d501f629681a10746008c14f807b8b4e01dc0104035845e00d456640799d7a04aa03bcebd0a7101d674c83d680473b1401140739d8a0d4a038c359072101be1c7839080db0d641c9406b871e0e4a032c2dd0931005e16e8e28802b005466a81990606005c5664033831e00ca031c60904da00ca00bc22b092e005a01ccdeb053a156401c4015802a2b3202dcacd19aa016a030c5990ab50176719821508c9014666a8acd158e2b24250805080b7080426540319c6600c202cc215062d015e1e9868680ab08541b74053959225e422640519872313c0218330809b2b4c29481da809333541b140458ae2197a012c1430049010e61c84e3158d00766f586090b2a00f431d855b003a128a020c05b1c4d00e66eb8152801f003c01c8ad0806b00d4150403f9d7a0a9a01ccad3043e11e201bc4fb10fe12aa01ac4970369005609884970029009e74c80268067375c247402f83260e92014c4fd0749009e27e8eae804b10a41b440239de20ea2010cef100e1006e4cc82f4802f0afc150832a802b05ec302400f802a003c2b28ad6801f2b5c00d8487002a12241c6802700422b2c264803f0cca00144178015002e008c5648981084621c4207886f001e1d2c0128a6b0f8e00da010c3290029006e00a82eb159500664c08876802f0ca41a1401595ae00541318aca802b001456b8acb003200cc2b38d4d08fa00d42ab855f0992005426a802f1c4600fc2f78cc1098a08044bb8deb1de2375c0a38e551592313c004813108ba11640108017000a2b2456584c915ae006400a847d006a00841c38c4f09aa00bc1008cc11caa1d2c36b8ad11c462b5c23e80291a9a1314098845d19aa18fc2fc85b10c12375c00580e5028e123c1088deb1bbe348c68683210d4e389c71e83990ca214b41ad853f09923bc4762845f064e0cb41f484071d2a097427e82d7041a0c7c00d87c5074d005e2838cd5023a175431f8ec508be17e41938ad11a4612c4005809f07d206a429f8ddf01ca123c2ca806d1a1a37cc2a48e950cae005c00d8e27063e38f4328820d033a0e642334035908e18ba019c21715ad006600c8ea5005e388c56584c9007e17bc66084c5040200144bb8deb1de22b5c11b8dd7028e39545648c4f001204c422e84b1006a00cc2af85570ace3534304848f042200e46eb8147098a04c422e84b11a9a182424782111a46080472a8005108a210c2d2858f1d8a150c74a8cd50c7e002c6ef80e51be60a6c0288e2680731164010850719aa175431f8ec50016377c0728df3002e389c74a829a806700d466084c5189e04c422e84b11592348c56880191d4a00bc7118acb09920804002882f12ee37ac7788ad7046e375c0a38e5500ca3b140078459083a141c25b8cd5023a3a54193863f07d217e40778043091e35341088032802f313c098863f00162b2469180510c06151c020400f9592132401f8005105e25dc42388450b4a003c27086650846005c28385370c5a29ac17485dd10e21064323403599821314627813108ba12c46918ad100323a940178e231596132401f8201000a20bc4bb8deb1de22b5c11b8dd7028e395454f8a931d8a0194007841d096e3354193832d0c7e0fa474a85f901de010c2478d4d042200ce686809c801f2b24264882f12ee211c2d286650846005c31688710a222224442800e80333304262814508ba2b2c1008cd5189e18fc2fc85b10e9600145648009006a265c0178e231bd63bc456b82371bae051c69180ef091e0844019855f0aae2d0c2b38d4d07ca13cc0728dd71bbe37cc660863f1d4a388c56584c9007e17bc1008e551d8a006442380211d2a0a6c71380510082180a00ccec51d4a2b2c26484b91d2a285414d85ad1c4e343400c40338e9600145688035028a1b5c4cb808300fe01ec017843f159600fc660882f12ee2b5c72a80651d8a00cc53587c707ee00dc4238021083a21dc083844300f226e417489f3007101064ae8519025a178a01cc28b08c100de4cb8acb099200fc41784e10cca108c17485dd10e226d44458468806b)) (q (ReplayFast.packedGroup 5 0x98c566401983120e8c18b85a7004601dc0108013818e01140a5400f9c460fc402c400d959a003c56b4007800e159c56b400795ae2b2c00382631599001e5688c39045e3434012814319820a842588acf1596006c566820119aa061c07780330072004c25682a908862b1c0188a130652395442384c908fa3a944cc8005105e37ac11b8e95001a388c5648c4f094204e401e82bd000e00ac1b18d4f00020064691832f1a6e34e4282860f006e168c07483dd14d6165a015cdeb00b9001e6f58c3905422b3c1178d0d028612c40c380ef158e2b242508c4f02720af40068e23007a0094019847d1d4a001441780870116013c2e9820700da375c69180190a3611cc22383a307e2257402a861d0a5a0cbc003401b8072004c1948e55108e30e41178d0d0286330415084b1159611f4752800512ee20bc6f582371d2a00347118acf158e21bc56682010002353c03186091592313c2bb84a100e2335401e82bd06c601042fb804a80273a5411b80391596330456384c908462b3c4cc847d00762b3466a802b055200144bb882f1592004c6f58c3919820a845678acb159a08041178d0d028612c466a818701de2b1c56484a1189e04e415e800d1c4600f426b8e95046e00e42648423133211f401d802b004a00cc2c684d9025e00144bb882f0a9629e4691805f0002151c016801b0dae16b433880e910fe21f40788a6b0741006e154803908fa3a942448487043e00144178deb046e3a540068e23159e1aac6eb801b08e601346a7806b003e395401f405f9bd630e466082a115962b34100822f1a1a050c2588cd5030e03bc5638ac90942313c09c82bd001a388c01e8025006600e423e8ea50912121c11b8e951a9e07b414e8e5500b9004e30d89df13d227cc1fe867104b2048c30980130316035202ec0410bee012e02a806b00f900ae100847d1d4a0034711804f1bd630e4150822f1a1a050c258818701de00144bb882f0056375c2ca863b158e01a401280331592313c2f08139125e11cc72a806b07e200fe02a807c80370014563806f04e618a400d403b958e00c45664039843e017a006c00d0ace2b5a006cad7159600340498acc801b2b1c567861912b22b2456584c9000a225412d8423007229b425b84b5001a26640664039800a20bc2e9848d005900c614987c501d900a66918ad11a1a30e45638ac9189e128401c401f87e200ec020401d8c120072002c00515ad00462648422800f179c039400595962b34567800515a6159c0498acf159a00146a78c39045e34340a18cc1054209b425886091a46115c5658ad30ace016c242823319aa08dc74a8ac7040238cc6f582bd042a) (ReplayFast.packedGroup 4 0x567800d15ae2b4411b801b1bd62b1c0028977000201142b28dd70ace353461c8cd5010200d468684b10c1216545648acb159a0804021800b08e6018c0d38e230942313c00a801d00d6157c2ab8d2300a2007c02a8e550a5a0684660802900ae00bc0118013004201dc74a802680032b5c0038ad3158e0014000806f0c5a2b22000cd4d19aa020401a8d0d0962182400d8deb15962b341008cc1030e01c415e8063000a000444a8e23007a0062000cd4d1872335404080351a1a12c4304801b1bd62b2c56682011982061c03882bd158e2b242508c4f00ca012403185f700d600145698009000608dc74a84c9105e1a040008ea5002e335404080351a1a12c4304801b1bd62b2c5668201030e01c415e806300d6348c02d82371d2a00144bb8ac7142a0044320884706a202c44ae8dd71c46011c014800e802f1aac6eb813f0052388c00b800e8033001444a8e2315a62b3474a8d4d19aa006c6f58c39158e2b2462784a100ca17dc020806b00aa062411b8e95159613240028977105e1a040008ea50746008c009802100ee169c2968e550c8224fc20e400f80aa0f4c0074001958e019c000400f831200641d1840900460d74009800f00f5000e04b808501222b1c0028053000600145638ac912f219c200dcacb15ae)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x404a00800900000405000040000000000081000a020000010040040000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x404a00800900000405000040000000000081000a020000010040040000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x404a00800900000405000040000000000081000a020000010040040000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [30, 42, 52, 77, 85, 87, 100, 107, 154, 172, 174, 182, 204, 207, 219, 229, 231, 234, 242] 0x404a00800900000405000040000000000081000a020000010040040000000 hsat ?_ (by rfl)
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
  · change Q7.OrbitH7.ext p d 86 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j18.mp hpred)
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

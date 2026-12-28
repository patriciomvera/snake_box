import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xb615429813) (leaf 0xb5563234))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x1021e43b839) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1de33c4784f)) (.fork (leaf 0x1021842e851) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xc611421803) (leaf 0x110a1f)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1ca354628c3)) (.fork (leaf 0xc21642b849) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1e23b4728ad)) (.fork (leaf 0x19a2744888d) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1f23646b859)) (.fork (leaf 0xde1ac3384f) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x7e0ec1782b)) (.fork (leaf 0x15229c52889) (leaf 0x154878)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x17a2ec5a83d)) (.fork (leaf 0x3503a05c0b015429014) (leaf 0x11f88e))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1021fc3d86f) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1ea35469855)) (.fork (leaf 0xf21a433829) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x18620c21803)) (.fork (leaf 0x1c22844f891) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1d63346588b)) (.fork (leaf 0xfa1742d855) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1aa25449815) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1c23746689d)) (.fork (leaf 0x1e61ec39853) (leaf 0x114621440))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x17e2dc4f897)) (leaf 0x16e2d459893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 41 [42, 45, 9] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(conC h 7 (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x17a2ec5583b)) (.fork (leaf 0x1aa1d42a853) (leaf 0x11d80a))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1ee3bc738c7)) (.fork (leaf 0xfe1ec3583b) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1e635469893)) (.fork (leaf 0x10a163) (leaf 0x12d82a))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x5)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1ce35c678c7)) (.fork (leaf 0x1b61ec2e85b) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1ee3d479873)) (.fork (leaf 0x11218f) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x1021c434831) (leaf 0x1348b8))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xea1cc2a853)) (.fork (leaf 0x15a2ac5288d) (leaf 0x18c7112ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xee15c29847) (leaf 0xcd593242))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1d632c5586b)) (.fork (leaf 0x19226444809) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1ae34c63897)) (.fork (leaf 0x1d61ec3582b) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xda13425845) (leaf 0x7e0dc0f817)) (.fork (leaf 0x16629c51883) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0x10911b) (leaf 0x1ba3346284d)) (.fork (leaf 0xc217c2781f) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1722844c889) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0xde0c41782b) (leaf 0x1fe37c6d89f)) (.fork (leaf 0xfa1d42a835) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x1da3ac668cb)) (leaf 0x1ea2d459895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 93 [94, 85, 29] (by decide))⟩,⟨(up h 42 [41, 58, 106] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(bitC h 48 0 4 (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 43 [41, 35, 59] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 54] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 4 (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 55] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 90 [89, 74, 122] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1f22e45a8a9)) (.fork (leaf 0xe615c29813) (leaf 0xb956b236))) (.fork (.fork (leaf 0x820c417811) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xfa1ec3983b) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0xbe07c0d817) (leaf 0x1ae354698c3)) (.fork (leaf 0xd619c31823) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x2023fc7e881)) (.fork (leaf 0x1be2fc5089f) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x19e324638c3)) (.fork (leaf 0xc21642a849) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x13e2444788b) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1ba36c698cb)) (.fork (leaf 0x1de1bc3382f) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xba15426845)) (.fork (leaf 0x1d62ec568ab) (leaf 0x185703604)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xee1642b847) (leaf 0x120890))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1de3b4758cb)) (.fork (leaf 0x18622c41803) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1ea3746a855)) (.fork (leaf 0x1d61bc35863) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xda1341680d)) (.fork (leaf 0x1c22844e891) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1d636c6584b)) (.fork (leaf 0xba1542681d) (leaf 0x128820))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1ae2644b893) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x11762726c))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1ea3cc5a8b3)) (leaf 0x1762dc59893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 41 [43, 57, 9] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 47] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 109 [110, 105, 101] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 43 [44, 35, 59] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 117 [118, 119, 101] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0xea1642a815) (leaf 0x11e88c))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1ee39c53867)) (.fork (leaf 0x104a07) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1e636c69893)) (.fork (leaf 0x1ce1dc37867) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xd212423809) (leaf 0x610a212422843084)) (.fork (leaf 0x14227c4e899) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x19e334658c3)) (.fork (leaf 0xf616c2581b) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1a625c49883) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1e61d439863) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x2023e440879)) (.fork (leaf 0x17a2b45288d) (leaf 0x2bf)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1a631c61883)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0xd159b244))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1e23b4758ad)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xe21b42682d) (leaf 0x106e06262))) (.fork (.fork (leaf 0xda14426845) (leaf 0x1422741081d)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1de33c6584f)) (.fork (leaf 0x1be17c2b84f) (leaf 0xeadce252))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1ba2744a88d) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x2023846e8d9)) (.fork (leaf 0xee1cc33837) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xb155b2b4)) (leaf 0x1ea2d452835))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 42 [44, 58, 10] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 45 [37, 61, 13] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(prev h 0 3 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1f22e45b899)) (.fork (leaf 0xe616c2b853) (leaf 0x11b806))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1021e42c839) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1a233c66851)) (.fork (leaf 0x10218428821) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x2023fc7b8df)) (.fork (leaf 0x14227c4b88f) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1ca354668c5)) (.fork (leaf 0x1b21642b849) (leaf 0x124818))) (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x1da3945686d)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1b23544c859)) (.fork (leaf 0xde1ac2782f) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1722d41c835)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x15587a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1822f45a8ad)) (.fork (leaf 0xb215c29817) (leaf 0xc758730c))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1e23a4738c9)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x240280300400420780e018) (leaf 0x1ea3646a895)) (.fork (leaf 0x1d61b435863) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xd613425843) (leaf 0x19222424809)) (.fork (leaf 0x1822844e899) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1b633c6588b)) (.fork (leaf 0xc21742a84d) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x3283505a09c13025442014) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x3b83f0700dd1a83304e05c)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x115623444))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1ee39c5b8a7)) (leaf 0x1e62ec5a8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 41 [43, 45, 57] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 13] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 43 [44, 41, 11] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [15, 14, 12, 32, 48, 80] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(low h 74 [76, 78, 66, 90, 106, 10] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(low h 110 [112, 106, 102, 126, 78, 46] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1762cc5583b)) (.fork (leaf 0x1aa1742c855) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x1de39c63867)) (.fork (leaf 0xf61cc2d83b) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1b635c69853)) (.fork (leaf 0x1ce1bc33863) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x4e01c)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x19231c62889)) (.fork (leaf 0x1b61ec2f85b) (leaf 0x12681c))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x1a224447889) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xee1d439863) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x20238440861)) (.fork (leaf 0x15a2ac4682d) (leaf 0x2b7)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x2023045e8a1)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xcf597242))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x19623445883) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1ee37c6b857)) (.fork (leaf 0xfa1b43584d) (leaf 0x105603262))) (.fork (.fork (leaf 0xba1342580d) (leaf 0x4207c0e81b)) (.fork (leaf 0x16a2b4528a3) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x1a233c4784f)) (.fork (leaf 0xfe17c2d84f) (leaf 0x1298a2))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1ba2844e88d) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xfe1dc39867) (leaf 0x138840))) (.fork (.fork (leaf 0xc214426811) (leaf 0x1ea3cc6a8d3)) (leaf 0x17a2d452895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 42 [44, 46, 106] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(filled h 13 (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 96 [94, 80, 128] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 6] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1f22e45a839)) (.fork (leaf 0xea1742a853) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x1de3a473867)) (.fork (leaf 0xfe1ec3986b) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xe61ac31823) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x2023f470881)) (.fork (leaf 0x13e25c4781f) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1ce35c648c7)) (.fork (leaf 0xf21642a819) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x13e23c4580f) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1be36c6585b)) (.fork (leaf 0x1021c43786d) (leaf 0x10de14426))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xda1ac2684b)) (.fork (leaf 0x1d62ec5588b) (leaf 0x188f0a2ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x1ae1dc2c857) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1da3ac5586b)) (.fork (leaf 0x13224444809) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1b235c698c7)) (.fork (leaf 0x1d61ac3184b) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x7a0d40e815)) (.fork (leaf 0x14e29451883) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1da3346588d)) (.fork (leaf 0xc217c2d857) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1ae27c4b893) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xfa1d439835) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xe214427849) (leaf 0x1ea3946a8c5)) (leaf 0x1e62ec598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 92 [90, 124, 28] (by decide))⟩,⟨(up h 42 [41, 46, 58] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 43 [44, 59, 107] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 102 [101, 118, 70] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1822f45d89d)) (.fork (leaf 0x1aa1d42a845) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1021f43d83d) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1ba35469855)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xb214424809) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x14227c4e821) (leaf 0x14d86a))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1b6334658c3)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1aa2644a893) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1e61dc39863) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x1ba3344e88d)) (leaf 0x1822c456891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1aa324628c3)) (.fork (leaf 0xb215c2a849) (leaf 0x123816))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x15a2744688b) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1c23646b859)) (.fork (leaf 0xe21bc3582f) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x7e0dc17827)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1de33c6384f)) (.fork (leaf 0x10aa13) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x10210418821) (leaf 0x112a23)) (.fork (leaf 0x1ba2744681d) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1da3a4728c5)) (.fork (leaf 0xee19c2b837) (leaf 0x1398c2))) (.fork (.fork (leaf 0xae15429813) (leaf 0xb355f2bc)) (leaf 0x17e2dc59837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 42 [34, 58, 106] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(prev h 0 7 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xe615429813) (leaf 0xb6565234))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1021e434859) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1c2344678cd)) (.fork (leaf 0x1021842c851) (leaf 0x12b826))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1ca334648c5)) (.fork (leaf 0x1b21842c857) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x15a2744680d) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1b235464859)) (.fork (leaf 0xfe1bc3584f) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1d22a452889) (leaf 0x1816fb2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0x3503a05c0b015429044) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1d239c728a9)) (.fork (leaf 0x1021fc3d83f) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1ba3646a8c5)) (.fork (leaf 0xf61bc3686b) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1322240c809)) (.fork (leaf 0x1822844f821) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1d633c658c3)) (.fork (leaf 0xfa1742d84d) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1aa2744c895) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1fa3746a89d)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x114e22442))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x1da394568a5)) (leaf 0x1762d4598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 41 [42, 57, 9] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x17e2ec5983b)) (.fork (leaf 0xea1742c855) (leaf 0xbf57723a))) (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1ee3bc73867)) (.fork (leaf 0xf61cc3585b) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1ce1dc34867) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x7)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x10d1c7)) (.fork (leaf 0x1b617c2d84b) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1ea3cc69873)) (.fork (leaf 0x14224447889) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x110619268))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0xee1cc2b853)) (.fork (leaf 0x17a2b45582d) (leaf 0x2b3)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x17e2ec4f83f)) (.fork (leaf 0x1ae1dc2f857) (leaf 0xce595242))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x11e23445883) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ee35c69857)) (.fork (leaf 0xe21b43584d) (leaf 0x103e00260))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x13e25c0f817)) (.fork (leaf 0x16a2a4528a3) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1da3746684d)) (.fork (leaf 0xfe17c2d857) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1f23dc738b7)) (.fork (leaf 0x17a2844e895) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0xf21dc39837) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xe214426849) (leaf 0x1de3ac678cb)) (leaf 0x1ea2d459835))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 42 [44, 46, 58] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(forced h 2 0 (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(bitC h 34 1 0 (by decide))⟩,⟨(up h 45 [47, 37, 109] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 95 [93, 79, 31] (by decide))⟩,⟨(up h 43 [47, 59, 107] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1f22e45a899)) (.fork (leaf 0xe616c29843) (leaf 0xba56d236))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x1de3a4738c7)) (.fork (leaf 0xfa1ec3583b) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x1ae35469893)) (.fork (leaf 0xe619c31823) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x2023fc70881)) (.fork (leaf 0x17e27c4b88f) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1ce324638c3)) (.fork (leaf 0xf21642a849) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x1de3ac7386f)) (.fork (leaf 0x19e27c4888f) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1be36c698cb)) (.fork (leaf 0x1de1bc2782f) (leaf 0x10d613424))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xde19c27847)) (.fork (leaf 0x1d62b45588b) (leaf 0x1568fc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1fa2f45689d)) (.fork (leaf 0x1ae1642b847) (leaf 0xca58d240))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1da3ac658ab)) (.fork (leaf 0x18624c41803) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1aa3144a855)) (.fork (leaf 0x1d61bc3582b) (leaf 0x1308b0))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1822844e821) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x19a32c6288d)) (.fork (leaf 0xfa1742a81d) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1ae27c4c897) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1c237c6789f)) (.fork (leaf 0xf21d439835) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1ee3cc5b8b3)) (leaf 0x1e62dc598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 41 [45, 33, 57] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 43 [44, 35, 107] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1822f45d8b5)) (.fork (leaf 0x1aa1642a815) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1021f43d875) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1ea3646a8d3)) (.fork (leaf 0x1ce1dc33827) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xb212422809) (leaf 0x640a813024043084)) (.fork (leaf 0x1822844f89d) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1d633c668cb)) (.fork (leaf 0x1b616c2581b) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x13a2644a893) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1e61ec3b873) (leaf 0x13583a))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x2023fc4087f)) (leaf 0x1da2b44682d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xd259d338))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1da3ac728cd)) (.fork (leaf 0x15a2444688b) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1b235c6a899)) (.fork (leaf 0x1da1b42682d) (leaf 0x10760740c))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x7a0d416825)) (.fork (leaf 0x16e2a4538a3) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1be33c6388f)) (.fork (leaf 0xfe17c2781f) (leaf 0x12a824))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1ba2744a81d) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1ee1dc39837) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xae15429843) (leaf 0xb255d2b8)) (leaf 0x1722dc53897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 42 [44, 10, 106] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 106 [105, 108, 122] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(prev h 0 5 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1822e45a8a9)) (.fork (leaf 0x1a616c2b853) (leaf 0xb8569236))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0xfa1ec3986b) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1e234467851)) (.fork (leaf 0xe61ac33863) (leaf 0xf15db256))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x17e2844f88f) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x10e1c5)) (.fork (leaf 0x1b21e42c857) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1e23bc758e7)) (.fork (leaf 0x10e18d) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1be3746d8cb)) (.fork (leaf 0xfe1bc3382f) (leaf 0x10c611266))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1d62b4558a3) (leaf 0x184f022aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1822f45689d)) (.fork (leaf 0xbe1642b817) (leaf 0xc8589310))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1f23a4738a9)) (.fork (leaf 0x12622c41803) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1ba35462855)) (.fork (leaf 0x1d61ec3686b) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xba1340e80d)) (.fork (leaf 0x1422744c821) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1d636c658c3)) (.fork (leaf 0xc21742681d) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x13e2644b893) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x1368bc))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1da3ac568ab)) (leaf 0x1e62d459893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 41 [43, 45, 105] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(bitC h 33 1 0 (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 43 [44, 47, 11] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0xb215422815) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x1ee39c638a7)) (.fork (leaf 0x2f43e83f07c0f61a82d03a) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1e635c69893)) (.fork (leaf 0x1ce19c31847) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xa212423809) (leaf 0x79072)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1d232462889)) (.fork (leaf 0x1b61ec2d853) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1ee3cc59873)) (.fork (leaf 0x16625449883) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1c23746d8cd)) (.fork (leaf 0xf61d439863) (leaf 0x11161b268))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0xf61cc35863)) (.fork (leaf 0x17a2c4568a5) (leaf 0x2bb)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1a631461883)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0x122894))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1e23b4758e5)) (.fork (leaf 0x19623c45883) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xda1ac2682d) (leaf 0x105e04406))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x19e32c6384f)) (.fork (leaf 0xfe17c2b84f) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1ba2f45089d) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x2023846f8dd)) (.fork (leaf 0xfe1dc39837) (leaf 0x11de34270))) (.fork (.fork (leaf 0xe214426811) (leaf 0x1ee3cc6b8d3)) (leaf 0x1ea2f45a895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 42 [44, 34, 10] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 90] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(low h 61 [62, 63, 53, 45, 29, 125] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(filled h 56 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 90 [94, 74, 122] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x17a2ec598ab)) (.fork (leaf 0xea15429845) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1ee3a4738a7)) (.fork (leaf 0xfe1ec3983b) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1b635469853)) (.fork (leaf 0x2c43883906a0cc19031842) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x2023c470881)) (.fork (leaf 0x17e27c4781f) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1ce33c638c3)) (.fork (leaf 0x1b617c2e85b) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1ee3d4798d3)) (.fork (leaf 0x10d18f) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1021c436869) (leaf 0x10e615428))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x1a233c2884f)) (.fork (leaf 0x17a2c4568ab) (leaf 0x1578fe)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1822fc5b89f)) (.fork (leaf 0xee17c2b853) (leaf 0x121812))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1de3ac6586b)) (.fork (leaf 0x19224444809) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1be3646b8c7)) (.fork (leaf 0xf61ac2582b) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x13a2540e815)) (.fork (leaf 0x16629451883) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0x2342682d01e03806c0900a) (leaf 0x1da374688cd)) (.fork (leaf 0xc217c2b84f) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1ea1d439835) (leaf 0x1378be))) (.fork (.fork (leaf 0xc214427811) (leaf 0x1ee39c6b8c7)) (leaf 0x1722d4598a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 93 [94, 89, 85] (by decide))⟩,⟨(up h 42 [41, 34, 58] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(low h 49 [50, 51, 53, 57, 33, 113] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 86 [85, 88, 94] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 43 [41, 47, 59] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 45, 77] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 90 [89, 92, 82] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1021f43683d) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1aa34c62855)) (.fork (leaf 0xe21a433829) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x12620c09803)) (.fork (leaf 0x14227c4c821) (leaf 0x1686c9590))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1d636c668cb)) (.fork (leaf 0xc21742d84d) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1aa2744a893) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1fa3746d89d)) (.fork (leaf 0xf61cc31853) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x17a2d44e895)) (leaf 0x1762dc5a8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1aa334628c3)) (.fork (leaf 0xb215c2a819) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1da3ac668ad)) (.fork (leaf 0x19a2b44688b) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1b235c64859)) (.fork (leaf 0xe21bc3382f) (leaf 0x10960b414))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x620bc1682b)) (.fork (leaf 0x34c2d8570a814e28843026) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1de37c6784f)) (.fork (leaf 0x1021842f851) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xb615429843) (leaf 0xb4561234)) (leaf 0x3d85f0b816e2c853096))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 62 [64, 54, 30] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(low h 83 [84, 81, 87, 91, 67, 19] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 1 2 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1722dc5a899)) (.fork (leaf 0xe615429843) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x1021e43a859) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1021842e821) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x2023f46e8bd)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1ca31461845)) (.fork (leaf 0xc21642b819) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x19a2b44e88d) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1b235c4c859)) (.fork (leaf 0xde1ac3382f) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0xde1ac1782b)) (.fork (leaf 0x1d22a453889) (leaf 0x1548f8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x17a2ec5689d)) (.fork (leaf 0x3502e0580aa14822014) (leaf 0xc658523e))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1d239c728c9)) (.fork (leaf 0x1021fc3d85f) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1aa34c4a855)) (.fork (leaf 0xde1b435863) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x12222408809)) (.fork (leaf 0x14227c48821) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1b633c658c3)) (.fork (leaf 0xba16c2a81d) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x16a2744c895) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1ba3546689d)) (.fork (leaf 0x1e61cc31853) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x1be35c4f897)) (leaf 0x1e62dc5a8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 41 [42, 33, 57] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 98 [97, 114, 34] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x17e2ec598ab)) (.fork (leaf 0x1aa15429815) (leaf 0x11d88a))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1ee3bc738a7)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1b635c698c3)) (.fork (leaf 0x1ce1a433863) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x85)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x38c358670c818e30843046)) (.fork (leaf 0x1b61742d81b) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1ea3cc698b3)) (.fork (leaf 0x12223c46889) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x1021c428831) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0xbe16c2b853)) (.fork (leaf 0x15a2ac5282d) (leaf 0x18ff1862e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xae14c23817) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1922a444809) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1ae34c63857)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0xbe15c0f817)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x19a3144684d)) (.fork (leaf 0xbe16c2b84f) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1f23dc738d7)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1be36c4f85f)) (.fork (leaf 0xf21dc39857) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xc214426849) (leaf 0x1be36c678cb)) (leaf 0x16a2cc4a835))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 93 [95, 89, 85] (by decide))⟩,⟨(up h 42 [41, 10, 106] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 51 [52, 49, 115] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(low h 99 [100, 97, 103, 107, 67, 35] (by decide))⟩,⟨(up h 45 [46, 13, 109] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 121 [122, 105, 89] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 43 [41, 35, 11] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 111 [109, 79, 47] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1722d454839)) (.fork (leaf 0x1a61cc2b853) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x1ee3bc748e7)) (.fork (leaf 0xfa1ec3585b) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xe619c31843) (leaf 0x12c828))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x2023fc78881)) (.fork (leaf 0x1be2844f81f) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1ae324638c3)) (.fork (leaf 0xc21642a819) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1de3ac738cf)) (.fork (leaf 0x19e2444788b) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1ba36c6585b)) (.fork (leaf 0xfe1bc2782f) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xbe15c27847)) (.fork (leaf 0x1762b45582b) (leaf 0x15687c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1fa2f45a89d)) (.fork (leaf 0xb215c23817) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1de3b47586b)) (.fork (leaf 0x14624c41803) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1ba3544a855)) (.fork (leaf 0x1d61ec3786b) (leaf 0x130830))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x14227448821) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1ba334658c5)) (.fork (leaf 0x1ba1742a84d) (leaf 0x1288a0))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1f23d4728b5)) (.fork (leaf 0x16e27c4c897) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1c237c6b89f)) (.fork (leaf 0xf21d439855) (leaf 0x11762744c))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x17e2ec5b8b3)) (leaf 0x1e62ec5b8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 41 [43, 57, 105] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 43 [44, 35, 11] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1aa1d42c855) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x10817b) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1b2354698c5)) (.fork (leaf 0x1ce1bc33847) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xa212422809) (leaf 0x2402803004003004)) (.fork (leaf 0x14227c4e891) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1b633c668cb)) (.fork (leaf 0x1b61ec2d84b) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xf61dc39863) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x2023f44087d)) (.fork (leaf 0x1da2f45688d) (leaf 0x63e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1a632c61883)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x13a2444688b) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1f23646b8d5)) (.fork (leaf 0xfa1b42682d) (leaf 0x107607262))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x14227c1081f)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x19e32c4784f)) (.fork (leaf 0xfe17c2b81f) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1ba2f44e895) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x2023846e8a1)) (.fork (leaf 0xee1cc2b837) (leaf 0x11f637270))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xb1d5c2b6)) (leaf 0x3d05e0b816a2c852094))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 42 [44, 58, 106] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(bitC h 60 0 3 (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 86 [94, 70, 118] (by decide)),(finish h)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 78 [74, 94, 110] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(prev h 0 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1f22e45b839)) (.fork (leaf 0xb615c29813) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x820c417829) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1c234467851)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1be2844f897) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x388350660c818a30842044)) (.fork (leaf 0xf21642b819) (leaf 0x124898))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1be3746d8d3)) (.fork (leaf 0xfe1bc3384f) (leaf 0x1338b6))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1722dc1c837)) (.fork (leaf 0x1762b4558a3) (leaf 0x1558fa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1822f45a89d)) (.fork (leaf 0xee17c2c857) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1f23a4738c9)) (.fork (leaf 0x2022043c861) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x104121) (leaf 0x1ba35462895)) (.fork (leaf 0xf61b43582b) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1c22844e899) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1d633c6588b)) (.fork (leaf 0xc21742a81d) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1ea3cc72875)) (.fork (leaf 0x111195) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x10e1dd)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x13683c))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x17a2ec568ab)) (leaf 0x1e62d4598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 92 [91, 124, 28] (by decide))⟩,⟨(up h 41 [43, 45, 9] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 43 [44, 47, 59] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 1 (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(bitC h 9 1 2 (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(bitC h 45 1 0 (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0xea1642a845) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1de39c53867)) (.fork (leaf 0xf61ac2d83b) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1e635c698c3)) (.fork (leaf 0x1ce1dc33863) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x5d03a)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x1646c1298))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1a232462889)) (.fork (leaf 0x1b617c2d81b) (leaf 0x12689c))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1ee3cc69873)) (.fork (leaf 0x14224446889) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1e61dc3a873) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0xee1cc33863)) (.fork (leaf 0x1da2b45582d) (leaf 0x2b9)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x122814))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x15623c45883) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ee35c4b857)) (.fork (leaf 0xfa1b43582d) (leaf 0x105e04262))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x19e32c6388f)) (.fork (leaf 0xbe16c2781f) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1422744681d) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0xde0bc15827) (leaf 0x1fe37c6789f)) (.fork (leaf 0xfe1dc39857) (leaf 0x1388c0))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x1be36c6b8d3)) (leaf 0x17a2d452835))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 42 [44, 34, 58] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(filled h 28 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 45 [47, 13, 109] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 55] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 90 [94, 82, 26] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x17e2f45d83b)) (.fork (leaf 0xba15429815) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1ee3a4738c7)) (.fork (leaf 0xfe1ec3985b) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1b635469893)) (.fork (leaf 0x2c4388350660c818c21022) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x2023f460881)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1ae33c638c3)) (.fork (leaf 0xbe1742d81b) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1b634c6585b)) (.fork (leaf 0x1021c437851) (leaf 0x10e615266))) (.fork (.fork (leaf 0x19e14427847) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1d62ec5582b) (leaf 0x15787e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1822fc5d89f)) (.fork (leaf 0x1ae1642b817) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1de3ac658ab)) (.fork (leaf 0x15224444809) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1b235c69857)) (.fork (leaf 0x1d61ac3182b) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xba1540e815)) (.fork (leaf 0x15629451883) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1da3346584d)) (.fork (leaf 0xc217c2d84f) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1be36c6b89f)) (.fork (leaf 0xea1cc2a835) (leaf 0x13783e))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1de39c678c7)) (leaf 0x1e62ec59893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 93 [94, 95, 29] (by decide))⟩,⟨(up h 42 [41, 46, 10] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(low h 49 [50, 51, 53, 33, 17, 113] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 45 [46, 47, 13] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 43 [44, 11, 107] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 117 [119, 101, 85] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 107 [108, 105, 43] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x3503a05c0b015422014) (leaf 0xc4581300))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1021f43a86d) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1aa34c62895)) (.fork (leaf 0xe21a433849) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xd216424809) (leaf 0x11620c05803)) (.fork (leaf 0x1822844f899) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1d6334658c3)) (.fork (leaf 0xc21742d855) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x16a2744a893) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1e61dc39853) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x1be33c4f88f)) (leaf 0x1e22c456891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1ca324628c3)) (.fork (leaf 0xf21642b855) (leaf 0x123896))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x19a2744688b) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1f23646b8c9)) (.fork (leaf 0xe21bc3384f) (leaf 0x10960b264))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0xde19c17827)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x19e31c4784f)) (.fork (leaf 0x1021842f859) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1da3a4728a5)) (.fork (leaf 0x1ee1dc33857) (leaf 0x12163b272))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x11a804)) (leaf 0x16e29c4b837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1722dc5a839)) (.fork (leaf 0xb615c29843) (leaf 0xb6d66234))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1021e434839) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1e2344678cd)) (.fork (leaf 0x1021842c821) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1ca354648c5)) (.fork (leaf 0xf21642b849) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1da394668ad)) (.fork (leaf 0x19a2744680d) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1f23646a859)) (.fork (leaf 0xfe1bc3582f) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1622b41882d)) (.fork (leaf 0x1d22e454889) (leaf 0x181efc2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1fa2f45d89d)) (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xc758723e))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x1d239c72869)) (.fork (leaf 0x1021fc3783f) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x14210410811) (leaf 0x1b235462895)) (.fork (leaf 0x1d61bc3686b) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xb613425843) (leaf 0x15222414809)) (.fork (leaf 0x1c22844f821) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1d636c678cb)) (.fork (leaf 0xba16c2681d) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1aa2d44e895) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1fa3746689d)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x11562326a))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1ea3945a8a5)) (leaf 0x1762d459893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 41 [43, 45, 33] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [8, 32, 80] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x17e2ec5583b)) (.fork (leaf 0xba1642a815) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1de39c638a7)) (.fork (leaf 0xf61cc3583b) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1b635c69893)) (.fork (leaf 0x1ce1a433827) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x87)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1101c7)) (.fork (leaf 0xf617c2d81b) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1ea3cc59873)) (.fork (leaf 0x16224447889) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xf61dc3a873) (leaf 0x110619430))) (.fork (.fork (leaf 0xde13c25847) (leaf 0xf61cc2d853)) (.fork (leaf 0x1da2b45588d) (leaf 0x2b5)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0x1ae1dc2b847) (leaf 0xced96242))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x15623445883) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1be35c63857)) (.fork (leaf 0xe21b43582d) (leaf 0x131832))) (.fork (.fork (leaf 0xda1742684b) (leaf 0xee15c1b817)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x1518f2))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e81b) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xbe16c2b81f) (leaf 0x129822))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1ba2844e895) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1be35c6789f)) (.fork (leaf 0xf21dc2b837) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1ba36c6a8d3)) (leaf 0x1722d452895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 93 [95, 85, 29] (by decide))⟩,⟨(up h 42 [44, 46, 10] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(forced h 2 1 (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(bitC h 34 1 1 (by decide))⟩,⟨(up h 45 [47, 61, 13] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 86 [85, 70, 118] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 43 [35, 59, 107] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 54] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 30] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1722d44c839)) (.fork (leaf 0xe616c29813) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x820c416829) (leaf 0x1de3a4738a7)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1b6354698c3)) (.fork (leaf 0xe61ac31843) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xae12423843) (leaf 0x2023fc60881)) (.fork (leaf 0x1be27c4b88f) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1ce33c648c7)) (.fork (leaf 0x1b21642a849) (leaf 0x12589a))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x19e27c4788b) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1be36c6985b)) (.fork (leaf 0x108a0f) (leaf 0x10de14266))) (.fork (.fork (leaf 0xde14427847) (leaf 0xa213c2684b)) (.fork (leaf 0x1d62ec558a3) (leaf 0x1887092ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x17a2b44e83d)) (.fork (leaf 0xee1642b817) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1da3ac6586b)) (.fork (leaf 0x18628c41803) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ea3544a855)) (.fork (leaf 0x1d61ec35863) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xde13c1780f)) (.fork (leaf 0x1c22844e821) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x19a32c6284d)) (.fork (leaf 0xfa1742681d) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x16e27c4b893) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xfa1d439855) (leaf 0x11862926c))) (.fork (.fork (leaf 0xc214427849) (leaf 0x1da394668c5)) (leaf 0x1e62dc59893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 41 [45, 57, 9] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 43 [44, 59, 11] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1822f45d8ad)) (.fork (leaf 0xea1742a815) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1021f43d86d) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1b235469855)) (.fork (leaf 0x1ce19c23827) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xd212422809) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1c22844f89d) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x19e3346588b)) (.fork (leaf 0x1b61ec2d81b) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x16a2644a893) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0x1ba36c6a85d)) (.fork (leaf 0xee1cc31853) (leaf 0x1358ba))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x17a2b44e88d)) (leaf 0x3b05e0b015a2a85208c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x19a324628c3)) (.fork (leaf 0xc21642b855) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1da3ac728ad)) (.fork (leaf 0x19a2444688b) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1b235c6a859)) (.fork (leaf 0xe21bc3584f) (leaf 0x1328b4))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x15a29416825)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1be33c6384f)) (.fork (leaf 0x1be17c2781f) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1ee39c5b877)) (.fork (leaf 0x17a2744681d) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1ea3b4748e5)) (.fork (leaf 0xfe1dc2b837) (leaf 0x139842))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xb2d5e2ba)) (leaf 0x17e2dc598a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 42 [46, 58, 10] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 106 [105, 108, 42] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 45 [61, 13, 109] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(prev h 0 6 (by decide))⟩,(up h 91 [89, 95, 83] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1822e45a899)) (.fork (leaf 0xe615c29843) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x1620c417829) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0xfa1ec3985b) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xd619c31843) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1be2844f88f) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x10f1c5)) (.fork (leaf 0x1b21642b819) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xf60f41d82b) (leaf 0x1e23bc758cf)) (.fork (leaf 0x10f18d) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1be3746d85b)) (.fork (leaf 0xde19c2782f) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x20230440841)) (.fork (leaf 0x1762b45588b) (leaf 0x1857032aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x17a2d45689d)) (.fork (leaf 0x1ae17c2c857) (leaf 0x120810))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1e23a4728c9)) (.fork (leaf 0x14622c41803) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1ea3746a895)) (.fork (leaf 0xde1ac3184b) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x13a2340e80d)) (.fork (leaf 0x1822844e891) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1d636c6588b)) (.fork (leaf 0xfa1742a84d) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x16e2644b893) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x17a2ec5a8b3)) (leaf 0x1762dc598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 41 [43, 33, 57] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 88] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 61] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 43 [44, 47, 107] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 106 [110, 122, 74] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0x1aa1642a845) (leaf 0x11e80c))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1ee39c63867)) (.fork (leaf 0x10317b) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1e636c698c3)) (.fork (leaf 0x1ce19c31827) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xb212423809) (leaf 0x2102202402803004)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1b616c2981b) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1e634c59873)) (.fork (leaf 0x16625c49883) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1c23746d89d)) (.fork (leaf 0x1e61ec3a873) (leaf 0x11161b434))) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0x2023c440871)) (.fork (leaf 0x1da2f4588ad) (leaf 0x2bd)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x19631c61883)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1962ac45883) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1da1b43584d) (leaf 0x106605262))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0xf616c1d81b)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1be33c6584f)) (.fork (leaf 0xbe15c2781f) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1ba2844e81d) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x2023846f8a1)) (.fork (leaf 0xee1cc33857) (leaf 0x11e635270))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xb0d5a2b2)) (leaf 0x1ea2f45a835))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 42 [44, 34, 106] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(bitC h 60 0 1 (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(prev h 0 2 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x17a2ec5983b)) (.fork (leaf 0x1aa15429845) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1ee3a473867)) (.fork (leaf 0xfe1ec3585b) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1e6354698c3)) (.fork (leaf 0x107163) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x20238460881)) (.fork (leaf 0x1be27c4781f) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1b61742d84b) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x11018f) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x1021c436851) (leaf 0x134838))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0xb215c2a853)) (.fork (leaf 0x17a2b4558a5) (leaf 0x18bf102ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xbe15c29817) (leaf 0x121892))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1de3ac5586b)) (.fork (leaf 0x15226444809) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1be35c698c7)) (.fork (leaf 0x1d61ec3584b) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xea1541a815)) (.fork (leaf 0x15629c51883) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0x10811b) (leaf 0x1ba3346288d)) (.fork (leaf 0xc217c2b81f) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1422644b889) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1be36c6789f)) (.fork (leaf 0xf21d42a835) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xe214427811) (leaf 0x1ba36c668cb)) (leaf 0x16a2cc52835))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 93 [94, 89, 29] (by decide))⟩,⟨(up h 42 [41, 34, 106] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(bitC h 48 0 3 (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 45 [46, 37, 109] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 86 [85, 82, 94] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 43 [41, 47, 11] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 3 (by decide)),(up h 102 [98, 110, 70] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0x3503a0580aa14822014) (leaf 0x11f80e))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1e23a4738e5)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1ea35469895)) (.fork (leaf 0xf21a433849) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x14620c11803)) (.fork (leaf 0x1822844f891) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1b63346588b)) (.fork (leaf 0xba16c2a84d) (leaf 0x12781e))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1aa2d44a893) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1c23746a89d)) (.fork (leaf 0x1e61ec39863) (leaf 0x11462126a))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1ba3544e895)) (leaf 0x16e2d4598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1ca334628c3)) (.fork (leaf 0x1b21642b855) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1e23b4728cd)) (.fork (leaf 0x15a2744888d) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1f23646b899)) (.fork (leaf 0xe21bc2782f) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1101a7) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1be33c4784f)) (.fork (leaf 0x1021842e859) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xa611421803) (leaf 0x10ea1b)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x1021e43b875) (leaf 0x12263d272))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xb4d62234)) (leaf 0x1822e45b8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(conC h 6 (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 1 3 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1d243a58b3888af3c9c5238f2888ab2cac172845183160aaa227c5f30ba111363aa87571671112e3dd87b9167111261d2858906e20efc0f980f1088f02bc0da433792620cda21ccf790bfa3dea21acb2b10be1f4c4184433908620b2217cb7903f110ae14c8830885335646b5426d9b3e09b46d0442397761cb2210c9bb1341107e1528b2a883b07f45bd81f6883728d45ed8a388833163c1e244138f1610463b5876287fb3d6c0e58f5c877b26ec19c43b79d6a11fc75b43ad9d163a721d4cef103923bca1d1cf7d07450e9e4188b2a874b16241e1436b86d63e1a1d1c36b1f090e865208a3f16710e765738add16710e6e497835c87332ca442186fe872f2b9c4318b0e872b16241e2438183ee0dc42ca8a7d14d10dc62c481f686d73e040e68f8286cb26ec4f189a086bf18ac4dd833886bb1f6c3ec81ae869f1f5c3ea81ae86771e44533433993be2682151c2a316550cde49781ae866b2cac17282aa86670aac5954331868a0cfc0d4432f82e2160c0f9430386a20c0a196c47d08f206d2195cac515162c12191cac115ba2ae2185c84910a22ce2183c70116510c163828b2886070d240d443018242048c0da42ff8822103c0d442fd810203fa17cc405080606a217bc3cd07a606d217acfa31f6508a61148e0285e708a470042f1845237fa174c2291bf90b861148dfa83c3078468f42d583c23472162c1e11a350b0e0f08d18857f078468b4217842e344214fc2171a1d0a6e10b8d0c851f085c685428d842e342210cc21919e50a2610c8cf0850f0864677427d843233b213dc21919d509de0058ce28447088c649427384463242138c223191d09661118c8c83e307c4639421b8436318a127c21b18c1087610e8c5483db087462941e5988a07940f68c36849b0794619424b964e228a124cb270d35091e59186888483102c0d4422d8e7e1d0459c422b9c2a0ca470b42299bee00046fc421f98d6023c636421999ce070467442179a0a05cc68341ef99ea2ddc67b41e99a42069469141e19a26071468a41d199a633446548b711955042e0858cbe8017325c0058221044633340e88c831926328c005822303e233340e88ccf196e32e46548cab193e32441148c8083a332fc63c8b6518f5002e115822d044632541108c87043e31dc10d8c69043207840f481ef042e07440058fb11f5e2fe2005c00b180d07460e88c14842f085c60f41ef83de30b20f4c1e9187907860f08c4c8433086462d422d992e329a115c223044207c465d8cbd195232ac64b8ca319263214114cc7318d62d7463641e583ca30840de8c2283cb079461242239912070c645422183e2087c63a41f18442088c0f881ed03ca311c6248c41186a30dc6188c25028e308a111c21d18ad088610d8c64843f087c10e821918b1087e10d8c66843b313c0018c50843731740df8c5e843307840f88c4a83c307a40f08c3a83d307bc0f48c2a83df085c0f78c1c842f085c10c8faf1f5a2fda10cc00b1809085e0e88c1283e307840f68c3883c307a40f08c2883d307bc0f48c1a83df07bc0f88fad1f562fd20f8c00b180507be0e88c1083db07840f28c2683c307a40f08c1883d307a40f68fab1f522fca0f6c00b180107a60e88c0e83cb078460b81e503d23e9c7d28bee83d3002c5fe41e583a2302a0f0c1e103ca3ea47d38bf083cb002c5ff41e1981a07465928c0880172c845fd400980122ed400541cf80122ecc00541cd80122ec400541cb80122ebc00541c980122ea4005400780122e3c0054005800a2d2400341c5800a2d1c00341c3800a2d140034003800a2d0c003400180022d0400141c180022cfc00141bf80022cf400141bd80022cec00141b7964e2c8c59a41b5964a2c8459941af96462c9c59841a996422c9459741a79616002a0c2cb070015060e581800a830327cc005417f915a001a0bec871000505ee436800282f321a400541778f0e001a0bac785000d058e3af800282a71b7c00341518d56001a0a7c6a7000d0536352800682971a8c00341498cd6000a0a3c6650005051600386630009050e0038661000904de003865f000904d6003865d000904ce003865b0009049e00186570001049600186510001047e001864d000104763218008823318d400441178c12002208ac5ff0011044e2d1800882231684004410f8b3a0022086c5090011041e2838008820b0ce400240fb866e001207cc335000903de199800481eb0cc400240f3865e0012078c32d000903be195800481db0c1c00040eb860a0002072c3030001038e180800081c30bf400040df85f2002206ec2f5001102e61788008816f060c00240b582fe0012059c17d000902c60bc8004815f05dc00240ad82ea0012055c151000102a60a78000814f02e40024093816e0012046c0b5000901e6059800480eb02c40024073815e0012038c0ad000901be055800480d702a40024069814e0012033c07500010196039800080c701c4000406180d6001202fc06300090176030800480b7017c002405980ba0012023c05b000900ae02c8004805300ac000402780520002012c0270001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x88e7c6822286d73dfc1b544ff9ede13fa316cf6d09fd16167b585848c473da42c243fd9e8a0ff230bcf4307f913ee7a084fa8c1b3cfc27d42f39e7a0bca281cf3b05e50bc677182f085d33b8417443a99dbe0ea42818eea87530ea477b460b9d46182674786079d02181673586039caa152e1158e408587384c161429b9c220a6a147ce0f051d1416705827c84570b842a585051c1208ac70c45058a0a389a2a5ce331c6908a66ec822884b3375c12c424f9baa093a283cdd104990b8630082e10a0e373c2a58dde8a0f141c6f646019b7217fe6d185fb9b1a17d66bc85e99ad214266ab82bf9a860a360f48d3084f7335c0f641e98a0207a415f828d19f2335413d41e983d23492280ccc105eb326465641b3986206ca139cc2f0365088e17a822304e63e62111c2231f410bd617a850104e63e5a280c2231f3d0ff61fe8f590a023d3a1fec3fd1ec513ee27d8f570a023d3227dc3fd1ec10bce1798f550a023d2a179c3fd1ebd0bc617885031ddd0bc61d48efa85d30ba42818eec85d30ea477c42c5858a140c77442c587523bd2161c2c3058a08ac71042c58a0a38ba161ce331c790a6e14d82c30456387a161c5051c590a6e7198e3a851f0a3c14d822b1c390a6e2828e2a851f38cc71c427d84fa0a3c1158e1a851f1414714427d9c6638da114c22904fa152c6f3427d8a0e37d212cc2f304b2152c6f242598a0e37ca127c2f1049e152c6f1424f8a0e37c2126c2e9049a152c6f0424d8a0e37ba10fc21f058a087467e829a843f07a469441ed83da0b0c147827d19f507b60f48d268367096427d821f049e07b41268508836306c40d980b708cd10ae171842a8bbb06fc04e807682ab07040cf816b02a9173e0df807f00ed136e00084da8b9b06fc05e809d00ed172e4158b2a893b099c0ae849d092913360de84cc882307042084465837e01da22dc16508c9116651f8a4108b611622e4c1c1033a05b40aa400980122c3a1cbc009072d0aae59582b7055513e606781bf013e0fe427c45c788e62d8c23645c596521bfc5df8304854f2cac20f8b81054d16f60eb8b7503b116ee4178b2a8177070c05d4007800e21aa0e6c1cd15f916de0e7863e8207040c59445b38dfe2ca22d6c831165516a64168b2a86130004184450b838205520e4c1c90a1516960df807681fb03f459440ff81fe2ca2080c10116510cf60de802c8397001419e4187838a061a036c1cb0b49000e001806c8b4f07043b142fb800e0bea2d1c1cf160916860048b0e8b3f0a9c59542a985522caa2cec2ab1655166e4178b2a8a7f20ac595453b80121922143c53b0a7e2cda138ca871596281a10ec28704e2336c66e8cd319a2074410e827119b6334439c8cd2843b2ca40948cbf198632bc64b821c84e309c42cd859d04e2325c10e8cb11932096427d821f049e07b4284824d185e2d3c618459d84e232ac6578c970439166e6548caf192e08722ccc2df05590d6e1aa835b0351101e57687d3080d165e06a80d1035116460cf816b03e50e665948683073116360b2820103f9162e00486210c9114262848c4289ff13fc7bb458589fe3dd2138c2711991087e10f8c6e89f713ec63e457d951a299a2bdc03b00c20e2a2bbc0a305d6095a2aecf51152a3d4a1eace6707aa39a22adc1bf080213e22aacd9f100e36822a7c38901ee0e2a2a5cddd05c6376a2a2cdad1b5e367c6d08d931716362a2a1ce67121239a22a0c00107ea136a29bc391169a0e32299c32d0a4f0fcc25f84448a4b2b145608b388a4317e412b451f9656066415a82a88a3b16240c785628a371e343ca81ae85c721941718b2a87c3066420f427782be0b1c0ea42218f2e1e640d74219837a19c210bc91b122e06ba0f8c47b08ee2cda0f7ce6707c239a20f0c9a117cd002e0f7851b03c2085c10d8d030432002c64b81f1193e09dc0e88cb2801709dc0e88221196e332c0058ce48a3707a469641ef9a7e34f428d81ef1a5d146e10d8cff053e0b54144c1e91a55086e144851b04e2332c10d82211971146e6708271198e32fc66f8cd316e63342138c21b196a325c10ec1e51935086e0f281f119410796138851b0a3a086c10e850903c9147610f8c708a3713ec63f45099882015c61f45079bd2001c6f545059c46001471245039dca13c477345019e8e15d47a444ff9ee62b2c7b842739f26073c7ca42239f3600247ce422183e2329411184fb0442320a0f8c27309fe087c0f844ff89f632020f4cd2103d22cac3cd8d2289fb059c10081fa89f731e40528c7a89f3020c03b44f787ea0c3c222434f957224bc1a744e983e602bc0fb44e195921f0c55c44db863e0d5418444cd8cf219c225ec173014a1fec12b43f194162f6450643e787e20f9c0da44bb8bf212c425bc4630967026c0da44b182d21192203cbe9157109062038240895b11a4079846e895306642b681d6894f06943c98b2a894b1c9c0a984a38e6606da250c5650ad22cda24fc703165112765af823c8937063c24bc15d0402076a24ac26702ba08fa0c1c301036a00e408441818bbe09ac11d4179830205e40c18b388927031406481a88923146428b81a8891b159c2b58b36890b13c41e441538e4e054c391446785ee0e2a232c26704bd118e12b825d0162117e13481b488bb022c07f42cf856e0b3c416445b8e9e1d4459c4459948a290451f8a43036e)) (q (ReplayFast.packedGroup 6 0x6cc0f4427b84e606cc13d41d184e606cc0e842bf84e606cc15f8d948c67002c319465d8aba19721fec55d07f918b62ae862c89f7157427d460d8aba1832329cefd0ca5194677e865085d31df417442f18efa3b5c17847f19dfa3c023f7cefd1e0505be0b7850a85572cac16f82aa8fdb075402f81da834306740d081a88fd72cac1548b6f066506b60d581ad03511e863e48b2b05ba1e845b782a88fd309b46d647e794da29cc59c47e5836e1adc44b8a368fc30aec0cc81d48917247c49081ae8907120c2458b368fbf0f4c01c838e8fbb334c39c8cd083db3a341db81ec8faf1adc20d47d196561f4c595843510be2f2c41547c18d6e28323ddcb2b03461ee616e82a88f67115c79847b196560b7c060859e8f5f06cc1398d4105191eb61e783d1166d0c6e17b831b07911eae0428269047d1176594803d09a211723d4c2dd0f4f05c40fd47a18f921e7e16e83328f3b0f5473a479b87aa39c23c9c36b0c460e8c3bb478b8442298a3c4ca7d0e311e1e27183f308d11e162c485950f0729d453447818352056c11f477f9086022c594400b84e61d3c005427399ea057c67b41b384e601040d9477d9db6134c76c47779f22088a3bacaed15711da65558a328997132c26a8b368ecf068c0d28a6488ab2cac060845488330c9c20c46dd814a1b74236476589e2276c2394763863a11e42e3412999a604a46684761898612e23afc03106791c1e59487330d021c1c2d9cbbd0b651d7639a873716711c1e3838b288eb706dc34a84a48eb31cc43698728808b00bc022833c8eaf2cac0d182e505451d56029858f02e206840f9432186420c22390c03506790f6e1ed81b486df2cac16e8720842b354c10a8d5483db3a540f2cea91d7907460f281d103d90bee0438688827b04f417d436d86da0dbc0ea47539ce21d467238e5a80bb040c02e80fe8e9f354c1048d54891f3ad42478eb68e9b3c2c78d474b85120b523a4cd771afd0d4e1ac835303511cfe052846882831ffc39f413b99a6334409d814103691d062d381ae8e7f201459c473b9d321cbe7568ec08e4b38141898e068e43068c151471f80a61a9a38dc76d035d1c6628d8a648e2f3c7c79847158cba18341b5862305120e8c16a445596560aec22a471385ce2cda385cd7f1b2505d65038175141d1c2659582a316fe167a383c6810e66127a382ca750d810ace59582b305ae1672381c5f902e215da380cb290e621b0c18346c18d6e1b0237ec0c7019606a237dc83b0daa20ca37cc9af137a0e8237bc56d0deb00f41c446f384b62de412e46f18d5607ea080cb29006e050408046ed8a9e1a240eb46eb8fb61b54368835c8dd314fc5e585ac8dcb19ec10c46e385960ad42d646e184ce059435746df832a06a22e2cb2908b21adc33f85c48db7029405187228db3139c06184b88daf0b7415646d58f1e1e2c0d746d18cfa0862367c6c903511b3617180a50e451b2e0ad816d0a1519d620580c70ce91b260ad81890a151b1e134809b04b510463c584108d83283c50688850ee206da0bfca0d02fe281a35fc9ad13720e8235ec83b0d771e4441942118416084419646b982aa06a235bca43148a06da35ac2e305ba16b2359c205007616f2358cb5f08851abe12f8b6704c110be21781f68d5b1e4453b8a6a88bb2ca4163845c8d570b6c1768b368d530c3c18446a78062032c0c6833c8d4b176c041843c8d470b8c16e853e8d43216c41a85ac8d3f0804102832c8d3b062c0c8853e85a70aec16985ac8d3705ac285468d8a2a144c0d4468b83a62df40ea4689840208140da468581ae139c25c467785ba0aec0c582ac8ceb028403fc07f08c919c616582b5086919be163815b03a919b61db8ec0865726e40e78851065519ae594813b010e040a179cf2b05e519a67848f1c8ccf3c2478c42c59dfe3b7416246659d723b2a331ce911d5519867488ea48cbf39b474146318456395a305ce431cad141e7218e5c8a0b141c28246099b4a36ea303cda51b81181615f8d8e8c0735ec6c746019af63652146c28d1ad501460288d4a8bff34cc6a545fb80a235122facd331a89152e2a5860b1d75152e17086091d4d0b8617086071d250b8613e86051d0909f612686031cdd0936115854b1cb108ae115824d04fa0b84706422b84563912126c5e9049a18046e945e98a1217fc6de45098a0217ec6d34501857e17d46c842bf857e17a46be42bf851a14246b6428d83d20afc6ad41e980a20a346a3405184f607a469a402d801e00340de8051066200b203bc1bf018a020403b441383821f6420944ff9602229a17acb010d3d07960f2863083db079466181ed0a02336213dc1e504f60bd466243fd87fa13fa30bc61709fd18b61fe862c8cbb185c316465b9e4a3cda32ccf231e6d195e7928f348cab3c8c79a46539e0a3c52328cf051e25193e76a82f08c9b3acc763464b9d623b1a324ceb31d89191e7588ec48c8b3a2c74f46439cc639e2320ce651cf118fe7328e7a8c7b0b0c72742299b8e08a231dcdc9045118e66ce8db08c6f366c6d846359b3a36ca319cd731b0d002e0058d648c63330c13d41e58c62079464e4631993232c2111cf8b04450b567c48222853f3e2c7c742899f123e3a10dc21b1a9d087e10d8d4c8017086c0058d50843b087c69b421b8c620a2416a829f043a086c6804631843e34ea317c21f1a71) (q (ReplayFast.packedGroup 6 0x107a4aec3f50351256e05b81b492af0fdc4a549558156095a4a9c8ad1e1525462348b9f08d5253e01a81a8929b07b4456494b865a1d8c2378099036925260af81d4849f241c1274505920e141212cc90704b118ee483863a8453241c114424d920e0932318c9070c6109f6483827c928f2afc3ae4945836a0cb418884429287026c236431787ea0c5c184494189a60ce249fca9314d102be05780ad03b5035606a804f06790bee222844106220bea49dc5d30bae23d249cc5d70b6d24de595862706dd14e60b88538926b019403384689267015c0f9407188e601c4234492d897e0fcc25c492b856a1b5a3f0c03d0fc124a641e88328e9336b42a285550e9124865658ac9046d0dbe59587bb16d60dba48fc26d1b510f6e2ec85b683df399c73481ef07b5245616f825d0162095a489c2df04ad0e5617b8394922309ac1328b369043099c0b48820921b1f2c3e681ae911f163c02a83be89ff13fc447490b8ef6169a153c22116560ad415345478b2a151c53349098d5e099c25b49079b9a0b2c6e5421b843635046a4490587f639f2481cacb158e110247fc31908e604141e3473d8e7a1d0c0db45ab959616ac55c48618a2205ba37ec08b058e08da079c0ef01e6110a17ec9b109a6218407c843c81fb2ca40d486fd05f9024e04380fd0126110a47cca0917ae283247ac20704062cda479c1b508be0224037c073011a01bc05d48f194d22f3453148ef9a5e17fc3a78d5c854b2cac06682bb054a2caa476caf30b4123ae42f87288d77217c35d48e98442217c41948e780820862472c05503e523860458236899b049426646998d321a5c1df48df80ae13a246ec50f0a22230246dcf2d09f5236611e8b5f047d084e19688d4841b0834109832c899b146c26648d7856a126a46ac44316be1112469cb2b083e2db415448d190be14fa38cca770e3118e656981cc8c6b18e431a8d9f1b42365c5c58d8a8fdf2b24503479f8022005c120831f09c611a2378cb2b03461e7a329c0cd0b51194623d84770d3e1bc2327c64f0ca50bc61788652851f0bc4328424f849e0a3a10fc21f1ac1086e10d8d628ca71fbc32943a98fde3c42161c3a91d723b3a14dc29b0e4a0b0c72848cf853639323f8c29b1c950ea61d487f085d33b4c17448c181b22302224c837089122fe09988be919b18ac15b80cd03461b5a365c85b0e6a1c9a350c6a11655144e0c486ca88cb0fe4050808308c902fe02780be8643144c19043498692143c192488191022caa2c5c58705ce162a374c6e91655222e1898b23111517fe31785fe9197143c28881a89193124418448c79da20ba2462c0530679230e2b985b69183036c0d448bf8d6e1dc450448bd8eda169a45dc2dd02d6098245cc2b7047522de27584b8916b03642d2475f819e034c0d443ef8c9e194205fc0bf031a1d7a1f5c3eb07de2cda459c1e90e9e10a2037c06900de08ea458ca930d5922be75e88ad8fe23b341d448a79086229a455c0210032117c04b86f2811b01e4053823a80e701cc046823a8f672ca41838bb7093d1dde42f88328cb73c1c7858f210cb619741b587770746188c3d9860c91532b542d148a78b362f4c2d443ef9cce0fbc73443eb9cd20fac73348a59cce2e7473446658cca0b12451c1a310d522863cb8a62913f07745a881da825304a464b81d1197e1f740608ca904f504a65948cab192e04a244dc193032e06a244cc77314ee281a44ac1050369224e11b8075047922466c98da8911b2ca4655812888bf099c22f4889965200f416380fc910f176c2e844039246249c0d7432188060c3c19f832091072cac1ae853e91030aa45b582a290fb0f145c983c290f706a4249833c90f319e410c48778576075a43ac38d17220e2a439c09f0b4902f605e80bf035115ee2a7857b036921c618c81ca90df1fbc787486d81462122435c58903e520fe41f8a830b4521a6045886090cb0c440da4857972211023b4c8570ed1218626989b10881215e19485c690a316fc0ad8154909311bc5c9846c908b11145ad843e908301541d2481d903a20de0268589078601841b848318ada20b2417ca09178a283a416c03d03a9119e1a184669043097c5b0825a903f056c1638236903b015422446f789a21bda40cca7d14d5205e0af81d8902720ec42081d6874f0e9c17181f6901f11042228083061e06a2405c08908811d861f980cd09c61d82358c4ef014611a227bc3f5061e1ac427b44a38e62128a404c1d50166075a1a7caed069d201e3938bc10e5520164dd89a0900708dc05a823a90030c441c8432587ea0c94354412983a209ec0948cbe8fff1e3c34b86d08ffb0e1c5cc838e887710ec5cf843c8ff7176c21e477d82ce08040fc47159382271c59c421d84e63504697874f043a35246ae455d8aba1c5230bc55d0c2d193e3be864e858b3bf43be82c485e7157417945038aba140a1d4c77d075118be139862e8a0b1c94282422b84e61c940d9822b1cb90a3e392828e8a1309cc0d985091b810a6e392829a8c7b1c9431e421f84e6087a3fcc273043901460d9827300a1086e139821a85c306cc392827305c23a92126c2730e4a06cc1264631836609cc39286308c0b09cc0d986048a0309cc0d9850084fb06cc139872504fa3a0a2fdc1b304e617ea2f4c273036617a23fbc1b304e614246dd428d84e606cc14641e984e6) (ReplayFast.packedGroup 6 0x63406a46078c0e27a241cc08901750de6423883907410dde1bb837894f336a44d4450994f2247a1f1c3e308bd093e284824e959b2cac15a87ea958b12742ed88f2958317cc4ee4abd829206ba55dcb2b056a0aa255bc6471d5a0fbc76088c70abb3c5c78384570ab92ad621486008c1318141368608874721bc7858f1f1e363cc4796860d074527b619f89ec8e7726dc39d88c683cb079417441d983b62d2c0ec421d843a26fa477c8ef137d270e73989c29567217c3074a79954236a250fcd410e9e09323a5ca7908e51b762e384730dba13c4391413199a604c4668458586d63c2c50f874a87470ff4281836b0b0a0a7c1d182229563057c5064aab89b22cda016c0d300592aa60918aa7840a000a550c5551b15206640c850490e702044394a9f800a1cf254ec1dd02be281a139cca9165234bc65f87dd04e5225e521889714750e3601a838c8fcb051409a81430fc920ae42f882a95370ea478f4819945618223dfc7bf10312a5e71f8e5307aa278a54ac695100d2a3e6a0874f0a012a2e6978a4f9a821d3c5274a899cb62952541c26d1b5129fe1f981f108e50b6616c833294f7370c12c48219e4e291c794460f8f7a20f42d643db8c1e13141ed4169904205a253cc071112b018444a4a719aba26fa530c3cd100117562ea85d094bb0cb42394a5b918e3af443788ad0871295e04d826294ab39c44e14a53807a21da528c0df166d08b611686b687c70f8c4884a4f8bea10a2155cb2b01820aaa526c3cd0395292e0b58576847308e45ba823a9493230451cc15b140128c62148d80895b1bcc256845e945b32fc3ee82be945710a43014a2787e6289619684b2943f3c6c1d18f2d0a06161220dc6d30835286e2818a178b0a0e8a50ac7e714cd28467248e5a940b39c44e18e948f3f1e7c460479b8f36270a501c0350b79280615a818b113d27fe359826504d604bc2b98b3693fb0c641e683c693f33aa445744b388e611bc18c84b293eb36fc12749f3836a0bdc0e5407b80f616924f8c31f08d12456051891493df32a45948cbf0fba18124f6c31f06110f6e16483da93d3093c3a9c7531385279e1c88b51071d1c5e53987e707422b9451c45e98bd214122aec65510de1c5c2ae49e59d2e3aa41db8ebc90331dec45e465f8f22206226dc4db035118c631883d50cbd278e305865e93bb1b8425b46d98812131c36c46bb8fa61aea4eac3ad13a9276616b82af0551275e5718b3893ab191c1f749cd979227324e9c4ad08c51d4e7298e3f07aa1d4a1bcc3790b79272632a886f1391123e27d84b08913123c0da8eb509123ada4e7ca7514d51e6e7298e491cb61e6a2d0c9e90b41273609a8143060d1d6e3ac875a9397070c34449c99e3e3c2c46dcf311e36236c25849c7826604dc183490782b606a2482c133026e1dc43e048b392221aba430c15b10c11c96165884304b5106e0a1813709461cb45dd8758860f1adc51d841b112e1de40db427d82b6142a021c99504fa0c1a017c02f0085196e318865e8c470edc33244db85fe136a2a5c17308350b1631183a284e7359c64b88b28367241464b8d67120e0b1439281b304e6152c76544398872196a3d7cd67192e1eba2aec4390ab9197e482865e8457359c64b89070455142664b8d670a1119164828644875b24141d64051992e0142170c905192e359c48382e08c63325c6b386308c0b325c6b386048a03325c6b385008bf7325c2fd45e9992e359c2f447f7992e359c3fb428d992e359c14641e9992e07a20e8cc9703a110a66b38428857f359c64b82be8c67359c319400b9ace002c6b98d8886d710e41b543a388720e8a4e1c9051d0d27066b38d70937f359c6b749b7920a3a2245ac09500f622d23c9c22114d5108e11085a8867b108c394404380860cf2366c1a90b2e00b601a802c84fb134c1c440d5806a0352126cd67120a325c126865f114a09f2258c4390c5a1e4a12dc15d113e02dc11e416982d2099c25886cd04b517260af8a088a1f022c49043258a1e03142e4849306620c924d2ca770f22299237ac57503ad17260ad85c88a1f0a4414e850f134a24c407180eb0002143c110899d14ca15d426886f4934b124c0e080a9105a2694532482d8aea29dc41649b393be26824d8cd67192e17ec3a78428935700fc10c49a98c0e093a4d3c57514c926963cc833693472e5c1c3499f94ee299a4ceca7514c91af642f87bd0d79266e276853a933305c4357450f8a22143c24948a5914a394a2a2cd990a890836108820d03e126561838bb906091fa66c58d970fd1254e75e895293270c7c0d4499180760f4c43a498f8076119a4c6c86f1e3d2626196843e930f290c50746df83361b7a4c2c49d12f9260e304850480ef02841fc80768e132cac16f875f0e1126064dd89a092ff1984332497d88be06d4044823e92f711c45b38472912335dc1368d7f112125e616387aa92ef2cac315836e92eb13bc02a897092e717cc2bb49718b120d0c1df496f88be1aba446cc97197e1f740f4426188be098213dcc9704f6223248fcd811b26247a489c0a3122525b63f88e5e92d729d4507496993762ca23e3c7c50f8e06ba140c2f705021eb213dc7dd04f5259e46084e3125925960d186d68b4f1e5c2d3496382be281a1f0cb2b056a0f845954961825e0fa40e443e79cce0f9c734495f849e36a46df441f8b82)))) (q (q (ReplayFast.packedGroup 6 0x6d22e0c56d0032006c4c7443f89a60cb442b844501122192215c3cd063210ac4ef848488572684269880081730f5c488407580a610ba00ac4230b8216bc2da86271656189430c8919124a24bc4988aaf08560c4c5ae818f00ea189c3128aaf124a246421583131376268400a869f16b621ca00ac5b50b822a942c484f1031e00542d7843f00f2020c42886890352014c21740759652022c5588b35108a200c03a847b08ee1a7c0da80370b1221cc02686d503ee16f405c848c96b724c4595892f04412a9623c83190ec910ae53a86270c4a2abc0c78b2b124a2a9421185c10b5e16d44b18a0f16b22ca41de89bb134213c45b082cb0ce210ac3708b5316b52d864e889e109e216bc2118b591652189c557818f002a2cac11b8893010621441ad81a900a60de4215844895b32b640da4b5d858e1b8c3388b2905c61b844dd89a1169213c45124b5b906e28925acc2c711c12d563b987ee969f1e5c3cc833690271acc0da4423969e189c2e085af123224bc4988b2b0f92204c2114b53969216240c78b4d144a0cb41d788490b2202841ad4813831e15b401e881316a31a7c17d4b4d84022d325a7c62716561f245948af9125e24c41104b4d82ca07ea439c589031e172c17181fb1692059419640bf817a02fc43981a89697057c3b981da89b70b8c1694015861e005c0088015175a136a374c6e90dc6125a5a4c18f0b122cba58dc58900aa2c6a5a3c59500aa0efc5a2cb97078101e603c806908dd114659582bb08a12d0e0d48331118b0684462471383161c4a42bc857087d029e053885700e9267e3178d411a921dba3a4cd7f0fd236643a44075814e01d421f44a7894e267a5a0c6d1035d048623e8099024202ea15fc27b0c5e35245388d81057e142421444b18c1a12c259fca7714c92cf637085890b2205ac02686af065a117c18888d491d71d74475424f8a02093a3fbcd8b0fed1ef63de869c9677003417c821581061692107cd531aaa0854107457782ca15da59ac3fb08f22112599c32d10892cc628d8a6a965f0814026842e8f632cac15b87b0885309ec3178d4914e217d42148a831aee140413689a895ff1b8458e8afe8a4305c42904b2d878603c41df4b27908616a2142c2e305092c9642f87d316252c761e68b1c96470eb432348a9950a22a2590c76b140d09ae2f2826b04b909fe1e683d304fd2c7e0b281b48e2723d40fd43dd88be0f7448842d785da2c12141c2d70e2509fe141827e963b0c641e44b1b85d616423a2ccd30e8a334258cc5f713352c5e3938153045901be22f806f03692c562fc83270a712c4e4218832841f083c0da4b1185c60b742dd4b0f809a0f0a586ca77140d16ee42185ba84df09bc3d648f7836a0bdc02683ca850b05cc0f94283850a0a0c0da426382ca098a3b7c74f14e11b1647e88f715e517162e284590d8a1eca07bc76f148a282a042c0ef01ee0f12037c08500dd2c2e07c845e961329ec5674b078bd62cda39fc73f160508b651f8a4104592c162f5899a9607015c02a87228e770b2c42180fe8abb15743f8873a960317c40b8825693cb15b428e43a39d42279433688ad05d20e8a57fc4b715fb01341e9887c8973138c25c4afb8f9220ec2d4479394ea1e4a57cc83d0b512bde6d4825895eb15d4534460984f618246554af394762f2451b4acf8fe22b3a39dce5f0e752bbe1108a6295d71f4c5768ab895d339d43224555930615541f1462385c2188a2a1c5431c7d2b96100889e959b0b1c418438d868a0e324dbcf0713823ab432583ef136d2a2672983d515110a7e03d81a884470a7c1114aa1907a20ca127c9a91542093a45bcebd05d10a9659582dd1599030e06188b683332cac0cc82a495c7233c72f4ad9806e16f239dce750e750b4616889389577124426d4195832a09f22ccc28f15b109ce13689f5135236d4301859904e51136669844d19a121860ca8860889f176c1fb844e939b270455b49c78eda23e21f0cb2b03320f845b68aba8fcb17cc5254599856a166216acaed0fca217c4e3875a85130a2416a47e5939a1f9256fc2eb0146139c4e94ad985d215722ccc75f0b311cf6669873d19a12b561a088b695a307442fa4acf9cbe1ee673a89c0813b02742d245d99656062c3dc44d78bb2135c4614ab3807a131c07f4ab18bb6022c11d49298f7a24a2025c18b157500be01781a88007012c0014a839aee35fc3008a8293d30b1c118883088c73abc76043e39aee14041368982850324441f483e284ff0a0413f87ac812f025c23149b79d2a27a235dc3a908710bee26882fa8127024c594463b90861aea14dc63b053508a6114829a8c7b18ec31e436b845218f214fc36b053d0a261b582888c8b26dc3224a9f936e3a6a4e0c9b71d31087e10f89c08437086c4e042599b8a09624dfcd5f137d259e1a08966932b06f419b482b90562caa307c60f1655197e549865e899b047c26648bf826e22fa3e7c47d0bf20fcc271809b064e11d2304cab316550f6e2b983da8a8f26545944317861a0c5a208c5750a8d092e3e7877b0821092602b8248832f0ca4125402d832e00b20b7cab102dd141630485048dfb176c37e431599a6334454f813a86130c5418440d5869a03522eec0830bb927160c4866e80f7024403d48a9938a22a2495c18b1255296e0c6818903511fde3fb850493d33b047548a5a81ab) (q (ReplayFast.packedGroup 6 0x233c72f863f0f3a0eb44e08ead0c9a0fbc32a8ec1118e21bc78f8f310c1a0ff41448a170a063cb478d8f0b115a3af45fc8ea8905f17244178a0f0aea1a2a2e0c49d0ada170453081b4982f01545d84c1580aa05b4609c58f03e5268e4d183889187178446146c982d61b22184c30d0611304602b81731145303e449895b0479303665f86ba934f15244d34c0b85ee163c587831a9403008c00f815d0d12280224bc57514ee125a604c2051401206e2ca8b7e8dcb164c29d43c58b2a2a341e2894700ae206a34cc7db06ba1e4c37285950d31301e1108bf2980b15d453b86b2871f0f341c7457d8fce15f2561c0b3047e02c405b8b56871315d401e8388908f022c2ed8b8a8b4729cc42389bd1586168a0f7ce5303de190a0e6cabf03992f1e02b859503e5282e5078bc714152fe67238bf897d726845f54c038ee61eda5c0c3111701300653a8a6497ff0a5c454875516012ff617b8af08c0b181413689a88f7f1e5c3df4af18622279a2d0caf110c62a442d04bfb80ae2e625b7cb6f117923962ca88e497f32a2474a4b018d1a01945804bf791ea227a5fac3cd07a623ca214c74f0851206e2a3881b0e4d2fce5498a62944f138c513466d868219b25f8c4e3065a25ea5f7c5fd0b552fb64ad86ae96271e445894be981d600a40d44be7865a215a5f2cb4f17692f8e53e8bc4970f083458f40b3816602b45ab4043970e010a5f0c20510152f7e42d883293970b8c16e85ca93630c4c50746bb9a822ca465487dd13611a1e46388ad05e21aea340c6810d0e06dc4e58a9c97bb1654549887c97b315b41a1899088672cac3c8843296e3021c5b84877836a1a2401b887697ab2d440eb4bd382d625ca5e8c3130d6e28225e7cb2b0f222aca304c60915152f362b682010b790e3e188838e938f1a7c5ab44758d7e271a1f0c3f7065a11d21a8cb2b0c4e0f820cdc19b06a21c825e5c2b50d1500ce064803311892d5e0fd8b5703f92f265958bc58f2229923bbc7d30eed2f0e49789310a36299244bca93112d2b360c78acc8abb09642ae4989900626223b1c5ef07ee1d8a048cac90e3d01f603e80910b492d560458902950f2a1c5aa4bc1800a1a22078c5790b0e2cda036c0f100d92efe0518260977b2b2c2d78ab8911f13bc193888e9773286478b4bb783221654597417f8ee629dc0bf431b863606d2349c6930431247e541891f15921f0c6c54bb59526298a5d9c125023e1e2e549878a976305cc4514b85915a0edc75e496986b6268403b89689073026c41c47b196561ec45c282aa975f1ce405d4a998f9220f435a49eb86320f1c082897a872f2a641cb44e58c3e13921cbc9eb072d1e9e2c187a6970f010418244e589ca14ea583c5e3160d2d1e2f984b2808b01140d44b358042006425d4b27856e1eaa235c32708d52c5600f801907f60cb442448e9828604dc39e421f843e354c10d87f91a5e2e1c6aa42478082091a392c83d0e491ef642f87bc849f093c214404380862ca215fc7d311d10a3614682be918b00444624afb92322cd2374c28d0dd11b9608f86e495f32a4c5a34af58b1e2c52559cafb16552aae5938b2a8b7716ec59549e595f22caa26bc34313c913562b68af485a3135416842cd859a135a494cab3165122a642f89288e3f2ae45f6459b8b362caa2e6c4050b990486043812086b30d6438f485590aa22a253fcaab14fd2eb6044885688d717e4235466f807a19ba5d5c18b0f512ea6171885f04ad2e9e188847911a92e9618c897a9357278454883969267298c53285950aea24cc4d581d4939f2a4c4e74ba395261e4a5d0c5f70bce23d25cfc32d12f51c06380870480b70f2402d83be950b2b2436046f7950a2b0c37b45999e0e16625cec0a50a41251e561894697330efc0f980e5015623022e2c5c5165119b617b83c68b333a8433681ed0b31256e0fd8b7f12b50f1e1e38b5707911bde42a85a28dbf15b401e84d108ce0d0c40486f7061e1b7a5cbc5db172b022c21e8441100603e4037448f9e5a3d942474199965618ac0cc4b918116263c21e4abd844206bc36848139e0e204a0b1c1631579236e189843c830f099c100818690273c2c46d472590861c944094b8f8f922b2455c4b8d8502200246dcf1708ae236a5c5c30f0879234659582210fa62342405c04d03ed16de30985b68933177c24c880a8dcb08843724b898ada21d25c1c1a30b120b7458f4b81879a0e1c2ba8a64963f10bc0fd804d163d2dfe0fd805903e52dee4ef81e08b37166c5e7853e96ef0a145bacb7d03e92dce0448b7188fa11025b7c17303e52db63e48494968b163c02a8b45111d294e2b68a5296d71dcc564817e96d30fec48c88d4919323240d445cd810217325b2c4d1007225125b1c773159228325b0c2f704fe2d76044823896b70edc7604ab187ea0c3c22149f5952623c24c7cacb0bb62ae2470c2b5093911a600b801105fe17cc234448589e212145ab83c690e70adc2ed88e090a3176c4014707965226ec38347c38f862bb455c42f38cce0bca284c50915051ba615f89f48c3305940fd80b70d5d098e1338262888f274459c43ed862610ea1f2c061088d0a06133826905020f941f681b4802b162400a44238352020c42b40a78112029c11c40158c4e189400a84230b6a2abc2b68343031e10ac59786190ce22b1230cc45f15821bcc171809b0dd2) (ReplayFast.packedGroup 6 0x1e442b41fb853a0a5c06c80d709c60d4c5fd8806839f175c12d41b993ba1b84010831908f20c444f941859232054c055849301ca038c0768291052e0a74062806915261654492818500ae13a443e832d08da21142d88b8f11aa091407483cd05ee23cc04d8425086e02ea0c2c0ab0926038c07680c102a205941968845159616c455c4153952216545218a3f148a2494150829d052e0a445e3881b03f607cc472802702a60a5c14e88e50b2a07ec40d8bc715262a444928291019a147459485b9081a200a0a9c17913360f142518b29018a11145818153014a08b40e783fb041a21220bcc151123205e454886cb0df226820bcc1791651054641288290fb2054c39383370d6e054410c41798b722e3c04582910b560fec4c4823701c602a4249400980d60a7414b800902f2035c0c28179052e17f457684e3068206e42ca8a9315fd06e65768ae715ba17f40bc80d7019a2ca4004806b053a0a5c51b88dd0a5e304c2908057078a1b2c36d8737104e28520c2ca35147a14a4295852f15262f1c40d851c82f30024035829d052e05e414b829d00d616545f08a91151a00240c2829d052e24642ca8be10372134c4d041b995da17f41fd8110830b28d4192852b0a5e2ca45e388e5078a251c1fd8931125e08840c288250fa62e743914185852e0a742978c13004e24941928b290a5a14ac1488ab90d1a2c045ff806310be1b74561832c82f328dc51e85290a5a14bc2918aed03f62dfc48f86af016e256c0b1c32d06222932088cba713b901a65f485591262070405480ab134a24bc1108933066d00260358925053a0a5c0b983af02f2058c004880500d214a457986e116ae0814513406996fe07f43708a268013058c03583af02f2249414e8297001201a40b98b5715e6304c42f805700aa1de2034c069182229a2034c173122612f4391882714d5002600487970f320cda004c47f14da058c03583af02f205cc49282a1053a0a5c1488b570402081403482f7123e2bb457985291826217c4cd805700aa00240884069830a15d40b98875037201a426989a080d30e44102820107f6246434f8311109206d4034891f1242215c2d88aea88ff0ebc0b98925053a0a5c5ab8201040a289a0fec4e307e62bcc42f852d0e7e304a0b1c06b075e05e40b9829d052e2ca4060832515e6247c35784bd02c6209c0fe855114c507f64ad853708fd058e59481730e46015c0f981fd0aa202dc17b8783126224bc0b18411030a00f443a453794ea29aa23fc0c5019201ac14e8291030a0f3423f8a670a920c4429b447f8aea20b429b80a901c606a20e6c313105d05e60b9892505420a7414b82910b2a2a345488a9311ca288c5e3881b03e6009c4cd83c50a3a044459480c5088a1c8c05282570ef61fd44d0833707f61e64424877708fe07340bc4445904a217c48f86af12b61114565850f015206a40718afa888b2ae42d8831115f504460b983c503f6251c3bc882510be2ae448f86af0b62170c48c80b712b60c6423c8311144a293422284dd0222133c488477982e61c8c05282570ef2129458a8bc08a3b0a5c14e81fb124a103428e84e303f6217c1a0891f0d5e02dc4ad84b306321dfa28ec723014a1a7c42443c58e4e1cac0528ba8875f05cc0358925053a0a5c14885fd0b7214ac51d8595151a2a4454988e5178e206c0fd83af019a2ca42068802875f17f42dc8b8f052e0a740b988e50b2a07cc40d8bc715222a344928291123214743cb87d90ef60fec2d58ab9123e1abc370895b065a0c644bd839f075e26845498319152216542698903172a269c215808f078a2ca228ec5b9123214745758807157e24c44978221134205e43bb451d83e6247c35786e112b60cb418c833707f626844bd84d3073e0ebc46a83130a3a1e644d388009007138c2fe8b8f100616ac55c8947100e1b84479832d1749200e27188250fa61c8c1a0891f0d5e1b84052845f063211c43bfc89507911476402896b16aa2ca2139caed122506161a18a62813317bc443406b9846268461184d3124a14740f083b71d1a38fc094862f0436002c7648ea11e0e0a8414e829709ae3ce41fd8931125e2e9c4d2822111de28045328a631b0a29cc5368c050c6a10fc19681b50bb62d7c55882730bfa06144ee884915c20294035809911d62222139cb8f131e35dc3e987491b162cd431e86c911223c5c22b8bb5092609641398bf88baf1e4437088030efe1dda28ecc23053a0a5c148892f07f61e1448c851d15962b244d0880509a62ca45f08b948a3b24c43c2829d052e0a4428e87c9184206ec3e4893106462e3c57389a104421e4c4d689b9151a0c3459c451d91c21b2453a880504422674594896909262f842a083170626258c4be430d906a2f7a0ddc2a1124a0fec2e885d30bae0a5c3c28b1912620a744028221133a2ca406480c5183e2f845a98a25065a14745c984dd08da06ec46488f50136124c1868b1e98470d041f986a90d922302354c31f0d5130862fe85f31571307e0b2820116ad247e13486ae8b93134c1fd8a01174e1acc21f832d036a2b2c5b481c306261adc2e4897c8abb3d9448f855c8eb7290c3ad41bb82d61a6c0dd81fa983b13644bd475b948a1d6a42cc8590df226824d1c03d0aea268a60dca7509a20cfc1c441ff809a08140ff4c19807608140eb40b5816a02dc0ed4bf99ca6))) (q (ReplayFast.packedGroup 6 0x21f41ca837f06ea024a0bac6d507022d5c02b817308262d020a8cd41043e002c0048329124a3a841508d2f0e9e1fe46a48a711b0a18d40ba80c101ae028c5948ca904f62a2c48c8e8d076e06ec27789510bf205447298ec912ea0f5479c88051c7e02d20a8c291052e0a740ba80d7123206ec0048bdb113a07f412d89a109a60fec14e829702a213dc1a9425b864a1a7c12d832d15da1384470435382d61d7a192c205007612a20fecaef126106ee0ba8009065224942f983f70d6105d60048329124a0a8414e829703fa307c0ba85f3064a0d4c5a483f7065a11b4032809b036a0e342f9800902fa20140dd8b29019212421c6c56d09ae0bdc188838d09210d4e0ba83f7001207f40ba8325134207f40ba8009064a05f44988221053a07841228a64865f307c4e3816b05ee0cc41e34325924a17cc14b829d183e0ca4271840900e219b20bacd41043e002c3a78d2f0ff235245388d850c6a32fc0e88a8b1b0215144928175064a32a45948a2d0a12096414d87dd052e0a740fe8755001228bc5148e5306520a845c78179119e397c31f879d0c8a07ee60f81710b1e2dfc2448c1300ae17e47b28ea112323a341968a271d920cbc26b88cb03f6019c42f86dc865f3ce43c18753136d05d614b829d03fa307c0048329124a0cbc2c48b4902ea1f245648b8f184205f41fd8a2106a60d5c27183c700e227ac3a58b8286a724c408a81b516a615b43c9842a82eb0a5c0fe8925065e2d2414e8c1f197e07445458d4100120ca4148858902ea1f4c3ba83fb15960cb4479833b06a620144d0886916510d4e2b68343085505d610f800b0e9e34bc3fc8d4914e2361431a8d810a8a2a0c12c829b04da35dc2448f171eca394c22b8ea11e0e362c30189a9119e397c31f879d0c8a191c48c8e8d065a27047568ec1051e195419d8ec9118e21bc78f8813115a07b43cd83fb0ea6201453a89a1165232ac269808b0bd22da44818315062605d219dc4e3095e25ea197cf6503fa394c6a0821f0e9e34bc3fc8d4914e2361465f81d1151636042a2800b0c6a0024194832f00122e3c5108a630f321e5c19b432f9aee2a0c136825905360cbc3cc8797066d0cbe1978f39052e0a7460f8e5303a22a2c6a0821f00161d3c69787f91a9229c46c28635124a3a84150829115962b1c74683b7133a38fc1ea8bf5016a3b242718341078d0cbe5758d8b0c0626a44678e5f0c7e1e743228f39124a3a84150899d1c7e391c5448a9f1d5a19342cc891885ab138c33642bf9aee09b42f441fd83fa03345948009113a2f6c1948925053a0a5c14884af095625ec197869f0f4e0b5415f432f95de24c215fc69f04b715b425480af00760cb20fec00917b60ca4492829d052e2f9412d8b29057e0b5442f83fb03f90afe1488297053a002412d8b2908420afc5f2856d17b60e5c0fd80af13422d3c53585a3128215644d78a6d11f62d2453086cb036a1be41ce854b123d0afe15084d717c9096e5f2800917b60a745bd89a1169e29ac269856f14a61a7c14e866f09ee124a12bc689147109162ed8a01180a10fa116ca010cd908461968943128907f62c185f90f520cbc34f80570db907ee29080651196009c19741cf907a0afc49840b59e0e36042a2863d0aba190c4ea40af816a02bc35741b996fe25ba0bccd411a5e10a208ac09b162903ae106880a81c7092c592878f066d017e23d847908ee11f4108820d07ca0cb425084cf00be0e2a06cc1730a5e28d2035c6bf134101a653b833a801301ac00480d90bfa2bb450980eb00d224bc498879280d30a7414b8c1f007a0a4414b829d018a01a4071809b05ee21d426a40e389a2249414b8955092603b407188490fbe0cb2075cb2901b22bb40048a1d142617f40358925053a0a5c60f80eb01ae033c48984ef100a02ac1fd8be909aa0612075c6ad1486291414e82970522128c07580ab037215642a4855102f21e5c08a417994d629d44fd817900ae078c25281d7104a239c2d3833682f30a5c14e8c1f06e2073c04d868905ee0c640bc842a839f24943cf842b162a1a220dcca6311420452075c257078a029402b8729114603aa0c2c991144905e627183ca822b1e6419b40eb904e298a06cc00914862914035829d052e045406c83250a5214bc59481f300aa128c0bc40d980d6002406c8297146603ac035800901b228cc0b981151486291414e8297030a01ac00480d9052e24c44978221182e298a0c2c4a3078a015c0f9855114c6209c25e872881d72ca406480c5126224bc1108a63092203aa0bcc5290a5e07cc02b83c482a71a245ab41518d5a2e9c50084d50d660cb40da891f0112240c575411580d6002406c852b146616e414b80eb925e24c4110817314d6298c4fb8c1111462ae402a815081b3291452185951526054c05581850b722e3c06c892f126208841fd829d052e06e40fb84e912320a445f080eb12320bdc04483cf00c20cb41fd8857022a17842fb88f481d721f407585591342269c3af89a5087e05e42e486910b560e6a0dcc057009a01540bc40d9924a0a7414b80db01b20334271824111820d4c5948b9901ca128c02681fb0dc22fc20c2c595053a0a5c5f08a47052e06e41488297053a0614594892f126208841fd89191522168c22c815301562a4c2ca87d303f6073c5508858839f1f4c4c781cf087e268203cc32d036a) (q (ReplayFast.packedGroup 6 0xe8e54b83a2884b13445c54421835200d45a143af96561e441d74095812a11b2206c5e1059213042db440980aa0dc21f2c6730d250ebe4538b2a872b0b1c24a4181811606021bcc62b0ec10d562d9849e8697033c2ee432f8822264214eca8d14de29aa04cc3f701310a5e26984bf13650a465ba81f283a7394c1ea8642836306c40e9427389a2211a018c49303520d6c01888c4839f0f6405c41b983160cd20cbc03d0ada131c1a5854e82530fec23c897a824f0c7c1aa83be824b1d2453d40ed8316307a06cc4e315fd02d61a086d880c3063c4354059824a047c603402b9596176c5754029805601640eb400f801e0a8426b8919134a00244ef8d41043e002c094899f1b0a18d405a8d770e922a2c5418259053603647648f39001e00a44928ea10542018414b8291053a02b4150800915da065c1fd898f024e03b2030cd8b089e09b43018f6513520182093c32d01ca215c18c83cd174e018c242836706620da40ad8bca81db30145f0859514d103961968bad0369036600783f3096a1aa436488c0816b02d453b8291053a15d460c8297015a249400484f10f92092c1fd8a24816b02d453287990f2e0cda05ac2a1001e135a058cafd128901867468e53119e0e1c72f83ad0f3a3c1c03040ad81662b92054cc1f00cf17cc1fb8a2480cb0c7c076897a80c33a341db89cc801f003c2ca8931125e1624013c22114c5003e14e829717c2003c0138919124a0024278806300ca019c148829d05420a5c0cb8061018a0cb45948063158624bc0e7406188de2fbc42b40278012003c062806700ca249414e8291052e18645f084f1004e1f241258a24804f27844e88b2909e2274c2fe832d08e20ca418c81b5016223cc0e180d917de1adc5228a4306f2262c3ec81bb0ce60cda012c34315f9003e014800909e2249414e829705420184072800f1c7e0f5401288c10ebe06a45f484931d92009c09489df0c5e394c1e1821b07a6267c0058d850c6a02b40128be9001213c403080e50352009c4ef89e113a2124c594832900520a74148829701522bb45d88a33146a0de452f877681530f0c1e980e5035206f418c81f301522bfc610839a815b3ce47508919181a3a3427483b707f602d41968b4681532b2c564845f015a23ca012c025015624940308319053a002414b84f116ae2dfc0588aeb123216e42d8820100f1009605480ab00c20c6414e8291052e2b2c5648c0e801f018418c80e5024e009403080e50632049c14e8291052e07041ca80ab001e09cc19781b8804b0a74148829703520094013892f03e624c44ca81730442104c2d389a712910e5608f8336865f2bb42708491125e02ea139c0a901562dfc6078acb17de16c45758908824f0a7414b87d90fa6265409381a8847b17f413940b1923e2fb2030c39505220a74150829700c2065c19785b90bfa2e3c5f78be1138e0cb405880ad815a08f21cac00909e224941fd897a824f02ac0dc4061865e17f42dc8b8f124a2d9c00484f1053a0a4414b89df07f625ec23e8479024e0cb4030847908fa0cb402c8b1e80c30f040308b1e824f006c133812704c10cbe1fd829d00120a5c49284f108e601c44ef832e824f02b411e8431047d00a62c785f90052249414e8009052e0c9c27884fd17c20fd452e40298b1e2494193800909e20e541d78029035217e449a40298052049a1d7c297053a2494004816d064e271c1fd84f112f50e564ef8008857b0af4308857312710e4620286a4871b145428943878c7e19044528e5e870317bc4ab437f80aa16241df42ff83520bfc4f8435389de028c18f8468867709ec2fa42d782e2304a16ac8851486282a154cd4914e1096e0f8884480f30fdc03c408181021692125cac918410846010802305a9058e011801d02c507ee30d82d683c73a847468e951d5e2d6c14781ed05d221bc32b83a283772ca425186fe832f1f4c15441778ee205dc408880d0fce28320bec571070d05d66cb8dac82a329d44d14127804e0efa071c4dd08ee25ea05dc221133902de36a8b2480130024458815080bf1244227400982a200241948925053a0a5c02f80cd09c62ca425a833b078e04144d28589106e0cb423e816512b61abc071409387e62e7a02fc05f024e05d202fc151134a02ec150800902a224641488297053a024c268805f134a022c0268329124a0a7414b829114ee02dc56183fb124a0a5c4a2832d04222dc45588bef09261f4c59e405f811626942c4834306e2228c58c84e90b22017c558849281770a84004815112320a4414b829d124a024c094899f065216241a1897514ee2c6457e8cbf016e1aec6bb8a8304da02ec013817d07ee113c2ed849100c621445f3417d88ae3b2478389251d420a84004815112320edc7468e5307aa0a4414b829d012638fc6a0821f001604a44cf8d850c6a1d2431e8643075a191c1f782590fe2397c73a89c11d5a3b04463886f0cae0ca44ba8cbf0d762ca40718d8b0c0626a43a981ed115a3c2c790817d145207ea0becf6501c6204c6c588ad0c06181c0f640bb868616241b888a312e213a443e805f09ba0e541e88bf50136022413485df0bc2294405d4175824a0cda05bc7730fde2dac44584ff032d024e1948be30f0a0d0c48c817d07f624c457e89810daa05d459484d10116024c02b81e31682092c357891f016e2512049c34309d2) (ReplayFast.packedGroup 6 0x4cc09b8145036d172e6db800f1b6917262fe845b096d16ee6c5826d103116de1ea87b88ac3364c2adc26d12bd15566bb85b68aa7022c3fd45378f2e2992285ce470a6d097617b825d0f59037e595862901bd027e04f855a89833924283446582e61f5a224c3f912b90f3e2c784e887972a4447643c989822ca203dc0cf00f50e160c7856d0d650b3e1348b5c85471ee42aa88a51cb509ee01981a884f313c4094427194aa29e43a8421581420fe410a425d8136179c13c825c82b326ec4d04113879e13741e44105963a06d2081c319079604144bd40f784f626fc6a0833a81bf2cac06b82e50545018e2f285ed0f59000648c850b0c56155c2b085531736184c30f815900c6142c31586250c3e184c5cd85530ac2155c48c815905c60fcc595865f09c629f404584c30cea1694221844106262b2c1388b2102be037c3ed85c90d72000409380571579037e26183f301162cac0ac82e30b4a19d427187910b5210cc07b80cb0f220b3c32f84c301160fcc271873b0206037c3c88a7d14d6015c36881131446104c19b411389860e145c840df874a10bc224810d0226037c2dd40f788861104481831304e22fbc38f815f08e60c7c35c4063897e2cac59482e307e61e4453e84330b4a235414e8a6b152217541898b290cbe138c03184e300020c7c34c406380c6014c1ba83a480c729f407b8b2907e606a442d846500c6240c4c38a0f094629042e545d582b605522e5c715073117260de83368b77126459b4159965616ec59484c301160fcc3c886750baa015c02680530b961f643ed8abd000221fc35c81a902be056413885c88bab2cac32f85bb165219d4261808b07e6138c3c88127085e08342218441062609c40af86b9037a24bc44145c9865a11022ddcb2b0f2216ea285c50b0f1a1e5419b45b7956a09b44af44e980aa0b9427445b3997e1f742fd45ab8e9e29c22d3c4e3003a0c6404945a588fa11e45c345258a4a0e7455c44878e9e28aa14fc319053d0a960c582a4890313445fe4431840a080451343df8d12120424388f487bb0fdc21840b981720f7c22f40b981720f722ccc51d0fd110c62f884308b2f0cec51545739b1609b42b7cd9315ed07460e889bf1a822b422aec74f1461049631981248a27140428e86350fd2144a122c3f70489014613180508aab39dc4e045519cee2a7a2a7ce770c89152e73a8a9e870f233c1c34549919e398229dc7f1070d14de3f88e6084b336ac12c421f843e360a005c21f0015086e10d8d828a3b086c6c245018436002a27ec7af0c0111fe3d7860288b31ebc6c0427b84f617fa223c27b0c5d07460e885fe8483165c120443b831621da146c28d0c09093e146824e833f17cc27e4161833e05821bcc35706f104a6492812881870d0406141b983722caa0fdc59303f50e2653a8388822b249408a434595ae20fa019c345006510063ea890a86d70344200435588b22caa08dc2e3014a046c396432b86aa2ca215ec4cf0579058e18c8162855710ec15587950f1a0cda155c32b055636dc6a0821f0f6232fc0e8899f0a0208a453d836b126e2b243e1432b887611640908e3f055610ec23f851d14fa29ac195883b0f9220cc42d8863151a1f2419185371356111a29bcb390a5326b44d0451d8346189c16e82b7001e0ab223fc8cd055510ee15581211c7e14b42b6818f0fc2057c4f4822f08fe246418984d10875060e10e8d41043e0dac294818315150aae1558121133a38fa155c51d03220aac3cb8799066d14b66a0821f043a14046da822914f60dac30485288557350410f821d0a0236dc1148a7b0a522a2c0e882ab197d147628e87950f1a0cda28ec121133a38fa092c6350249144e53d8228824b0494114450b94fa29921b5cd850fd104860908d2f0ff2086c28581211a5e1fe410d85130c7a14b4090851306d618f428e452d9aee360c10e87488a17142c31e87e91a5e1fe410d821d1b0914766db8d2f0ff2086c10e8529149e2d3c0c14513824234bc3fc821b043a1402090c1211a82087a16fcd8b04da18da090c00b05be35dc289851d0a160dac31e8db702ea361409042df9b0618d41b5863d1b6e1d240ba863b195609ec4cf426383a218ba090c99f03a21f2465f82df01820adc090418384f622a4655412192320fec268808b01462e9c1258263030609a409045299b0a14a228ecd770a3a0dac35e8db68a5336042a2451d8a260adc6bb85010d7a147406081b88a3b32fc0e8899e8a2b1a5c26645139aee2cac6da836b0a02142c4cf827b1956217c30741759b1609b40ba450b9b16002c13686368a13086c280c00b1b0a18d227fc3f50d510c06180810889fb17f455c44f591ea075a1a6c2cb057616a21a3c34d068d1386549878289830aec49444bd8bc6175224fc501093d12d6669874719a10d1e2618347007a03f2257c9bb17d5100620085dc8027004c59d407d80fa06d2255c0550b2a07d45be88e489530b8c0b98b76894b022c2ed881e85df0bbc27a86e4893f15543fb447f94ea1fba237c5870a750bce1798a1688db22f43b68a1d141911a61f98ba6800f213400344598f222aca0b0c15902c21464285444587ee2cca21bcea103d906de5648a85036e2f5c45f43d984d211f441c429f87b20f22120c241053d10c62ed80150a1a1742214ca551386229430543a38f360e8a061c4c70185))))) (q (q (q (ReplayFast.packedGroup 6 0x3b04463886f1e3e3cc42588f650b5e0214520882f06260544532414d8f920c320a4c9d10a51051e5c081b482031e5c3cc8336810b32ac2238d2f01ee14743a78d41067628c42a285010c6a15cc14d81d31d1a0eb475083b70c8e0fbc6c58d9308ae394c5948f391c7e0f5404284d112da1ee465f8ead1d82231c43786570202163c0b8877d03f22cbc08141019e2e3c7c798860d07fa088c50b85031e5a3c6c78588ad03da1d4c14682f519a6334447484b50e8a0a8414c87430fce307c35b89b1088a0aec0804103865a0bea035c18b032214fa030c061031e0184594806b031206340c887c9069a2ca401e84c714ca0d1c07e830f07110246386860880d701ac04880611eca32ac2238b291d92246449789310442267471f82ab0f7a35046c58d490ede16646a083b71d1a3a8479c874f031618246da83550bba1c3453d8d2f19a614ec3748505075a391c15185070c8e3ab42148ec1086e1a1a030c05700c201ac0818ac90f9202440cf814f07f6138c02b8341022a24bc49888ff004e1a242ca842e820716241ab84e315921f24048819f07f6040c08a8689085d039e3dc8543054501860358b2903fa05242c482090f92092c564805701220fec08a892f12622ae411089cb069a018445e8337028e039c5a4858d065a06d44248aa50142268436f81a7017e26b414e86a1073905263a7806b1d921f247b28cab088e2ca479c8091123224bc4988e8d029a088472989cb133a38fc15583d50c860eb41488149134a1ee4697896d01ee16642b98d4106750a4602b82d683fb01ac0a5414f92021a5c5318797066d053648081fc81231f24048414b95da2e3a0a4cf071d420edc55b40c39d1a0edc4bf40bf93720d1205ac3f7065a2122035c06b123102161fb85cd17a60d4c19880be80d702d434a8cab088e02d40a5814f01ce34bc07b851d1aaa0ab45188545029a334c1ea84571d1a2ca403582ab1c7e015c72983970c863c1c6da83ad14f625b43dc89251d420edc75686491d8202141478d4105223ce478b86550292362c2b0875317f210dc76482e9018621bc65f8f1f0a0a3cc44f1860d0cc20ff41618584855b32ac6a0833a81cf29dc30940b59652015c05a8a930d2e039c0c783f70b12135c21785b116a1039e4508336816b24941fb85f315920edc75082ad1e2e2ca4035803d0e9e115c2688e8d055638fc655844700ae394c1ea86431e0e0eb432380851e720e5c6da837d1a8234bc10e833b0a3a28c42a28a7b12da1ee47568ec1051e19540a48d8b0ac21d4c5fc84371d920ba421880b5068212e44378cbf1e3e3cc430683fd0512285c2818f2d1e363c2c1618661152e14146698cd111d21c34073860903ae227c2ba815f0f8105263e487bf066e05244154397801e19da042c4d70a3202142d8437d94ee2f22061c3ff01850ab65948057124a0a461fb83270b1e175c07182e305da1824217893b16a106be4808a6880d701ac53a8c01029214dc19b40cb8c0e364a035c9191652032c0358ac90d2e2eec0d387c9072e1a8419c8475066d01ae0358b2900ae113c28c85b1010b16242f983f7031e10bc5a482010d3e1114424809b01421a241ad8084834f002433b406b831e015c2c4806b12461a4449381ae80d72ca40c782ad0b12032c286805713b6248c2d08beb124e26e44d68221053a166c254885b034e01ac59c8a3515a6256438288150c71094612882550521032e2c480cb139e1e5c0c8814900ae183c20141af8f8e08840d786a316dd032e59483ff06ae16242618057097221f40c780c7019612441be85628a1b143453a853714ca052419b450d8a1a113a309c83b0f22300a156c2dd0576003c15644e98e6e1cd4292406180ae05cc030407d89d201f2307c5f3086210ba305c4291d2916ae6a485aa8c13062c0c8859a8413015c104842e8ac3362c2b046078e9e28c2301c2630b321d3c2b946018c0220f43e488330292180c19b4605849604522b9ca310ae5180e3e28797154118060a287c8834f069c4eb455194aa15422ffca0b1596236a2fac92712462bba2f8c24b0ba1179657185b68547391c15145318a6214d40f94561946215822f1ca311569071e0e38b888adf35fc2b745dd8e3a32fa2d4c191031616a21d1c5050745175e0b8858f05210dc60c8818f17690a8e2a482a285eb36d42ad4249937a26bc37c839d15022832123c0a30be61bca119ca931141051648c83fb028a12fc11981450992133c5d08201040a134c5f589a109e22892119c2e300ae08cc171805706e108ce2eb81f70b2a298c4508149066d06de0c88232828b05140db869f028e2b240a588d506221a240e18bd10eda0cda0dbc145029601040a382e300ae06dc2eb81f70b2a1e0c03482470d1e0bd4124893f0aea16f22ebc1910467062c4f241b785c6015c1b84145828a24bc4988220828b178c0a282330bad05164f2818b036e0b8c02b81f70b2a2b242ee8b8f15d61ab42fe81448bc7178c10282010bae25145f781148bc7178c49789310441178e2ee82e300ae0dc20dbc1b70bb6175a2eac32709de2d120dbc0570bc617540db45e38baa1776171805713ca062c0fb859514c517562ea85db0baf1a7c41e844105f6023c38683048bab015c1718371831e0dc20dbc2e303222e9c2ed8b730d1207dc2ca819105c629a4602885f158105161c28110826f) (ReplayFast.packedGroup 6 0x88c798860d02ad084675e82c28413199c79741fd8752195a0fdc3a91e4107de437865683db21bc79041e39d5e3b0a0e7cead0c9507367568ec2836f140431a41a79eca19720c6cf650c59055e7b282c4829f29dc122414d8d061a0203ec0cf00f900a61988028828f2d240a340af87e202ba042c5f70109052e17681a68173073c05c41498046169a04ec0cf013905161528b2a822303d427e41038ad61032019c33f09fd0036006803281eb03dc22c405180a229c206eca6d151a29a2063c3ad0c9102fe01184808163001449240af8bfe2832036c4bf15e1006e30d85ed05dd002e2688944800b006c002800b001e155c495405d81ea01b2014c4ff04f5002e00584d70009002e002801b15921f2461082a105320a4c0a5891907f60174002801b0c4e24c4005892f0daa05343e486fb07f62e3c5738add1232052c3b98ac918420a640d1814504921bdc014808b09a202c44ef80c708da104c54081730eba08f41e24029800a006c00586270ee62e3c5738ac9126224bc36a814d04921bdc3e486fb028a1dcc5738ac9126224bc36a814d04922b740578a1d16c61ed45408028815f24c449786d50ee61f24266874080bb2ca404584d100ba0442014c75d0655002e00d82a108ba006c14c8293000a068c05f856d020602bc192862b0c4e1f2448c892f12620fec5c78ae715ba3a342448d8b1a5e1fe43a78ac9184238fc7648f650c2a18847838ea10fba350410e800b0b3218f4014801b05320a4c00281a30ada040c05783250f920cb41fd8ac9184221b2014ccbf15a215cc29d83ad0c8e0fbc0148325065a068c4188a5304620bea014cca9051a052478b858302e226643d3891f01ba00a418e853901c60a1a0a4c4571d1a3b2475082a31c8e3ab476088c7139222b40f681491511040e002814a809f013c0cd40bf803600143158627125e24c45c78ae7017e08840814149952608844d98a6b029a053a081c14d0205031e3e48931125e0cdc37d81450f1e21e2042c2ed09c900a60da8689005210ba00dc355018e2b243e483fb18420214268803d000a15b40c785890686006c233818d0dd9031e3e48005010a1a845648c2107f6006c1a184d1007a15b40c780bf135629d40638149074223e44d8881707260f3434441038f9208840a4829d0a49002e00582de818f00142c48ac90f92021448c83fb184202fc0c78103018e2e3c4cb8ae7036e10bc17182eb05b60bb402b82d30db62c5c42488f908ee11ec2468b4a818f0214261835909c60d0456487c9184200142c4818f002a07340fd84b9018e2cbc0db84910be2019c16d85630ba6055c2b3831f14fd052e00a814a816316241a1801b0c3202c20ebc2090f6d07362b582d0813f2d1c241809e836f0fcc2718b49183e28920d3c5f708dd06265a681b4810b2ca404287c913ca1e6419b4157835212440ab815483071b14523816282ef09bc17b40d18c52024205ac9d1135a268204fc20507be12ca048c4e3068224b2042c7c50f2e2792030c0d1013d0126024841c8037026c23e8848800b1f2400d883d0b52018400d8a99000a0fcc2718c1f015228942fe8b8e80c3051c0424005803620f43e486b5036e024460f81471542218c03080050f920c8c1968aa110c605345648c210b460fec512886d109213c4052872b0e6e15f42744005907a1f2435a81b7183e0cb42f983f7015202d443684f1014a026c39581b50e6e001456484a30ee205dc3f986e71341051e597859514c502463cb8799066d02163cb8799066d006e0d381891652006c0e683410f920d64261834d007a02141c48a6480372f9472981a7031636d43e48b290b5220ec0e6818314f61ef410e874f195634bc6a0833b0ac22b8c29681d31b16272c76483b71e723a845648457184230043a983d509a200f4783854b15d23ab43238ec107de231c437865701222ca401e8d4119561d3c00d801d009a0f4c09d85d715523c5c65f83a28123051c7b289190121051e0a380231581069e0e687c913962ca41a68ac91842134401e81a716522f3c045800f01fd069e0eb8b8f034d075e5948c01007a13441a68c1f03ae051e05a809b028d075e5978411183107363cc8797066d069e5318a65142607340a8419f86320842081c4c307e610c4102820117de2dc4081418d89b62d320a7c9af0fcd03f637a8a9c80c3180407e879115662ca403087c91076194c594808b0791040e2d381b481fb2ca41638b29007a0184263805702060d04353814f031203f45da84e3063e0efc2ca8a62829f01840818b29007a015c3e48ac9184210c40eb8411085d040e0308b29007a015c3e4819115923084218842f03ae165426a4101807a2f52048c94d0871021659484c7061e03f2030cb29010a1e44559800f09a20184045803d052603fa042cec919562ca402b8f391d4234bc3a780f702022ed472989191d1a0edc7838457133a38fc6a0818305560f5419d8643075a191c042818b01221ef43048db519a6362c2b982e30bba1ba4282896d0bae1d4c2db8a971e2e078a042cec91e0e24641db8ea11d1a2ca4080899d05562ed472983d50c860eb432383ef195634bc6a0833b09a200f40c18e3f00c2115c56483fb0f920d344d580f70e9e015c79c80850f920d34576882b14c62ef414c8595015a2f8408181f6810b15cc351829112da3c5c3dc86551d5a)) (q (ReplayFast.packedGroup 6 0x32a4106437b9aee32a42238d41049235fc0aa835686371d7c017419d94ee067202dc341064e138c3e7805b0635013e069804e815b179405682a286eb267453a83150f2e0cda126c269036905b6288816c8203062c080875f0841065659582b503160b943f5416d82da0652106c65b049a02b60568e5282cf2ca42c78afd064e044c402848507f60f441bd837511aa11ec196820d0506059c5ab423183160ad407285df0bc208c45fb43559a820d52179cf0708ae0bca1ccc0491e2d092e0a48785049618142188b1e872f2b3c1be4389800a2caa1becea1076e1cba1b3cca9165232fc3ee847e85db350417643578e9e15521aac74f0b2d030e75080c2869b17e42c0832700b62892184cdb50c560c220c3c165030d0d1e0818583031e2d241f984e3064e05c44bd80930ca214f40c34345899a0b5c19b404980aa0b94277818b079e0124298894a867f13bc48a8a2486472ca40ac803193a227843838137165226ec56482d50d82128c01889310656212c429867b074223e41918a0a866b26841fd8764864b2b243e1403180622ca2191c87f0e3500c63618030863b0b9c5824049831601220f2cea1076e079218ac79914c90c363318b8486170edc231418782ba061a11cc23908822c2c21e42fb856a0bea184cdb50b9624aa055c0ab09550bee007896485eb00244b241f9840a01340fc40218032008216bc76b05ad0bbe51f8a4104de1d6a010c0210d8e2de44ee40df882a105c59581a101bd0bb60aa8486810b161c04242e993b22caa170c2b51812261216fc2dd0dc10b6e595875f0ead0b5e3c6840085a735dc6c5826d090e260a168c73315290b1616e84ba805f0cc401742c3856a062c0ee41b983722caa15dcb2907321ce41ec42698bf20b740b8826914ad0ace1b3839085572cac3e886710fa6217c34e889e81b7062c1a0805301b61c82152cb2b169e098211ec9bb04790a865ee88f0850f0f4c1e3427194fa2f0a130c7d3105508f6594892f100a0e64388870f0dd62c4a0fdc2e1076e08420dcc2b50371012e0258b2a83df0fdc07241db93fa03920ebc92f12621e220e5c21b036d0696165884303b504be097891082f706d41968bae82df3c2c33481fb017d055665485b3165104a61368af6823309c474a40fb88ae3cb205fcf31054102d66bb874f145609b44c140b19e1a07ea056c3bd1c7d021e22b81f680631cc42a34029923200a456480b116560b7401887c3010e008400c847d013601dc2688ab104f605ac1304031815a02c459582dd0316307c5a481b5017e02b40588b2b05ba062c60f8b49036a00c47298925063235040cc8ec90b1200a456487c31b16115c1db8ea11d1a3c1c3a78db7026e0c5407d8f17016a34bc10e87f90b32144c53d81ef075a191c1f7812909de0d9465f8cab0dd214142f2879b023102fe1a180be82331cbc74a88c71d52263445782a8816b29d4564818b113205ec3b98b6310fe1f343e5890d147e2904156851b016a19f45488b410616075a018c31901622cac16e858900ee0fec09483b107761644018823d061103ee03b82dd0eaa232c57a8a4701f623e42a0815f02aa00c2056ce8d015a0f541598e5300520aac32183ad01622cac71f8f3908ae2b243e189251e0e0aec08c82dd031605c40d284d100ee02fc0b183110662148c523815102dd06963448b5682333c5c0d28d2f0ff20f547298b2b031636dc10e811916560b743f541198b323b2415240ad8566394c79c845700522b243e189251d1a3c1c0588b2b05ba062c3a78db714ea04dc3c1899d05aa2edc6a08c1f0e7a06d419683e70632052476480ad124a0c643c28ac901622cac16e82bb031605c46098a19175625ac10183fb0252176418980e309da0e7c57d81cb02320a1a056cf170252069427783651a5e087465f8cab0ff22b4437486030a262b8c2f2838715d202b2159c0b116560b740c589f5127e307c2ba843b09a20c440a842ad94ee2cc2154cf311e163c6c15042a5961202b2150c1f7091d012610282e5009102b675083b701590a4e043847d088508f62ab836e82f729f45438b63159205ea0d2cb3f0f2a2cfc3c6833682f72ae40bd89311426146c535419d8a362992080c2e5182903ae189877315922c32056c6470479027e0ab8222805300a42df80b116560aec2ec402981622cac0758629015a00a40c582bb05ba167430e861115b617cc0f089db09e20b740c5891d183e04041018207040a027a080c2dd007a0aec0c580fd16ae0c4c0b589ed092503ae0588b2b05761762056c0b100522b240758b2b09a20af41fb82bb0316189c30e85af02022dc42ba8a69033a165405640eb81622cac15d85d8815b0a540568be110ca03aa0cec3f71656062c15d81010ae200f415e82b308a20b9c12d81f106260bec54e4029816224dc014891b0e32245a014c0b1165600a416e89370b7e22040d28a7714c902ce2c98292805302c449b88f101622cac3b98ac9161a0c4c03b82dd006600a40d0816b0d36067440d80b30b5e111214ec86713c20f2a14cc20d10160cb2075c3f7108a03ac222429385ce266a148c1f10996110a060c0c1066909d679c860c82ef09d40bb428d9e6213ea137c85d10ce2ce20cecb2b033a220211ec3ef047909263a782a880a31d3c02841ed92a607b211ec72f0479091678581ec847b195446381a7131a) (q (ReplayFast.packedGroup 6 0x362c65f8b290fba01443858af71b6e257c5958141090e260c1e283d5028a03f47298a110aa20df40e5829b070e0edc75083571d92231c17881d7152e08bc75488af010e030c48c40d981b23a3448c40d9876e05147648ea11b6e00c41368d771b162cac0a08487130603f40c582dd02fa2a5c71f80d881fb2a4c48c833914c624fc0c8814e81bf00c42ed82cf181603f206cc0311aee362c6548d2f01ee1c2c136836714f2111c10d817515ee0a8c4c181ff0616072c14d853b07fa231c178830d0cc204da06bcbb50f2e1e64245406991560bac37082f709de015443e89fd17ba15fc2c981eb096e01a44ff803a8037006c1ed80d8812f0164119821680c7015459582dd01be18a41a084eb01ae006c56a814d0b3e13141e18b2d055e0f4c0b28063012d05362ca88f0828335040aa412f9952350412440d980aa0d0417585f3048e067c37080d9096e15fc097803a81fb3c1c07e41378cca021a087c98d0422044a07ec2451e2e044a018c031124900ee1e9803b154d02766c58d2f0e9e1412018c00500610266397824a806300c4492407d863e0c6403e81a8806302741928031165613bc01680990b7e16d4051834b0d920bfa04cc411165500c6492809d064a2cac04c86291d92184430e83f7076e3a846548447197e2ca43ee80510a3a06dc6db8919126216bc2df85b51d1a04dc6a08d2f03161d3c07a86e914f602b414d837d070e231c59182f107aa00cc0188b2b013218a404e8931026e246456483f7128203f2018c03104163c5c193858f14020e340878538826f24bc38c40af8aa20df2003c7731652213c09981350cfe1ccc0dd8305135e134c04780af147e29041d0826f0282112c0034099926224bc38c89191d1a0edc75081f51b6e1d3c6548cbf16521f7402884470a3a35040aa82b114f606dc14d81d316463c1c1ea8e531656062c0188e3f12da1ee41be828f1a5e04dc595809d03162b2448c83f70bde163c0598a01013203f4291852f0992058c0fc8230826f1ba478b820a80632b245948a7505aa04dc4dd8031035a0564251832b0596067c471814c8417394c78383b71d4238fc3a88a051d5207944c68113115e051476441f5813a2b2448c83f7165627d414b80fc82ef1ccc348880682cb0bdc0bb816500c6082c5ab81f50b2a129a0bbc2f702ca05dc12f40cf89de033c3af8331063e0a1c1f0409d813a2492191cb29136a17141f8424b87de231c20a409d9656062c04e82dd03d32b2453a81ad06460b2c3d0824a835b2ca44dd87070e0105f62f98b290f0630045db80ed0152289c1b2409d813a29dc5e1409d9c7e36dc65484471a5e1d3c07b859914f6051476489191d1a0274463837d054615846a0833a813b0fec6548d2f01ee36dc3a78d410676158459582dd01da111c2898e3f0b3229ec29d83b71d4202740a289191d1a2c8c764864f0316362c0be8399082d05f67468ec907aa1d3c6548b29197e1f7428281cc813b2ca41ea81451d9236dc65484471a5e03dc2cc8a7b0e9e38fc6c587dd013a32fc0f4850b02fa231c1be855109823504282417d879e027659582bd0be60fdc0c583530fca00b40fb886d0ebe104c0d4803b07a611dc23d81ad0c3a027459b842d084e05f21e7c145079e24647468ec91b6e32a42238d2f01ee144c71f859914f614ec1ea8ea1076e394c4b683570c9e2ca43ee874f1b1632fc0f48751140a3aa44578d410a0a2a5c0618086879f2cac0a28919127e062c0a7833881f70edc45780c3079603ec20041139e0e115c205408781623c1c22b808702250cfe1be81e483ef0fdc2f9833e813f3c1c22b81f7048a027a089c3cf0792044a20ec8af05e2106654d8659034e088c0ab8457079d07fe260860a83db115c1e287b9039e1cbc46382f10caa069c1118157079e2a6c0f688ae839b3c1c75083c50f72073c1f781cd03db3aa450284c1142238fc7298a75127d073622b8f071d42073446381f7082e069c78b822303fe055c24481ed079d105e7838457082b26340fb809e88270d4c384409f834e0f3c04f441185ba012a206c3c91e5907a60f480510ac200146db440b8e9a100e79684018cb209d420042d9876e0b621dfc791162105a6344858f085e2cbc02b8168875b2cac4d240cb80a2032a14cc58f15fa100c1e6891901c9044e1d68f2d077e088a087c58f064e044c0c583311232020c42b8be708f611dc14c86b3021e0a0a089cafd0226100c5b083cd123208c2201c58f15fa1064196891900a6108a200c3bf075a088a0c9c19303510ff61db80c687db142c15185511d1a1d444da89b31ca5093e6a0874f07c508ae127849f1c9208aa164c4cf0592230a1f3c40b116909861308b2a8327064c13e4249888e09221efc2630b5509d67998274831b3cc40c643d19e620ff21e7cf3104e90f2e7868f1a87933c2c33443c59c9215221dfcf391435069e79c81a6875b3ce430b41cf875a073a1abcae90c8d0b662a7864881eb03d42a242b194621512117ca551d2d06860d08356835b0ac459541a180a2157207ec18b0bb62e9c5b98671140203943448c09007603f411783ec802706ac0d6875f002501ee15a807b120e224a030c0d500c206a2017c1a1005d07fe0b8858f03fd0ac615882d8869710141a5416982d206d21d4c62b05f50dae1b586cc874711a4072439d810608e2106cb290fba) (ReplayFast.packedGroup 6 0xf5401d805b0062006c6bb8d8b025e1c2c1368ca9088e086c0ba8af7005e394c1ea8d2f0082018c0cf84ef05c2056c0308033063e019423e822c80c736d44af891915c63a343dc837d03ca281450883551305016e764891906ea231c71f8e8d072d00ee1368db7028a257c7648ae3118e0df43dc8e8d123100be017805904660cda017c03100822a4c49f8371180a016c6bb8d8b025e1c2c1368ca91a5e0d5453c8447043605d457b81cb0536138471f853b028a01d200dc01b14ee2f14020801b13ea00c41d682eb0dc213e401783d51952111c6bb821b02ea072c1368d8b1a8209243858af70536074c72987031e2e0edc7508db712be2b8c054803b003627d4729803104da32a42238d77043605d46c58d4104921c2c57b8db712be2b8c0e5829b03a602a402083ad07aa1c0c78b84bf06820fcc0318685000238fc3a8855106fa0bc420b403b9d92075c3278e3f0ea210644578ea900762812017c0a30be61f941a981f7019e00ba01dce8d1231006e00d8ec91952111c0188d77043605d40e5826d1b1634bc07b870b15ee0a6c02087031e2e0edc75080af1ca6074c1ea803b012e0dd448c8e3f1d1a25b43dc80c70c9e1064457835500d1025e01d8041015e32a422380311aee086c0ba81cb04da362c69780f70e162bdc14d81d31ca6006c76487031e2e36dc4af8ae30152193c20b406982323aa201dc041015e13bc02a83d51952111c0188d77043605d40e5826d1b1634bc07b870b15ee0a6c0e98e5300363b243a787031e2e028c1db8ea105d6115c2f983f70fca091c4b986e1095a04c401d80d706ea01a471f8919066225b474684f9042a0d5c6a083551b6a042c32781b3012e0f2c54d840281af2cac06781b8815f006c7648ca9088e00c46bb821b02ea072c1368d8b1a5e03dc3858af7053601043818f17152624fc2708371180a38fc1aa853b14f2142c054864f00b6105a03acec900821c0c78b83b71d4209b46db898307aa07b448c8e8c80b71c0c17585f307ee25cc560817308f21da200dc04109ce0bac00d80751c7d006e02d83d51952111c0188d77043605d40e5826d1b1634bc07b870b15ee0a6c0e98e5300360edc750896d06ae0bc41be85510ea20d5453c405b828a016411983368037006c1f980410e063c5c49f8371180a016c20b401b8082006c3818f17082d01d63c18c0115f212ac0c8831f02d60daa02dc5f315bd0106018826d1952111c6bb821b02ea362c5948cbf0fba01443858af70282121c53c8041124a016c03a8a77178a051203acec903ae0f544638e3f07da0df202dc9250e9e34bc02080311aee362c6548cbf16521f74028870b04da05042438a79088e086c0ba8af700b6394c1ea8ae31a820afc508855106fa07945028e8d1231016e3a78d2f008200c46bb8d8b195232fc59487dd00a21c2c1368141090e29e4223821b02ea2bdc27089191c7e350474682bf054607fc19f4041924a01040188d771b1632a465f8b290fba0144385826d0282121c53c8447043605d457b807513ea394c57183d503960a6c1c380a905e20df43dc8e8d123101064928031008201d44fa83d51ca62ca46bb8d8b195232fc3ee80510e1609b40a0848714f23a841db809f015e010403a89f5075a0b7c06b858f00b5035e78b8416815f3b240eb88af1c7e3aa43a88a051d1a246203ac92501b201d4018826d1952111c6bb821b02ea362c65f8b290fba01443858af703960a6c0a0848714f20e1c1ea80d700ea0f543a78d2f006209b465484471aee086c0ba8d8b197e2ca43ee80510e162bdc0e5829b0282121c53c838709c2394c6a08ae3057e02a450880af05e1035e71f850b01520bc41be87b90aa23a343a880d71ca5036603a803104da32a42238d77043605d46c58cbf16521f74028870b15ee072c14d8141090e29e41c38db7028a260c76483c50c9e2494054cea1076e0f541ab4075924a03643a78d2f006235dc6c58ca9197e2ca43ee80510e1609b40208141090e29e475083b70152010406f84e302920d040b8858f0bf20c9c3e78787086223dc05081870a4600cc3678a5b00e9037e78b841681533b241ba8e3f12323a340548ea9115e027a06cc925006205147648d771b160504243826d1b6e260c5958a0107aa062c16e803104da32a42238d77043605d46c58cbf16521f74028870b15ee072c14d80410282121c53c8387039a3a3448c40a983fe35042f4409780a21c2c53c8e3f130607fc50f830c808324940208ec9006209b465484471aee086c0ba8d8b197e2ca43ee80510e162bdc0e5829b01b205042438a79070e0edc75083d5026e36d44c183c506ae0dd45f283ad1c7e2a5c7298d2f1a820fb4260822f0e9e188c1be81e51d520bc44578086808303640208a75062a14dc19b40418062036409b8d4104da32a42238d77043605d46c58cbf16521f74028870b15ee05042438a791b6a260c1e283d5075a01047298a110aa20df469785f30042052410784e30682072c14d8387076e3a841ab8e3f152e08bc0f28ea905e207ec06f849d08b60b2c35a8aae808317cc21884e302920d0425f803100420fdc2ed8b291526277c49f84e1012e0dc426a8c0502d216f40c28725015208e402081c50d6a023c1828aad112e128a09bc0d9001e085449585bf01fb00cc364842081b300c406c826d1952111c6bb821b02ea)))) (q (q (ReplayFast.packedGroup 6 0x7cc29a871680c72ca40008919005e24fc4ef82971366106c2ba8c0505a20fec1968049087e23540af8acb17a1016669780310046246465484471aee086c09787491b6e29ec594802f06823a3465f81410fba0684056837d076e3a84092838716463b2446382f107aa027c4578ea9140a093c508404983aa1fb41b183690425008e018802f1232176c1a083f7000219c40538049134a1f4c42f806b00460164198815b113e1a2403184cf174d0126018802f1232176c1fb80a706822cac15e80490316018c0328a771785019602c8a390661018e2ed8207040a080c344843f174e26842648b07154901662ed808317ce1acc1b082b2809717943a881cf140a3aa40f188b7083900be025802f0045012e01780498062238459540239652008c00f80010c7628040ae8689055500be0178a77178501062ed83f703b500be0178001009200ac02c8b29005e012c02a804100ca12bc03183d3132213bc1e1859509a9018e01784ef00c5016620383fb126224bc1108bf318020154277805903b5018e020802f00aa27f40318049000200ac0f740658082018c017805500620004024802b09d60ffc05382f707861e1401784eb00aa01040188001009200ac03183ff014e0bdc1e1859500da06d44c884d48083012c024804080c7012c4874059865e2bf2025c001009200ac01783f70096015427789fd123203941e98afd17ba1e144c884d480970fdc000802b15262fcc26a81910d66012c1198059042d012e072843f0ec60c4429981831341012649280491952111c0188d77043634bc07b87491b6e29ec09281d31ca600bc75083b70e9e175478b804b12323a345918063032a00ba031cec91a820cec03085e506fa231c1788416809713bc02a89fd16560b9427c802d0bb60af402583f70c3a2d841e3831f035201ec12b4049924a24647468ca9088e00c46bb821b1a5e03dc3a48db714f60494595802f1d4213e41db874f09c238fc29d819516463b240318d4106760184151837d118e0bc40248f17082d012602483f50201018e277818b127e301400085db07ee053c1c080e503062682030c5e30ab500be017892480770644602402f805e29dc5e1402f9d4200bc78b8ca9088e00c46bb821b197e2ca43ee80510e9200040e58d2f022200ec48c8e8d054a0edc1ea8d4102f22a3c3a7818b04b23c1c14d83871646016c76480ad07de0df4463809f115e3aa45028061005e3c5c270893f052e15d46028a61049901867298751142238fc1f183751b6d016e2c78327097e0fcc06d846909c623dc038808908fa0f9c29585351562064a01dc02f1e2e00ec2ed83f706420e3414c402f805e2492020ca930be900be0178a77178500be0178b290fba32fc0188ca91a5e246474680411ca6016c0208e53123200bc59487dd197e00c465481791952111c0188d77043632fc59487dd00a21d240e58d2f02222a3c12c829b07aa3a341db8ea1070e1794591837d1e0e0a3c20b81e5140a1d440a28e3f14ea0c5429b833680b705e47648ca916521f7465f80311aee04441db8ea1088e086c028874903962a3c12c829b070e1794591837d118e0bc420b404187aa24647468d2f076e00bc7508ca9088e00c46bb821b197e2ca43ee80510e92072c02d83f312320004020802b0289016e7648be5077a36dc71f817914f608a4127853b03d900be6548447006235dc10d8cbf16521f740288749005e26946db8a7b06f6072c1148387076e3a841ea89f51ca62b8c1ab83f70bb6016c0178b2910aa000414e8a77167e1e8c3d2832280b73a3405385e505ee0df402d8ec9118e0bc401885db07ee029c17b805b1d923a344fa8e53076e0f5475081d71c7e1d445028ea9115e2a6c089405b87ee176c25f83a3009a0a82017c3b707aa3a846548447006235dc10d8cbf16521f740288749039634bc01d8e5300b6246474680611b6a29ec1148179005e093c0e985e5140a2c8c1be8ea903ca0bc403289191d1a00ec7298b29195234bc0188cbf0fba01846da8179088e35dc10d80510e9229ec2f2837d1d420edc0e5822903a62c8c1ea802f140a07941788ea9049e138c0318f070cc2043a032cec9115e0dd454d8a9701f5018648c8e8d00b600ec7298ca916521f7465f80311aee34bc08883b71d42111c10d80510e92072c0308ec902f22a3c12c829b03a61794591837d118e0bc40308ec91d1a0edc1ea8ea106ea38fc3a88a051d5222bc54d811280c72a5c3c28afd00cd018600780d080b732a422380311aee086c65f8b290fba01443a48db714f600ec7298d2f02f2246474685e506fa072c11481d3076e3a841ea8ae306ae016c6548447006235dc10d8cbf16521f7402887491b6e29ec01d8e5302f2246474685e506fa176c1fb81cb0452074c1db8ea107aa2b8c1ab84bf07463c1c147820b0f0a2bf202dcec9118e0bc41278a11140a3aa44578a9b022500ee1fb85db12320a5c49f84e100750106270893f052e00ee2ba8ba713220392017cb29195234bc0188cbf0fba05e41278a108037176c14b8ba701c90006492802f14ee2f140188041005e27d41d683d51ca609b465484471aee086c0ba8d8b025e1c2c57b801b1b6e257c57189191d1a16dc1be88c703ca3b2450284bf06820fcc3428751000238fa017c03104da32a42238d77043605d46c5812f0e162bdc00d802f1ca6) (q (ReplayFast.packedGroup 6 0x111c594800700460e246bb821b02ea072c6da8a7b053609b46c58d2f01ee1c2c4af83871d42246474683b716461d3c22b8cbf111a1f742dd83c501ce1cbc0208919076e3a840118db51952111c5948007071235dc10d817514f609b46c58d2f01ee1c2c4af8e8d0e9e22342dd83c501ce1cbc3ee8cbf03960a6c1c38b2300020e142b68b2b010a12fc081846908be3c1c147804909360b0401887db0dc20b8c6a0822b00961f644ef86db0d2e0cda025c6f30bf2179c78b83eb140a3aa40f280130422198450f8e3f125e2e8a024c001070a246425f846908be0fcc4ef8b2900462cac1d181b515962d7c0e1809b02f600842fe85f918421f6419b86970e4e0b8c41186af07ca1192020cec9077a231c71f82f103fe3aa44578041143e030a020c1fd016206341118157051a3c1c206403185961ad4370402f800215b41c284bf131e1b8c24d83a2804f03941fd4023804600bc458802f123200041c28a01065a009c57687d307f6263c0728311174e149c4a040279952111c59487dd197e014428e802f000a35dc3a485091a5e04443a781290536246400083b71d1a003c7838ea11b1609b41d4892b06ce3b241de8a791c7e0e1c0568b2306fa0fbc4638027115e3aa40ff8d41057d00be0178041165200bc48c8001070a280415a80310c560d7c19680010ada277c5948589000e0d0c14b89b3085626f44d783fb16d20bbc0728313159620bc1a789b10d2e29644734031940200041c2832d056a15b4594802f13be0b4448c8aed0b120d0c26b829709ee01245008aed00020d0c02d8469006101261de89b3085626f44d783fb16d200c40da82ef01ca0c4c193816d0a560254565894f105d00be01783b71b6e32a42238b290fba32fc028851d02ea29ec16e851300023c1c7508d2f0e9e051428f8919111a158476483bd1d1a0e1c71f80ad16460df41f788c7004e22bc75481ff1a820272020cb2905ae145419b403180020e145008a93036a070c183402f952624c449782ac804f0004594835f0c2a18ac31082dd0ada0e1400380131e2e266416289410abe2e32011c2dd01da00045a4832d0b12063c0518b1b009e13bc224807d08e1007e4578f170025006e783874c80272a6c78384570551001e00080150002001c48c85db003e004c00380010036145c28c88b105b5007e4ba834309de162418c8afd03de007c0008343031e0bac40e401b8046246400980071162006a011c3430001006e2ed83f70ba217ac25e800116561d5c0d180d305d2234c15c80230ac615e400d80f080470fdc2ed80010aca128400dc1f109be13244b08ba7005d004e48c83f70bb6001c000838506a2063c00280a7002625d41a184ef00aa135c18c8041108214643448bcd06ee0dcc01a83911575004e00d8012800f008c5948013075e009c48c804b16520ebc00085170a32259c1fb85db0686162457e81a30b72012459482d7075e00041fb85db0686162457e829d14ee04cc09a867f0e66014c2788aa500f200c44de800711c1014e5948177066d012602984f1154a01e44c581c505ae2ca402481430e6200c433c833680932ca402483ae80a72ca41d783f70bb6268421f80490da61d64398872b05c6237a025c3f70bb600041a1858915fa0c740d18b290ac612f431d85650ad20ba43d68b3703e221f426e84c900a62c74017404994ee1adc5b188e080631ecc0dd832b011e0b2c428402f901e05840f740279652145416b83368047004c01185b10b72170c000856d070a19c424d801b123207bc21f832d0632067c19a402389ae000200dc0010ada0e1448c83f70ce2126c00d401380022ca42f980231496091c0138919089e145c01780130f222aac557402f87ee00042f98a4b048e009c002826501460bac13580210aee0e14017856d05920cb44ee84ad099203c42e384f311ea017448840278be61eec16d8225081e145c2e8401381460004009834b063607da011c5f3004e008448c8023165210cc557402399522ca43ee8cbf00a2111c6da85130a3a1fa453d826d1b162cac0028d770e16257c1c38ea11d1a0edc591800107ba3c5c22b8f071a5e1d3c01784bf1d9202b41f783d506fa195414b8d41118e394c1158631131a2814061830d07920824011402f8002063c2b6838507ee176c5d3839d0d12280c02f402780020b7417d851e80470a3417983d1051100064928ca9088e00c46bb821b004604bc3a4800112323a34017845703962ca475083b700922bac06e89a50b4624c44978abf1a8234bc11080270f161d3c19d834118022a4472985e31d9238fc22683d5025218f429d896d1e0e2c8c3dc83ef06fa231c20a809f1e2e22bc2ea8ea9197e28140bc875080932cac0c5804914ee2f0a024c02f165600c4011891900b213e419883411d920f5465484471aee086c09787491b6e29ec09283b71d423a3469782b50e9e056c1b68e3f0a76012c017891909f20cc40ad82b5140224fc2ba804907f5012e72985d51e2e012c6a0833b00c1016601783411d920f546548447006235dc10d8023025e1d246db8a7b024a24641db8ea11d1a2ca465f81410fba06841c380ad16460df446382f100b227d40eb8e531c7e1d445028ea9115e027a02ccb2900020a7401783411656280415a80591ca62a4c1da83b307560ec449f89b300c60a1460289af07f60b8c42e832d08e6) (ReplayFast.packedGroup 6 0x299453487670a36350410e8931125e0884002851b009634bc7508919076e3a346db805b1aee087c092874914f6074c59180751d920014439808b056e394c3a7823700ca3c1c5658cbf10420fbc56885e30ab617941be802f118e2ee404f8a0f003e0c4c01685bb00b20cb42688b6880f7001402c82de809329dc02440798e32012203ac18b000a0de415b882d14ca24bc4988221028901c6002805b164d01b617c827280d7177c11d8117088101a607c855280cf0c641eb848480cb0adc06040638bfa2bb4010405f891a076202ec2b705ea0dba027c26d1b1635dc131821b02ea013a004c1ab001205ac2ab827c801306ac15b86d713be00241b7405980b22cac0c5805916560adc24b8bc31401016e014803480b300d43e9802901162bb44c787d310be0164133815d0469016616582b70b59015671f83d50242190a029c0b3023a162a028cad10bf634bc05b8caa80373a840e7837d051e231c05a801b005a007a027c1d10add006e54d8659034e006c111404b806e08141614049858e15d401e868a808706444ce404187160bdc0ae8809036208fa01ac925000900c62f288a50f7100be5918098805b28441ea8a048037055c00d8274804f0b8c14a828b0e4e1bbc3354003824600e41e98002804709541298848803f3a841db89f88027022c12d85df0521001e1dd83b912f5001600280071656004c57687d307f60004011858906862bf42778b1d1232263c0728055165215b40c7820102ba06941d340078002004c011800500aa0b945d884ef06860dfc194888f15da001c51984f9063e00b415a81a902b6236400f80010046001427783431082188430a827e803f02ac26b40078026001c19240138046000400284ef068621041bf8589163a2bf448c82eb13ba1b842fb8461036a03941ec812b0bc20972002c457003e0014027801e800b008c01789191ca63a346548447197e2ca43ee80510a3a00146bb87491b6a29ec003837b0bca0df41ea81250c862b8c0548843086a1d3c6a081550b76284450281e505e23a8475483b71e0e009c011802f000224640038b29108610d47508e8d07aa394c00287dd1b6a0dec6bb874f1a8205542dd8a11140a3aa46548447197e014428e874914f617941be81e5024a190c57180a905e20edc0c7858906862bf40cf83471e2e004c1088661152e26ec1df82bb0311009e76488af048a02fc1e480c3047a2a5a00fc0231ca6001c595801f12323a346db8ca9088e32fc59487dd00a214741928d770e9229ec1bd85e506fa009c76488c7076e3a841ea81250c862c8c783828f000216241a18afd005e2384018836507f60d14512805704a100c60038023076e00042c4802f06860f547298ea11c7e1d445028ea9115e004c78b8bab04d20102013cb2b006a000200fc1451d92008c7298b2b12323a346db8ca9088e32fc59487dd00a214740ba8a7b0e9e35040aa85610bca0df44638f07076e3a841ea85130c862c8c1f78001056a1eec30a862105be362c003818f08ae0d0c00f802f14ee2cac16e891905be008c59480010b120d0c57e856d1592213c075817f120a2d8c2518a470086058c3f180270b92263a00fcd7705da16ec00f402f8002008c2c4834315fa15b4024867109362bb448c80310fa6217c4c783fb01ca10fc01783cd063212144d040319656000415a87bb0c2a188400380231ca60d0c02489191d1a32a46978b290fba32fc1928d770222111c028851d01ea04a46db81790bca0df40258ec9118e3a841db85090536074c5918f07051e15b446b8457031e0f541278a8f003f28440188a0502ce3aa400f404b8002008c2c4834315fa15b459588d7065a063c271819f02060fcc25f862b036a13dc048851f0932292417482e70f5a079c1d2404980923b240118e5304da32a465f8b291a5e22343ee8d8b0196012c0028d7706ce29e422380510a3a03d43a7857315c63c1c284829b03a602a41f789191d1a17941be88c7000e115c1db83d51d42013c6da85bb142228146a08ea9041a22bc061816e809f000400782fb042a155c07e404b80923b240118e53165232a4697888d197e1f74028874f1b6e1584223851d01ea15cc59589191d1a17941be88c71e0e142414d81d315c602a41f7800705be115c6c583b700020d0c1ea8ea10096012476480231ca62ca46548d2f111a32fc3ee80510e9e36dc2b084470a3a03d42b98b2b12323a342f2837d118e3c1c284829b03a62b8c05483ef00020b7416f84571b16063c0f480311a8227ba025cd7706ce16ec0188a1106ca28141fd8ea9069a007a024cb290fba32fc654844700a2147469780f50a1222343a785730536008c0e98e5300020c242b08ae301520f540a2800505a628442a8837d1e0e0a3c6c58d77000e09b41db8ea11a820d1c3188f17045e3aa40f28013042219847468918806b0ea40a240319e0e3a341db826d000215b4011834307aa394c0038ea11c7e2f643a8832d140a3aa44578245002602fc78b83c9069221840618a971306172c10a81a9006a066c43a839f05ee026c235402380460a940118b2b116200c2020c2f7038d00c61fd891900020e1401882eb0dc2063c024804b0082134c19c404b974e06d407283d9025a17845d0840880930cb4436404180620bac48c8001070a12fc06a84690dc22efc19681b502d613dc12040319952))) (q (ReplayFast.packedGroup 6 0xc595802680230fe4000800b00062cac06280a101010036005803900062caa005c001002a002c0ae86fc8017000400a84a50022005c163800b16561154249833305c600542ed82c7007a022c2688011094a124c08480730032004c17b8421001a10142e7880f00d6029408d8107067a1ca402b828309e215fc22983c0802f062c5958003001d002e0078003924a000c00589a5000a005c3cb8799066d005e1ac800b007a29942ba8017061e306a00bc9c50cea06a2001cec90056005c48c8925000a0fec2688ba7011624c44978221000600942c4818f0d462d3402981b517de0452001c02b126224bc11080170d46000c01d86e08007350400b8919124a00141fd84d1174e3c1c01e82c7126224bc1108ea11d1a1d3c72980030276016c136899d00aa0edc04584d11aee06f453287190aea054469789c5061e06a402e8077014232fc468801d0a42013c57180311e2e115c0174003866e07040018aed04c2263c03b807080072694783803500b635dc10e87491a5e001409d826d133a015471f8d41058e0f543a78d8b007e1c2c1028147009a2bdc001818b0bae25b465f8db5003a3c5c3dc8ad10035005e02d8919124a00141fd84d1174e3c1c01e82c7011624c449782211d1a0f546bb874f1ca61f4c5518b6d06ba362c09d81bd04da005c4ce871914ca298c71f80551a5e08742ba804902a2350401a87490e1627140af8313061e2bdc0d48a0900ba25b403b8bb9197e1ee46da801d15a2006a00bc4d107f6016c045806b174e009402981b5065a25f42f0802107b200dc0af85f702722c3400b402b808a002c0208925000a13445bd83fb06860dc4458803d152613541c582c7101216f42bd8b730056178401083d9021a2e82022cbb304660cda020cb4f139d005e163818f007a15b427a40118022005c036403787f600da01dc00100b100e601488e0806f0c4c49e88d4806b350402d8d77043d00a60148034802b00a401a40138c220b32007c919002a000400985db0116207c16383f7001e00dc0258425007a017c02e4037802a1344000400f802a00042688013002a000401d82b7011621442ed83f70882012c04681b5001e207c01b84250926042402380410026005400085db011622e40c58050801f004c00a80010bb60fdc045804b00760adc4288441011a06d400780390212011c212881f008202842e740418662226c43d403b955e00545958be5125e36d40098d77197e098c10d8b2b002a269469781d10e9229ec3a78d4115a201847468e530bca2b8c092838700020b1c1fb808b0bb63c1c01d811f0f3202ec53282611c7e15d401e85bb09a2029c3a88041152e07fc16c834106163b24492828f118e0c3406180868077004c2ed801500022d640af82c700be0fdc045803b047223cc02284d315f603bc13c89a080770004212803b009a16545db8b2f0a7e296c25481bf0e8100ee534803b14c5017e00980150002022c1ca405d817a0c02028c01500022cac15b80c5083e1674121807e809701a422040158016005200ec3df1b6a2cac4af80610e1601446c54015802a001449240158686004c04585db058e2d24562801d002a16e42e182fd154a268200ac015089d007626882c70039004e01480348017002c0cc8012803b0b3c2e0401982121ce407f400b87e6004c04584c31232002c2ef80788017004c0058205003a00640328103010a01bc03a88b100b9002e0328919124a0fcc02d804b00260b1c045810309861254035832d00c61f6419b800b0026130c02d808b058e125419688d50cea056c18781a88017261400580f31839002e042801300b60b1c0c7823f001609943ff805e80c724641f980130986016c04582c7092a08e4032898f00c624bc49881b51746065a03cc47b088101d610282c70ace12343558911027901be26184d908ee04fc1f481c880cb246449283f300b6012c0098675058e022c08184c3010a0d04271814900de013422f806480df162402d83a5024e02e43c04065847e12540ad832d012606a407088d480bb0b1c0c7849b15b1012e1ac8012808b130c5cb403f80b606d40378021159630841cd4013800a2492005c03d032e00a4163856d031e077c3d586888013016c48c808b056e007c1fd8b2711b208dc13282670bc2002403b802d09a20c0c5b2800b05020e4c2b28012805b18840a584f100b9002e0d1808b0606002c18784930089009e0c5801f1232009c26880c50192016c04582b705ba08dc2f0803f0b1200b400481a90b4a13da01fc049127d009e01f8925126224bc48c808b056e007c1fd80490ece13440138acd15260ab2013c07b035e2994534819d054e088447e804b066601944d08027001501c6045842504f500fe01f862b1232022c1fd892f124a24c4038807b0e323024005403f819a024200fc925003e016c00282b704ce236200fc03f000a2b3400f405f91ea017a029cbe7004b1624012403f80b6001404582b7047e014c0028931003e24bc28d85890346022c15b805b164e01dc01682370bc202e401f887d06b6156434d403f80ae013410c86d1036a00fc18884d10ff9014e002804900b60adc00f8589066e07043b58053159617845868a0d06262c9c03b88d906b600b405c887d009a0cb40da8a4710e1014e002808b056e016c11b402d8bee014a00fc931125e001403c8931125e) (q (ReplayFast.packedGroup 4 0x1eec30a86210346001c04585890b4a002c0f089a107f6002426988d50882089c357816b061e124a005c005000600044ef84f116560adc37885890f76188430a82dd0346169400382df0aae157c41b800b14ea003418b8067053e124c0b588b2801b001401482b7036a25f447983d902be2b2c0748037140d002e0028003165600040d182dd09e2277c15b87bb0abe20dc2a68589000e25dc16f842b001e002c22f809b117500060008918800f0014001800d00222cac49280c501920adc1fd800705ba1eec0d1802d003e162430a85a50046001416e82b700520604389815b1326038a003c3fb00060034492800516560adc16e87bb034600b42c486150b4a008c00388a280230014001800d16560adc378400f800a2cac03b82b70f7609ec2ab8032801b24640004005800a2492001c00f0005002e278810507a62c3a000c001007a002c1fd800d000229d43c1899d02ba022c00884d1000100460088bb706590046481803712c500360068001058e143c0058043133a29d41898a070f460e0c13b400d8016010c00082c707f609c40ee869f09a22352005c00b000600042688013001a004418789e705ee006a008c001002a005c00884d1007a004c1c780191655006e1fd8292803309ec16e815b02d625e40a9401380220004005833102b6) (ReplayFast.packedGroup 0 0x140018001165625dc15b86f105ba))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40808a40808040000004000840000000000001000a0a00000a4a00000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40808a40808040000004000840000000000001000a0a00000a4a00000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40808a40808040000004000840000000000001000a0a00000a4a00000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [45, 47, 50, 53, 55, 77, 79, 85, 87, 100, 154, 159, 174, 202, 211, 219, 226, 229, 231, 235, 243, 250] 0x40808a40808040000004000840000000000001000a0a00000a4a00000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 23 ≠ false
    have hv : Q7.OrbitH7.ext p d 23 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j16.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 27 ≠ false
    have hv : Q7.OrbitH7.ext p d 27 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 39 ≠ false
    have hv : Q7.OrbitH7.ext p d 39 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
    exact (j5.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
    exact (j20.mp hpred)
  · change Q7.OrbitH7.ext p d 105 ≠ false
    have hv : Q7.OrbitH7.ext p d 105 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 40) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j21.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 113 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 48) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 48 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j18.mpr trivial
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
  · change Q7.OrbitH7.ext p d 121 ≠ false
    have hv : Q7.OrbitH7.ext p d 121 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j19.mpr trivial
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
    exact (j7.mp hpred)
